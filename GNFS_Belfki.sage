from math import log


# Helpers

def ceil_div(a, b):
    return -((-a) // b)

def floor_div(a, b):
    return a // b

# Pour trouver l'intervalle -A, A sur lequel on va vérifier si les éléments sont lisses on va se retrouver avec des calculs du type a = x + kp avec a 
# supérieur ou égal à A donc on utilise les parties entières pour ne pas se retrouver avec des float dans le programme. Y compris pour la première relation
# entre m et N on va en avoir besoin pour approximer m


# Step 1: Polynomial selection


def select_polynomial(N, d=3, M_window=50, verbose=True):
    
    # Select a polynomial f and an integer m such that f(m) = N using the base-m representation, and a simple size score.
    
    R.<x> = PolynomialRing(ZZ)
    N = ZZ(N)

    # In Sage, nth_root returns (root, remainder)
    root, rem = N.nth_root(d, truncate_mode=True)
    m0 = ZZ(root)  # floor(N^(1/d))

    # On utilise le score pour garder le polynôme avec les plus petits coefficients pour être plus efficace sur le programme et les bases
    best_score = None
    best_f = None
    best_m = None

    # On trouve un intervalle autour du m0 pour écrire N en base M et donc f(m) = N par construction et on garde seulement
    # si il y a un bon degré et si il est irréductible sur Q et on garde seulement les "meilleurs" m et f
    if verbose:
        print(f"[poly] degree d = {d}")
        print(f"[poly] m0 ≈ N^(1/d) = {m0}")

    for m in range(m0 - M_window, m0 + M_window + 1):
        if m <= 1:
            continue

        # Write N in base m
        coeffs = []
        temp = N
        for _ in range(d + 1):
            coeffs.append(temp % m)
            temp //= m
        if temp != 0:
            # Needs more than d+1 digits -> degree > d
            continue

        f = R(coeffs)
        if f.degree() != d or f.leading_coefficient() == 0:
            continue

        # Check irreducible over Q
        if not f.is_irreducible():
            continue

        # Max absolute coefficient
        size = max(abs(c) for c in coeffs)
        score = size

        if best_score is None or score < best_score:
            best_score = score
            best_f = f
            best_m = ZZ(m)

    if best_f is None:
        raise RuntimeError("Polynomial selection failed.")

    if verbose:
        print(f"[poly] f(x) = {best_f}")
        print(f"[poly] m = {best_m}, max |coeff| = {best_score}")

    return best_f, best_m


# Step 2: Factor bases (rational and algebraic primes)


def build_factor_bases(N, f, Br=1000, Ba=1000, verbose=True):
    
    # Build rational and algebraic factor bases.
    # Rational FB: primes p <= Br, p not dividing N.
    # Algebraic FB (for sieving): primes p <= Ba where f has at least one root mod p.
    
    # On borne le nombre d'éléments qu'on veut dans nos bases et ensuite on cherche soit des nombres premiers qui ne divisent pas N pour la rationnelle
    # soit les idédaux qui correspondent

    N = ZZ(N)
    R.<x> = PolynomialRing(ZZ)
    f = R(f)

    FB_r = []          # rational primes
    FB_a_primes = []   # rational primes used on algebraic side
    roots_mod_p = {}   # p -> roots of f mod p

    B_max = max(Br, Ba)
    primes = list(prime_range(2, B_max + 1))

    for p in primes:
        # Rational side
        if p <= Br and N % p != 0:
            FB_r.append(p)

        # Algebraic side (for sieving)
        if p <= Ba and f.leading_coefficient() % p != 0:
            f_mod_p = f.change_ring(GF(p))
            rs = [ZZ(r) for (r, mult) in f_mod_p.roots()]
            if rs:
                FB_a_primes.append(p)
                roots_mod_p[p] = rs

    if verbose:
        print(f"[FB] rational FB size = {len(FB_r)} (≤ {Br})")
        print(f"[FB] algebraic primes for sieve = {len(FB_a_primes)} (≤ {Ba})")

    return FB_r, FB_a_primes, roots_mod_p


# Step 3: Sieving

# On cherche les couples (a,b) tels que on ait un résultat lisse sur les deux bases pour l'expression rationnelle et la norme algébrique
# On en profite tout de suite pour virer les couples dont le pgcd est 1 ou dont le résultat rationnel est 0 pour gagner du temps ensuite
# Pour la base rationnelle c'est trop coûteux de tout calculer à la suite donc on cherche à minimiser une valeur du log, à chaque fois qu'on trouve
# un petit p qui divise notre R on retire log p au log de R
# A la fin on garde les relations pour lesquelles le reste vaut 1 après avoir divisé par tous les premiers de la base parce que ça veut dire que on 
# l'écrire exactement comme facteur de ces nombres et que c'est vraiment lisse

def sieve_relations(N, f, m, FB_r, FB_a_primes, roots_mod_p,
                    K,
                    A=50, B=50,
                    target_relations=None,
                    thresh_r=1.0, thresh_a=1.0,
                    verbose=True):

    # Sieve on pairs (a,b) to collect raw smooth relations.
    # |a| <= A, 1 <= b <= B.
    # Use logs to select candidates, then check smoothness of:
    #   - R(a,b) = a + b*m in Z
    #   - Norm(a + b*theta) in Z
    # with respect to FB_r and FB_a_primes.
    # Returns a list of "raw" relations with fields:
    #  'a', 'b', 'R', 'NA'
    # The ideal factorization and exponent vectors are built later.
 
    N = ZZ(N)
    R.<x> = PolynomialRing(ZZ)
    theta = K.gen()

    if target_relations is None:
        target_relations = len(FB_r) + len(FB_a_primes) + 10

    if verbose:
        print(f"[sieve] |a| <= {A}, 1 <= b <= {B}")
        print(f"[sieve] target relations ≈ {target_relations}")

    relations = []

    # Loop on b
    for b in range(1, B + 1):
        if verbose and b % max(1, B // 10) == 0:
            print(f"[sieve] b = {b}/{B}, relations = {len(relations)}")

        size_line = 2 * A + 1
        logR = [0.0] * size_line
        logA = [0.0] * size_line
        R_vals = [None] * size_line
        NA_vals = [None] * size_line

        # Initial logs: log |a + b m| and log |Norm(a + b θ)|
        for idx, a in enumerate(range(-A, A + 1)):
            if gcd(a, b) != 1:
                logR[idx] = 1e9
                logA[idx] = 1e9
                continue

            R_ab = a + b * m
            if R_ab == 0:
                logR[idx] = 1e9
            else:
                logR[idx] = log(abs(int(R_ab)))
            R_vals[idx] = ZZ(R_ab)

            alpha = a + b * theta
            NA = alpha.norm()
            if NA == 0:
                logA[idx] = 1e9
            else:
                logA[idx] = log(abs(int(NA)))
            NA_vals[idx] = ZZ(NA)

        # Rational sieve
        for p in FB_r:
            bmod = b % p
            mmod = m % p
            a0 = (-bmod * mmod) % p

            if a0 < -A:
                a = a0 + ceil_div(-A - a0, p) * p
            else:
                a = a0
            while a <= A:
                idx = a + A
                if 0 <= idx < size_line:
                    logR[idx] -= log(p)
                a += p

        # Algebraic sieve (using roots of f mod p)
        for p in FB_a_primes:
            rs = roots_mod_p.get(p, [])
            if not rs:
                continue
            bmod = b % p
            for r in rs:
                rmod = r % p
                a0 = (-bmod * rmod) % p
                if a0 < -A:
                    a = a0 + ceil_div(-A - a0, p) * p
                else:
                    a = a0
                while a <= A:
                    idx = a + A
                    if 0 <= idx < size_line:
                        logA[idx] -= log(p)
                    a += p

        # Check candidates: smoothness in Z
        for idx, a in enumerate(range(-A, A + 1)):
            if logR[idx] > thresh_r or logA[idx] > thresh_a:
                continue

            if gcd(a, b) != 1:
                continue

            R_ab = abs(R_vals[idx])
            NA_ab = abs(NA_vals[idx])

            # Rational smoothness check (only primes in FB_r)
            R_temp = ZZ(R_ab)
            for p in FB_r:
                if R_temp % p == 0:
                    while R_temp % p == 0:
                        R_temp //= p
            if R_temp != 1:
                continue

            # Algebraic: only check norm smoothness
            NA_temp = ZZ(NA_ab)
            for p in FB_a_primes:
                if NA_temp % p == 0:
                    while NA_temp % p == 0:
                        NA_temp //= p
            if NA_temp != 1:
                continue

            rel = {
                'a': ZZ(a),
                'b': ZZ(b),
                'R': ZZ(R_vals[idx]),
                'NA': ZZ(NA_vals[idx])
            }
            relations.append(rel)

            if len(relations) >= target_relations:
                if verbose:
                    print(f"[sieve] target reached, relations = {len(relations)}")
                return relations

    if verbose:
        print(f"[sieve] done, relations = {len(relations)}")

    return relations


# Step 3b: Build exponent vectors using ideal factorization


def build_exponent_vectors(N, f, m, FB_r, K, raw_relations, verbose=True):
    
    # Pour le côté rationnel on facotrise R sur sa base, on note les exposants et si après avoir fait ça il reste quelque chose qui a un exposant
    # supérieur ou égal à 1 c'est ce que nombre n'était pas lisse
    # Ces relations deviendront des lignes pour la matrice
    """
    From raw relations (a,b,R,NA), build:

      - full exponent vectors for rational primes in FB_r,
      - full exponent vectors for prime ideals in K,
      - mod 2 versions for the linear algebra.

    Returns:
      relations: list of dicts with keys:
        'a', 'b', 'R', 'alpha',
        'e_r_full', 'e_r_mod2',
        'e_a_full', 'e_a_mod2'
      alg_basis: list of prime ideals (the algebraic factor base)
    """
    N = ZZ(N)
    theta = K.gen()

    alg_basis_dict = {}   # prime ideal -> index
    relations = []

    for rel in raw_relations:
        a = rel['a']
        b = rel['b']
        R_val = abs(rel['R'])

        # Rational factorization over FB_r
        e_r_full = [0] * len(FB_r)
        R_temp = ZZ(R_val)
        for j, p in enumerate(FB_r):
            if R_temp % p == 0:
                cnt = 0
                while R_temp % p == 0:
                    R_temp //= p
                    cnt += 1
                e_r_full[j] = cnt

        if R_temp != 1:
            # Not fully smooth over FB_r
            continue

        # Algebraic ideal factorization of (a + b*theta)
        alpha = a + b * theta
        I = K.ideal(alpha)
        fac = I.factor()  # list of (prime ideal, exponent)

        alg_factors = []
        for P, e in fac:
            # All prime ideals appearing here.
            if P not in alg_basis_dict:
                alg_basis_dict[P] = len(alg_basis_dict)
            idx = alg_basis_dict[P]
            alg_factors.append((idx, int(e)))

        # Build dense exponent vector for algebraic side
        num_alg = len(alg_basis_dict)
        # We will fill this after we know num_alg for all relations.
        # For now, store the factors and fill later.
        rel2 = {
            'a': a,
            'b': b,
            'R': rel['R'],
            'alpha': alpha,
            'e_r_full': e_r_full,
            'alg_factors': alg_factors
        }
        relations.append(rel2)

    # Now we know the total number of algebraic basis ideals
    num_alg = len(alg_basis_dict)
    alg_basis = [None] * num_alg
    for P, idx in alg_basis_dict.items():
        alg_basis[idx] = P

    # Build dense algebraic exponent vectors and mod 2 versions
    for rel in relations:
        E_a_full = [0] * num_alg
        for idx, e in rel['alg_factors']:
            E_a_full[idx] += e

        rel['e_a_full'] = E_a_full
        rel['e_r_mod2'] = [e % 2 for e in rel['e_r_full']]
        rel['e_a_mod2'] = [e % 2 for e in E_a_full]

    if verbose:
        print(f"[proc] kept relations = {len(relations)}")
        print(f"[proc] algebraic FB size (prime ideals) = {len(alg_basis)}")

    return relations, alg_basis


# Step 4: Linear algebra mod 2


def linear_algebra_mod2(relations, FB_r, alg_basis, verbose=True):

    # Build GF(2) matrix from relations and compute kernel vectors.
    
    if verbose:
        print("[lin] build matrix")

    num_rel = len(relations)
    num_cols = len(FB_r) + len(alg_basis)

    rows = []
    for rel in relations:
        row = []
        row.extend(rel['e_r_mod2'])
        row.extend(rel['e_a_mod2'])
        rows.append(row)

    M = Matrix(GF(2), rows)
    if verbose:
        print(f"[lin] size = {num_rel} x {num_cols}")

    ker = M.transpose().right_kernel()
    basis = ker.basis()

    if verbose:
        print(f"[lin] kernel dimension = {len(basis)}")

    return basis


# Step 5: Square root and factor extraction using ideals


def try_dependency(N, f, m, FB_r, alg_basis, relations, dep_vector, K, verbose=True):
    """
    Try to use one kernel vector to produce factors of N.

    Uses:
      - rational exponents -> X^2 on the rational side,
      - prime ideal exponents -> build an ideal square, take a "square root" ideal,
        ask Sage for a generator, evaluate it at m to get Y,
      - then gcd(X ± Y, N).
    """
    N = ZZ(N)
    theta = K.gen()

    num_rel = len(relations)
    indices = [i for i in range(num_rel) if dep_vector[i] == 1]

    if verbose:
        print(f"[dep] relations in combination = {len(indices)}")

    if len(indices) == 0:
        return None

    # Aggregate rational exponents
    E_r = [0] * len(FB_r)
    for idx in indices:
        rel = relations[idx]
        for j, e in enumerate(rel['e_r_full']):
            E_r[j] += e

    # Aggregate algebraic exponents (prime ideals)
    num_alg = len(alg_basis)
    E_a = [0] * num_alg
    for idx in indices:
        rel = relations[idx]
        for j, e in enumerate(rel['e_a_full']):
            E_a[j] += e

    # Build X (rational side) such that X^2 ≡ product R_i (mod N)
    X = ZZ(1)
    for j, p in enumerate(FB_r):
        exp_half = E_r[j] // 2
        if exp_half > 0:
            X = (X * pow(p, exp_half, N)) % N

    # Build the "square root" ideal B such that B^2 = product of prime ideals
    B = K.ideal(1)
    for j, P in enumerate(alg_basis):
        exp_half = E_a[j] // 2
        if exp_half > 0:
            B *= P**exp_half

    # If B is not principal, we cannot get a generator -> skip this dependency
    if not B.is_principal():
        if verbose:
            print("[dep] ideal not principal, skip")
        return None

    # Get a generator beta of the ideal B
    beta = B.gens_reduced()[0]  
    poly = beta.polynomial()    

    # Evaluate beta at m modulo N
    Y = ZZ(poly(m)) % N

    if verbose:
        print(f"[dep] X mod N = {X}")
        print(f"[dep] Y mod N = {Y}")

    g1 = gcd(X - Y, N)
    g2 = gcd(X + Y, N)

    if verbose:
        print(f"[dep] gcd(X-Y, N) = {g1}")
        print(f"[dep] gcd(X+Y, N) = {g2}")

    if 1 < g1 < N:
        return g1, N // g1
    if 1 < g2 < N:
        return g2, N // g2

    return None


# Main GNFS function to launch


def gnfs_factor(N, d=3, Br=2000, Ba=2000, A=2000, B=2000, M_window=50, verbose=False):

    N = ZZ(N)
    if verbose:
        print("===================================")
        print(f"  GNFS for N = {N}")
        print("===================================")
        print(f"[params] d={d}, Br={Br}, Ba={Ba}, A={A}, B={B}")

    # 1. Polynomial selection
    f, m = select_polynomial(N, d=d, M_window=M_window, verbose=verbose)

    # Number field K = Q(theta)
    K.<theta> = NumberField(f)

    # 2. Factor bases (rational primes, algebraic primes for sieve)
    FB_r, FB_a_primes, roots_mod_p = build_factor_bases(N, f, Br=Br, Ba=Ba, verbose=verbose)

    # 3. Sieving (raw relations)
    estimated_alg_cols = len(FB_a_primes) * d 
    target_rel = len(FB_r) + estimated_alg_cols + 50
    
    # On voudrait avoir au moins autant de relations que de colonnes pour ne pas avoir une relation triviale du type 1*N
    
    if verbose:
        print(f"[main] Target relations set to: {target_rel} (Estimated)")
    
    raw_relations = sieve_relations(N, f, m, FB_r, FB_a_primes, roots_mod_p,
                                K,
                                A=A, B=B,
                                target_relations=target_rel,
                                thresh_r=log(float(N))/1.5,
                                thresh_a=log(float(N))/1.5,
                                verbose=verbose)


    if len(raw_relations) == 0:
        print("Error: no relations.")
        return None

    # 3b. Build exponent vectors using ideal factorization
    relations, alg_basis = build_exponent_vectors(N, f, m, FB_r, K, raw_relations, verbose=verbose)

    if len(relations) < len(FB_r) + len(alg_basis):
        if verbose:
            print("[main] warning: relations < FB size")
            print(f"[main] relations = {len(relations)}, FB_r = {len(FB_r)}, FB_a = {len(alg_basis)}")

    # 4. Linear algebra mod 2
    ker_basis = linear_algebra_mod2(relations, FB_r, alg_basis, verbose=verbose)
    if not ker_basis:
        print("Error: kernel is empty.")
        return None

    import random

    # 5a. Try each basis vector first
    for dep_vector in ker_basis:
        res = try_dependency(N, f, m, FB_r, alg_basis, relations, dep_vector, K, verbose=verbose)
        if res is not None:
            g1, g2 = res
            if verbose:
                print(f"Factors: {g1} {g2}")
            return g1, g2

    # 5b. Then try random combinations of kernel basis vectors
    basis = ker_basis
    max_tries = 50  # increase this if needed

    for _ in range(max_tries):
        coeffs = [random.randint(0, 1) for _ in basis]
        if all(c == 0 for c in coeffs):
            continue

        V = basis[0].parent().zero()
        for c, b in zip(coeffs, basis):
            if c:
                V += b

        if V.is_zero():
            continue

        res = try_dependency(N, f, m, FB_r, alg_basis, relations, V, K, verbose=verbose)
        if res is not None:
            g1, g2 = res
            if verbose:
                print(f"Factors: {g1} {g2}")
            return g1, g2

    print("Error: no nontrivial factor found.")
    return None



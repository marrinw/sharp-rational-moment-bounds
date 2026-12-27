"""Exact checks for interpolation, node pairing and doubling cycles in Sections 3 and 4."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod


def primes(u):
    return [p for p in range(2, u+1) if all(p % d for d in range(2, isqrt(p)+1))]


def mod(x, p):
    return (x.numerator * pow(x.denominator, -1, p)) % p


def cycles(m, p):
    C = set(range(1, m+1))
    while True:
        new = {i for i in C if 2*i % p in C}
        if new == C:
            break
        C = new
    return C


def adjusted_start(m, p):
    C = cycles(m, p)
    r = 3*len(C)+1
    assert 3*r < p-m, (m, p, r)
    # Lagrange adjustment in the prime field, then lift with exact sum one.
    beta = {}
    for d in range(1, r+1):
        num = prod(i+k*d for i in C for k in (1, 2, 3))
        den = 6**len(C)*prod(d-t for t in range(1, r+1) if t != d)
        beta[d] = num * pow(den, -1, p) % p
    assert sum(beta.values()) % p == 1
    beta[1] += 1-sum(beta.values())
    for i in C:
        for k in (1, 2, 3):
            assert sum(v * pow(i+k*d, -1, p) for d, v in beta.items()) % p == 0
    start = {}
    for k, z in enumerate([1, -4, 3], 1):
        start[k*p] = z
        for d, v in beta.items():
            j = k*(p-d)
            start[j] = start.get(j, 0)-z*v
    assert min(start) > m and start[3*p] == 3
    return start, C


def node_values(g, p, u, h, C=None):
    # Store each node y under index 2y.
    m = len(g)-1
    f = {i: F(0) for i in range(1, m, 2)}
    if p and (p > h or C is not None):
        rho = 2*pow(3, -1, p) % p if p <= h else 1
        low = u//2-p if C is None else 0

        @lru_cache(None)
        def solve(i):
            if C and i in C:
                assert mod(g[i], p) == 0
                return 0
            if i % 2 == 0:
                z = solve(i//2)
            elif low < (i+p)//2 <= m:
                z = rho*solve((i+p)//2) % p
                f[i] = F(z)
            else:
                z = 0
            return (mod(g[i], p) + z * pow(2, -1, p)) % p

        for i in range(1, m+1):
            solve(i)
    f[0] = 2*g[0]
    for i in range(1, m+1):
        f[2*i] = g[i] + f[i]/2
    if p:
        for val in f.values():
            assert val.denominator % p
        if p > h or C is not None:
            for i in range(1, m, 2):
                if low < (i+p)//2 <= m:
                    assert mod(f[i]-rho*f[i+p], p) == 0
    return f


def interpolation(u, m, h, a, E, omit=None):
    """Precompute factors for (4) using 2y as the index of y and E=lcm(1,...,2u)."""
    Y = list(range(0, 2*m+1, 2)) + list(range(1, m, 2))
    J = list(range(a, a+h+1))
    if omit:
        J.remove(omit)
        J.append(a+h+1)
        assert J[-1] <= u//2
    assert len(Y) == h and m < a <= a+h <= u//2
    # D(y) / (V'(y) (j-y)) = M[2y] / (2j-2y).
    M = {i: F(prod(2*j-i for j in J), 2*prod(i-z for z in Y if z != i))
         for i in Y}
    A = {j: F(prod(2*j-i for i in Y), (1 << h)
              * (prod(t-j for t in J if t != j) if omit else
                 (-1)**(j-a) * factorial(j-a)*factorial(a+h-j))) for j in J}
    ediv = [0] + [E//i for i in range(1, 2*u+1)]

    def interpolate(f, b):
        t = {i: M[i]*f[i] for i in Y}
        B = lcm(*(v.denominator for v in t.values()))
        r = [(i, int(v*B)) for i, v in t.items() if v]
        base = (-1)**h * (-b) * E * B
        return {j: A[j]*F(base+sum(v*ediv[2*j-i] for i, v in r), E*B)
                for j in J}
    return interpolate


def test(n, counts, extended=False, extra=False):
    u, m, h = 32*n, 6*n, 9*n+1
    ps = primes(u)
    selected = ([p for p in ps if u//4 < p and 3*p <= u] if extended else
                [p for p in ps if u//4+2 < p and 22*p < 7*u])
    if extra:
        assert extended and n >= 3
        selected += [p for p in ps if m < p <= u//4 and
                     3*(3*len(cycles(m, p))+1) < p-m]
        selected += [p for p in ps if u < 3*p and 2*p <= u]
    L = lcm(*range(1, u+1))
    E = lcm(*range(1, 2*u+1))
    D = lcm(*range(1, u-m))
    # Explicit slack power of two for the normalized factorial products.
    bound = (1 << (2*h + 2*(2*m+2) + 1 + (m-1).bit_length())) * L * E
    bound *= comb(h, m+1)*comb(2*m+2, m//2)
    if extra:
        bound *= E*E
    interp = {big: interpolation(u, m, h, u//2-h if big else m+1, E)
              for big in (False, True)}
    inv = [0]+[L//v for v in range(1, u+1)]
    einv = [0]+[E//v for v in range(1, 2*u+1)]
    H = [0]
    for v in range(1, u+1):
        H.append(H[-1]+inv[v])

    def check(w, mass):
        assert sum(w) == mass and not any(w[:m+1]) and len(w) == u+1
        terms = [(v, w[v]) for v in range(m+1, u+1) if w[v]]
        for i in range(m+1):
            assert sum(z*inv[v-i] for v, z in terms) == 0
        for p in ps:
            pp, val = p, 0
            while pp <= u:
                val += sum(w[pp::pp])
                pp *= p
            assert val == 0
        assert D * sum(z*H[v-1] for v, z in terms) % L == 0

    def piece(p):
        C = None
        if not p:
            b = m.bit_length()
            start = {1 << b: 1}
        elif 3*p > u:
            b = p
            start = {p:-p, 2*p:p}
        elif extended:
            b = 0
            start, C = adjusted_start(m, p)
        else:
            b = 0
            start = {k*j: z*sign for k, z in enumerate([1, -4, 3], 1)
                     for j, sign in [(p, 1), (p-1, -1)]}
            assert len(start) == 6
        g = [F(sum(z*inv[v-i] for v, z in start.items()), L) for i in range(m+1)]
        f = node_values(g, p, u, h, C)
        if 3*p > u and p <= m+1+h:
            c = interpolation(u, m, h, m+1, E, omit=p)(f, b)
        else:
            c = interp[p > h and not extended](f, b)
        R = lcm(*(x.denominator for x in c.values()))
        assert bound % R == 0
        if p:
            assert R % p
            if extra:
                counts[0 if p <= u//5 else 1 if p <= u//4 else 2 if 3*p <= u
                       else 3 if p <= m+1+h else 4] += 1
            else:
                counts[0 if p <= h else 1 if 13*p <= 4*u else 2] += 1
        coeff = {j: int(x*R) for j, x in c.items()}
        assert sum(coeff.values()) == -b*R
        # Independently evaluate the partial fractions at every node.
        for i in f:
            assert sum(z * einv[2*j-i] for j, z in coeff.items() if z)*2 == E*R*f[i]
        w = [0]*(u+1)
        for v, z in start.items():
            w[v] = R*z
        for j, z in coeff.items():
            w[2*j] += z
            w[j] -= z
        check(w, (0 if p else R))
        if 3*p > u:
            assert w[p] == -p*R and w[2*p] == p*R
        elif p:
            assert w[3*p] == 3*R
            if p <= u//4:
                assert all(z % p == 0 for j,z in coeff.items() if j % p == 0)
        return w

    P = prod(selected)
    power = 2 if extra else 1
    w = [P**power*x for x in piece(0)]
    mass = sum(w)
    assert mass > 0
    for p in selected:
        w = [x+y*(P//p)**power for x, y in zip(w, piece(p))]
    check(w, mass)
    J = F(sum(w[v] * inv[v]**2 for v in range(m+1, u+1)), L*L)
    for p in selected:
        if 3*p > u:
            assert w[p] % p == 0 and (w[p]//p) % p
            assert mod(p*J, p) != 0
            continue
        lam = w[p] % p
        assert lam and (w[2*p]+4*lam) % p == (w[3*p]-3*lam) % p == 0
        assert all(z % p == 0 for z in w[4*p::p])
        assert mod(3*p*p*J, p) == lam


def test_extra():
    counts = [0]*5
    for n in (4, 5, 6, 7, 16, 17, 18):
        test(n, counts, extended=True, extra=True)
    print("Extended primes through u/5, u/4, u/3, moved and unmoved upper:", *counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    counts = [0, 0, 0]
    for n in range(2, 31):
        test(n, counts)
    print("n = 2..30 passed exact interpolation, scaling, moments, logarithm, mass,")
    print("harmonic denominator, three-index and J congruence checks.")
    print("Prime tests for p <= h, h < p <= 4u/13, 4u/13 < p < 7u/22:", *counts)
    counts = [0, 0, 0]
    for n in (2, 4, 5, 6, 7, 16, 17, 18, 19, 20):
        test(n, counts, extended=True)
    print("All three-index primes passed the modified construction on 10 levels:", sum(counts))
    for n, p in ((121, 1103), (135, 1103), (229, 2089)):
        u, m, h = 32*n, 6*n, 9*n+1
        assert u//4 < p and 3*p <= u
        start, C = adjusted_start(m, p)
        assert C
        L = lcm(*range(1, u+1))
        inv = [0]+[L//v for v in range(1, u+1)]
        g = [F(sum(z*inv[v-i] for v, z in start.items()), L) for i in range(m+1)]
        assert g[0] == 0
        f = node_values(g, p, u, h, C)
        print("Exact cyclic start and node checks: n, p, cyclic vertices =", n, p, len(C))
    test_extra()

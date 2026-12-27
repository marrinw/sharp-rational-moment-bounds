"""Modular rank and exact lifts in the four-index case of Section 6."""
from fractions import Fraction as F
from math import isqrt, lcm
from check_simplex_mixed import interpolation, mod


def vp(j,p):
    ans = 0
    while j%p == 0:
        j //= p
        ans += 1
    return ans


def matrix(n,p):
    m,u = 6*n,32*n
    def allowed(j):
        return m < j <= u and j%p != 0
    edges = [(a*j,b*j) for a,b in [(2,1),(3,1),(3,2),(5,2)]
             for j in range(1,u//a+1) if allowed(a*j) and allowed(b*j)]
    X = {k*p:z for k,z in enumerate([1,-9,18,-10],2)}
    rows = [0,-1]+[i for i in range(1,m+1) if i!=p]+[-2,-3,-5]
    def row(i,j):
        if i == 0:
            return F(1,j)
        if i == -1:
            return F(1,j*(j-p))
        if i<0:
            return F(vp(j,-i))
        return F(p,j-i)
    vs = set(v for e in edges for v in e)
    M = []
    q = p**6
    for i in rows:
        t = {j:mod(row(i,j),q) for j in vs}
        start = sum(x*row(i,j) for j,x in X.items())
        M.append([(t[a]-t[b])%q for a,b in edges]+[mod(-start,q)])
    pivots = []
    for j in range(len(edges)):
        i = len(pivots)
        k = next((l for l in range(i,len(M)) if M[l][j]%p),None)
        if k is None:
            continue
        M[i],M[k] = M[k],M[i]
        inverse = pow(M[i][j],-1,q)
        M[i] = [x*inverse%q for x in M[i]]
        for l in range(len(M)):
            if l != i and M[l][j]:
                a = M[l][j]
                M[l] = [(x-a*y)%q for x,y in zip(M[l],M[i])]
        pivots.append(j)
        if len(pivots) == len(M):
            break
    assert len(pivots) == len(M), (n,p,len(pivots),len(M))
    w = [X.get(j,0) for j in range(u+1)]
    for i,j in enumerate(pivots):
        a,b = edges[j]
        w[a] += M[i][-1]
        w[b] -= M[i][-1]
    for l,j,b in ((5,p-1,2),(3,m+1,1),(2,m+1,1)):
        z = sum(w[v]*vp(v,l) for v in range(m+1,u+1))
        assert z%q == 0
        w[l*j] -= z
        w[b*j] += z
    assert not sum(w)
    return w


def lift(n,p,w):
    m,u,h = 6*n,32*n,9*n+1
    L = lcm(*range(1,2*u+1))
    inv = [0]+[L//v for v in range(1,2*u+1)]
    def moment(i):
        return sum(x*inv[j-i] for j,x in enumerate(w) if x)
    f = {i:F(0) for i in range(1,m,2)}
    f[0] = F(2*moment(0),L)
    for i in range(1,m+1):
        f[2*i] = F(moment(i),L)+f[i]/2
    assert all(mod(x,p**5)==0 for x in f.values())
    c = interpolation(u,m,h,m+1,L)(f,0)
    den = lcm(*(x.denominator for x in c.values()))
    assert den%p and all(mod(x,p*p)==0 for x in c.values())
    w = [v*den for v in w]
    for j,x in c.items():
        z = int(x*den)
        w[2*j] += z
        w[j] -= z
    assert sum(w)==0 and all(not moment(i) for i in range(m+1))
    assert all(not sum(w[v]*vp(v,t) for v in range(m+1,u+1))
               for t in range(2,u+1) if all(t%d for d in range(2,isqrt(t)+1)))
    J = F(sum(x*inv[v]**2 for v,x in enumerate(w)),L*L)
    assert mod(p*p*J+F(den,40),p)==0 and J.denominator%(p*p)==0
    assert all((w[p*k]-den*z)%(p*p)==0 for k,z in enumerate([1,-9,18,-10],2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = 0
    for n in range(3,24):
        for p in range(16*n//3+1,6*n+1):
            if not all(p%d for d in range(2,isqrt(p)+1)):
                continue
            w = matrix(n,p)
            lift(n,p,w)
            count += 1
    print("Full row ranks, modular solutions and exact lifts passed:",count)

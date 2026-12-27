"""Short systems, rescaled vectors and local lifts in Sections 5 and 6."""
from math import gcd, lcm, isqrt, prod
from fractions import Fraction as F
from check_simplex_four import vp
from check_simplex_mixed import mod, interpolation


def primes(n):
    return [q for q in range(2,n+1) if all(q%i for i in range(2,isqrt(q)+1))]


def short(a):
    B = {1:9,2:12}.get(a,16*a//3)
    indices = list(range(a+1,B+1))
    rows = [[F(1,b-d) for b in indices] for d in range(a+1)]
    rows += [[F(1) for b in indices]]
    rows += [[F(vp(b,q)) for b in indices] for q in primes(B)]
    rows += [[F(1,b*b) for b in indices]]
    pivots = {}
    for row in rows:
        x = row[:]
        for j in range(len(indices)):
            if not x[j]:
                continue
            if j in pivots:
                x = [v-x[j]*w for v,w in zip(x,pivots[j])]
            else:
                pivots[j] = [v/x[j] for v in x]
                break
    assert any(x)
    q = [F(0)]*len(indices)
    last = next(i for i,y in enumerate(x) if y)
    q[last] = 1
    for j in reversed(range(last)):
        if j in pivots:
            q[j] = -sum(x*y for x,y in zip(pivots[j],q))
    d = lcm(*(v.denominator for v in q))
    v = [int(d*y) for y in q]
    v = [x//gcd(*v) for x in v]
    assert all(not sum(x*y for x,y in zip(row,v)) for row in rows[:-1])
    J = sum(x*y for x,y in zip(rows[-1],v))
    assert J and not sum(v)
    return dict(zip(indices,v)), J


def local_finish(n,p,start):
    m,u,h = 6*n,32*n,9*n+1
    L = lcm(*range(1,2*u+1))
    inv = [0]+[L//i for i in range(1,2*u+1)]
    E = interpolation(u,m,h,m+1,L)
    def moment(i,V):
        return sum(x*inv[v-i] for v,x in V.items() if x)
    f = {i:F(0) for i in range(1,m,2)}
    f[0] = F(2*moment(0,start),L)
    for i in range(1,m+1):
        f[2*i] = F(moment(i,start),L)+f[i]/2
    c = E(f,0)
    d = lcm(*(x.denominator for x in c.values()))
    assert d%p
    w = {j:v*d for j,v in start.items()}
    for j,x in c.items():
        assert j%p or mod(x,p)==0
        w[j] = w.get(j,0)-int(x*d)
        w[2*j] = w.get(2*j,0)+int(x*d)
    assert min(w)>m and max(w)<=u and sum(w.values())==0
    assert all(not moment(i,w) for i in range(m+1))
    assert all(not sum(x*vp(v,q) for v,x in w.items()) for q in primes(u))
    J = F(sum(x*inv[j]**2 for j,x in w.items()),L*L)
    assert J.denominator%(p*p)==0
    return w


def rank_and_lift(n,p):
    m,u = 6*n,32*n
    a = m//p
    assert (a==1 and 5<=u//p<=8) or (a==2 and 10<=u//p<=11)
    cols = []
    for A,B in ((2,1),(3,1),(3,2)):
        cols += [(A*j,B*j) for j in range(m//B+1,u//A+1) if j%p]
    base = p-1 if a==1 else 4*p//3
    extra = (5,) if a==1 else (5,7)
    cols += [(q*base,2*base) for q in extra]
    nodes = set(v for e in cols for v in e)
    assert min(nodes)>m and max(nodes)<=u and all(v%p for v in nodes)
    def entry(i,v):
        if i < 0:
            return F(vp(v,-i))
        if i%p:
            return F(p,v-i)
        return F(1,prod(v-j*p for j in range(i//p+1)))
    X = {k*p:F(prod(k-i for i in range(a+1)),
               prod(b-k for b in range(a+1,2*a+4) if b!=k))
         for k in range(a+1,2*a+4)}
    d = lcm(*(v.denominator for v in X.values()))
    X = {k:int(d*v) for k,v in X.items()}
    assert sum(X.values())==0
    q = p**6
    rows = []
    for i in list(range(m+1))+[-2,-3]+[-r for r in extra]:
        val = {v:mod(entry(i,v),q) for v in nodes}
        rhs = -sum(x*entry(i,v) for v,x in X.items())
        rows.append([(val[x]-val[y])%q for x,y in cols]+[mod(rhs,q)])
    piv = []
    for j in range(len(cols)):
        r = len(piv)
        if r == len(rows):
            break
        k = next((i for i in range(r,len(rows)) if rows[i][j]%p),None)
        if k is None:
            continue
        rows[k],rows[r] = rows[r],rows[k]
        inv = pow(rows[r][j],-1,q)
        rows[r] = [v*inv%q for v in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][j]:
                z = rows[i][j]
                rows[i] = [(s-z*t)%q for s,t in zip(rows[i],rows[r])]
        piv.append(j)
    assert len(piv)==len(rows)
    def add(x,y,b):
        X[x] = X.get(x,0)+b
        X[y] = X.get(y,0)-b
    for row,j in zip(rows,piv):
        add(*cols[j],row[-1])
    for t in (*extra,3,2):
        z = sum(x*vp(v,t) for v,x in X.items())
        assert not z%q
        b = base if t>3 else m+1+int((m+1)%p==0)
        add(t*b,(2 if t>3 else 1)*b,-z)
    return local_finish(n,p,X)


def run():
    W = {a:short(a) for a in range(1,24)}
    print("Verified integer witnesses with all moments, log rows, nonzero J:",len(W))
    ranks,scales = [],[]
    for n in range(3,36):
        m,u = 6*n,32*n
        for p in primes(m):
            if p*p<=2*u:
                continue
            a,B = m//p,u//p
            if (a==1 and B<9) or (a==2 and B<12):
                tag = (a,B,8*(m%p)//p)
                if tag not in ranks:
                    rank_and_lift(n,p)
                    ranks.append(tag)
            elif a in W and a not in scales:
                v,J = W[a]
                if J.numerator%p==0:
                    continue
                local_finish(n,p,{b*p:x for b,x in v.items()})
                scales.append(a)
    assert {B for a,B,t in ranks} == {5,6,7,8,10,11}
    print("Rank and exact lifts in short ranges:",sorted(ranks))
    print("Scaled lifts at a =",scales)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run()

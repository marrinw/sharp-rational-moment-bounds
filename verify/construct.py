"""Construct actual positive-mass examples and check them directly, using integers only
for all acceptance tests. Optional n arguments replace the demonstration levels.
The finite examples can omit primes excluded by the size or short-vector tests."""
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm, prod, log
from sys import argv
from check_simplex_mixed import interpolation, node_values, adjusted_start, cycles
from check_simplex_small_J import primes, rank_and_lift, short, local_finish


def seed(m):
    k = (m+1)//2
    j,r = m+1,m+k+2
    z = {}
    for i in range(r+1):
        v = j+i
        f = F(prod(2*v-2*l-1 for l in range(k))*2**k, factorial(k))
        assert f.denominator == 1
        c = (-1)**i*comb(r,i)*comb(v,j)*int(f)
        z[v] = z.get(v,0)-c
        z[2*v] = z.get(2*v,0)+c
    J = sum(F(c,v*v) for v,c in z.items())
    assert abs(J) == F(3*comb(2*k,k), 4*j*j*comb(j+r,r))
    return z,J


def egcd(a,b):
    x,y,X,Y = 1,0,0,1
    while b:
        q = a//b
        x,y,X,Y = X,Y,x-q*X,y-q*Y
        a,b = b,a-q*b
    return (x,y) if a>=0 else (-x,-y)


def bezout(a):
    assert a and a[0]
    M = abs(a[0])
    c = [1 if a[0]>0 else -1]
    g = M
    for v in a[1:]:
        x,y = egcd(g,v)
        c = [(x*t)%M for t in c]+[y%M]
        g = gcd(g,v)
    q,r = divmod(g-sum(x*y for x,y in zip(a,c)), a[0])
    assert not r
    c[0] += q
    assert sum(x*y for x,y in zip(a,c)) == g
    return g,c


def example(n):
    assert n >= 3
    m,u,h = 6*n,32*n,9*n+1
    L = lcm(*range(1,2*u+1))
    inv = [0]+[L//i for i in range(1,2*u+1)]
    ps = primes(u)
    interp = interpolation(u,m,h,m+1,L)
    def inspect(w):
        pairs = [(v,z) for v,z in w.items() if z]
        assert pairs and all(m<v<=u and isinstance(z,int) for v,z in pairs)
        for i in range(m+1):
            assert sum(z*inv[v-i] for v,z in pairs) == 0
        for p in ps:
            t,val = p,0
            while t<=u:
                val += sum(w.get(v,0) for v in range(t,u+1,t))
                t *= p
            assert val == 0
        J = F(sum(z*inv[v]**2 for v,z in pairs),L*L)
        return sum(w.values()), J
    def correct(x,b,p=0,C=None):
        ev = interpolation(u,m,h,m+1,L,p) if 3*p>u and p<=m+1+h else interp
        g = [sum(F(z,v-i) for v,z in x.items()) for i in range(m+1)]
        c = ev(node_values(g,p,u,h,C),b)
        d = lcm(*(e.denominator for e in c.values()))
        if p:
            assert d%p
        w = {v:z*d for v,z in x.items()}
        for v,z in c.items():
            w[v] = w.get(v,0)-int(z*d)
            w[2*v] = w.get(2*v,0)+int(z*d)
        return w
    b = m.bit_length()
    base = correct({2**b:1},b)
    mass,J0 = inspect(base)
    assert mass>0
    d,j = seed(m)
    assert inspect(d)==(0,j)
    W,Y,skip = [d],[j],[]
    for p in ps:
        if 2*p>u or p*p<=2*u:
            continue
        if 3*p>u:
            w = correct({p:-p,2*p:p},p,p)
        elif p>m:
            if 3*(3*len(cycles(m,p))+1)>=p-m:
                skip.append(p)
                continue
            x,C = adjusted_start(m,p)
            w = correct(x,0,p,C)
        else:
            a,B = m//p,u//p
            if (a==1 and B<9) or (a==2 and B<12):
                w = rank_and_lift(n,p)
            else:
                x,t = short(a) if a<24 else seed(a)
                if t.numerator%p==0:
                    skip.append(p)
                    continue
                w = local_finish(n,p,{v*p:z for v,z in x.items()})
        q,y = inspect(w)
        assert q==0 and y.denominator%(p**(1+int(3*p<=u)))==0
        W.append(w)
        Y.append(y)
    B = lcm(*(y.denominator for y in Y))
    A,coeff = bezout([int(B*y) for y in Y])
    assert gcd(A,B)==1 and 3*comb(m,m//2)%A==0
    v = {i:sum(c*w.get(i,0) for c,w in zip(coeff,W)) for i in range(m+1,u+1)}
    assert inspect(v)==(0,F(A,B))
    w = {i:A*J0.denominator*base.get(i,0)+(1-J0.numerator*B)*z for i,z in v.items()}
    q,t = inspect(w)
    assert q>0 and t==F(A,B)>0
    D = lcm(*range(1,u-m))
    harmonics = [0]
    for i in range(1,u+1):
        harmonics.append(harmonics[-1]+inv[i])
    assert (D*sum(z*harmonics[i-1] for i,z in w.items()))%L == 0
    print(f'n={n}  u={u}  components={len(W)}  omitted={skip}  A={A}  B.bits={B.bit_length()}'
          f'  height.bits={sum(map(abs,w.values())).bit_length()}  -log(J)/u={(log(B)-log(A))/u:.6f}')
    return w,t


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run Python without -O')
    for n in (map(int,argv[1:]) if argv[1:] else (3,4,6,9,12,16)):
        example(n)

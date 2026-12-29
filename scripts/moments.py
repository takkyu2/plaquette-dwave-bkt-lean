#!/usr/bin/env python3
"""Exact alternative check of the polynomial identities in Plaquette/Moments.

Compute in the 16-orbital Fock order by signed single-electron moves,
independently of the tensor-product reduction used by Lean.
"""
from collections import Counter
from itertools import product
from frames import action, clean, hop, dot, frames

def hopped(v,w):
    out = Counter()
    for (a,x),(b,y) in product(v.items(),w.items()):
        s = a + 256*b
        for i in range(16):
            t,z = hop(s,i,i^8)
            out[t] -= z*x*y
    return clean(out)

def sym(v):
    c = Counter(v)
    for s,z in v.items():
        c[(s >> 8) + (s & 255)*256] += z
    return clean(c)

def two(v,op):
    if op is None:
        return v
    c = Counter()
    for s,z in v.items():
        a,b = s & 255, s >> 8
        for u,w in action(a,op):
            c[u + 256*b] += z*w
        for u,w in action(b,op):
            c[a + 256*u] += z*w
    return clean(c)

def tensor(v,op=None):
    w = {k:two(z,op) for k,z in v.items()}
    return {(i,j,k,l):dot(w[i,j],v[k,l]) for (i,j),(k,l) in product(v,repeat=2)}

def value(m,x,y):
    return sum(z*x[i]*y[j]*x[k]*y[l] for (i,j,k,l),z in m.items())

def source(a,b):
    return {(i,j):hopped(x,y) for i,x in enumerate(a) for j,y in enumerate(b)}

def main():
    fs = frames()
    a,b = fs[18][1],fs[66][1]
    v = source(b,b)
    u = source(a,b)
    mS = tensor(source(a,a))
    mB,mT,mD,mU = (tensor(v,op) for op in [None,'T','D','U'])
    mSB = tensor(u)
    mM = tensor({k:sym(w) for k,w in u.items()})
    # Degree at most four per variable. All comparisons are in Z.
    grid = range(-2,3)
    for a,c,p,r in product(grid,repeat=4):
        x,y = (a,1,c),(p,1,r)
        S,B = a*a+2+c*c,3*p*p+4+r*r
        t,L = 2*(a+c),3*p+r
        assert value(mS,x,x) == 16*(3*S*S-2*t*t-4*(1+a*c)**2)
        assert value(mB,y,y) == 16*(4*B*B-8*L*L)
        assert value(mSB,x,y) == 16*(4*S*B-4*t*L)
        assert value(mM,x,y) == 32*(4*S*B-L*L-6*t*L-t*t)
        assert value(mT,y,y) == -128*L*(15*p*p-6*p*r+7*r*r+16)
        assert value(mD,y,y) == 0
        assert value(mU,y,y) == 64*(9*p**4+12*p*p*r*r+18*p*p-24*p*r+3*r**4+14*r*r+32)
    print('16-orbital signed hopping: all 7 polynomial identities on 625 integer inputs')
    print('degree per variable <= 4; all residuals zero')
    for m in [mS,mB,mSB,mM,mT,mD,mU]:
        print('ordered coefficients: nonzero', sum(v != 0 for v in m.values()),
              'l1', sum(map(abs,m.values())), 'checksum', sum((i+1)*v for i,v in enumerate(m.values())))

if __name__ == '__main__':
    main()

"""Make the positive row multipliers used by the five-cell inequality.
The floats only select integers. Lean checks every integer inequality.
Run under single-threaded BLAS and HiGHS, in a separate output directory.
"""
from itertools import product
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

def key(X):
    return X[0]*101 + sum([0,1,5,25][i] for i in X[1:])

def operators():
    cells=sorted(set((X[0],*sorted(X[1:])) for X in product(range(4),repeat=5)))
    pos = {key(X):i for i,X in enumerate(cells)}
    W=np.zeros((8,len(cells),len(cells)))
    for i,X in enumerate(cells):
        m=np.array([q.bit_count()-1 for q in X])
        u=np.array([(q&1)-(q>>1) for q in X])
        def index(j,x,z=0):
            y=list(X)
            y[j]^=x
            y[0]^=z
            return pos[key(y)]
        for a in range(5):
            j=0 if a==0 else 6
            W[j,i,i]+=1/(8*(4 if a else 1))
            if m[a]==0:
                W[j,i,index(a,3)]+=1/(8*(4 if a else 1))
            W[j+1,i,i]+=m[a]**2/(4*(4 if a else 1))
        for a in range(1,5):
            W[3,i,i]-=m[0]*m[a]/16
            W[5,i,i]-=u[0]*u[a]/16
            for j,k in product(range(2),repeat=2):
                if (X[0]>>j)%2!=(X[a]>>k)%2:
                    target=index(a,1<<k,1<<j)
                    W[2,i,target]+=1/64
                    W[4,i,target]+=(-1)**(j+k)/64
    return W,pos

def price(j,v,w,r0):
    tau,ell,k,h=.62,.85,-.04,.285
    r,u=(1+j)*r0,(v+w)*r0
    a0,a1=.831,.381
    cc=a0/(8*tau); dd=a1/(8*tau)
    a=.5-cc*(r+u)-ell*r
    z=cc*(r+u)+ell*u/2
    vals=[a-k,z-h,.5-cc-dd*v-ell,-cc*v-dd-ell*v/2,-cc*j-dd*w-ell*j,-cc*w-dd*j-ell*w/2,k,h]
    return np.array(vals),ell*(.21*r-.04*u+.1088)-a0*tau/8

def run():
    W,pos=operators()
    for n,X in enumerate(product([.004,.051],[1.10,1.25],[.01,.11],[.62,.625])):
        c,b=price(*X)
        A=np.tensordot(c,W,axes=1)+(b-.0011)*np.eye(len(pos))
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore",category=OptimizeWarning)
            res=linprog(np.ones(len(pos)),-A,np.zeros(len(A)),bounds=(1,None),method="highs-ds",
                options={"threads":1})
        assert res.success
        d=[round(x*200000) for x in res.x]
        assert min(d)>0 and max(d)<=2**24 and min((A@d)/d)>-.0001
        print(n,sum((d[i]-1)<<(24*k) for k,i in pos.items()))
if __name__=="__main__":
    run()

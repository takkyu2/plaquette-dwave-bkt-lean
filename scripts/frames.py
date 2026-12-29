#!/usr/bin/env python3
"""Simultaneous invariant blocks of the four-site Fock Hamiltonian.
All signed actions use the up-then-down occupation order. Integer arithmetic.
"""
from math import gcd
from collections import Counter

def spin(s):
    return (s & 15).bit_count(), (s >> 4).bit_count()

def doublon(s):
    return (s & (s >> 4)).bit_count()

def create(s, i, sign=1):
    if s >> i & 1:
        return s, 0
    return s ^ (1 << i), sign * (-1)**((s & ((1 << i)-1)).bit_count())

def destroy(s, i, sign=1):
    if not s >> i & 1:
        return s, 0
    return s ^ (1 << i), sign * (-1)**((s & ((1 << i)-1)).bit_count())

def hop(s, i, j):
    t, z = destroy(s, j)
    return create(t, i, z)

def action(s, op):
    if op in ('T','D'):
        for i in range(8):
            for j in range(4*(i//4),4*(i//4)+4):
                if i != j and (abs(i-j)==2) == (op=='D'):
                    t, z = hop(s, i, j)
                    if z:
                        yield t, -z
    elif op in ('raise','lower'):
        for i in range(4):
            t, z = hop(s, i, i+4) if op=='raise' else hop(s, i+4, i)
            if z:
                yield t, z
    elif op=='pair':
        for i in range(4):
            j=(i+1)%4
            for a,b in ((i,j),(j,i)):
                t,z = create(s, b+4)
                u,y = create(t, a, z)
                if y:
                    yield u, y*(-1)**i
    elif op=='A':
        t,z=0,1
        for i in reversed(range(8)):
            if s>>i & 1:
                t,z=create(t,4*(i//4)+(-i)%4,z)
        yield t,z
    elif op=='R':
        t,z=0,1
        for i in reversed(range(8)):
            if s>>i & 1:
                t,z=create(t,4*(i//4)+(i+1)%4,z)
        yield t,z
    elif op=='U':
        yield s,doublon(s)
    else:
        raise KeyError(op)

def act(v, op):
    w=Counter()
    for s,c in v.items():
        for t,z in action(s,op):
            w[t]+=z*c
    return clean(w)

def clean(w):
    return {s:c for s,c in sorted(w.items()) if c}

def add(a,b,k=1,l=1):
    w=Counter({s:k*c for s,c in a.items()})
    for s,c in b.items():
        w[s]+=l*c
    return clean(w)

def dot(a,b):
    return sum(c*b.get(s,0) for s,c in a.items())

def norm(v):
    return dot(v,v)

def reduce(v):
    if v:
        g=gcd(*v.values())
        if next(iter(v.values()))<0:
            g=-g
        v={s:c//g for s,c in v.items()}
    return v

def project(v,basis):
    for w in basis:
        if (d:=dot(w,v)):
            v=reduce(add(v,w,norm(w),-d))
    return reduce(v)

def seeds(k,l):
    states=[s for s in range(256) if spin(s)==(k,l)]
    hi=min(k+l,8-k-l)
    spinvals=[(d-(k-l))*(d+(k-l)+2)//4 for d in range(abs(k-l),hi+1,2)]
    for z in spinvals:
        for p in (1,-1):
            for a in (1,-1):
                for r in ((1,-1) if p==1 else (0,)):
                    for s in sorted(states,key=lambda s:(doublon(s),s)):
                        v={s:1}
                        for y in spinvals:
                            if z!=y:
                                v=add(act(act(v,'raise'),'lower'),v,1,-y)
                        v=add(v,act(act(v,'R'),'R'),1,p)
                        v=add(v,act(v,'A'),1,a)
                        if r:
                            v=add(v,act(v,'R'),1,r)
                        if v:
                            yield reduce(v),(k,l,z,p,a,r)

def blocks(k,l):
    basis=[]
    for v,label in seeds(k,l):
        v=project(v,basis)
        if not v:
            continue
        sub=[v]
        basis.append(v)
        for a in sub:
            for op in ['T','D']:
                for d in range(5):
                    b=project({s:c for s,c in act(a,op).items() if doublon(s)==d},basis)
                    if b:
                        sub.append(b)
                        basis.append(b)
        yield sub,label
    assert len(basis)==sum(1 for s in range(256) if spin(s)==(k,l))

def mat(sub,op):
    return tuple(tuple(dot(v,act(w,op)) for w in sub) for v in sub)


def exact(a,b):
    assert a%b==0
    return a//b

def record(b,l):
    k,j=l[:2]
    weight=tuple(exact(144,norm(v)) for v in b)
    dbl=tuple(doublon(next(iter(v))) for v in b)
    assert all(doublon(s)==d for v,d in zip(b,dbl) for s in v)
    def weighted(op):
        return tuple(tuple(exact(144*dot(v,act(w,op)),norm(v)*norm(w))
                           for w in b) for v in b)
    return (k+j,weight,dbl,weighted('T'),weighted('D'))

def frames():
    r=[]
    for k in range(5):
        for j in range(5):
            for b,l in blocks(k,j):
                if l==(1,1,0,1,1,1):
                    b=[b[2],b[0],b[1]]
                if l==(2,2,0,1,-1,-1):
                    b=[{s:-c for s,c in b[0].items()},b[1],b[2]]
                r.append((record(b,l),b,l))
    return r

def fmt(t):
    if isinstance(t,tuple):
        return '!['+', '.join(map(fmt,t))+']'
    return str(t)

def showrow(v):
    return '['+', '.join(f'({s},{z})' for s,z in v.items())+']'

def make_lean(blocks):
    bands={}
    for j,(b,v,label) in enumerate(blocks):
        if b not in bands:
            bands[b]=j
            n,w,u,t,d=b
            print(f'def band{j} : Band := ⟨{len(w)}, {n}, {fmt(w)}, {fmt(u)},')
            print(f'  {fmt(t)},')
            print(f'  {fmt(d)}⟩')
            print()
        print(f'def f{j} : Frame := ⟨band{bands[b]}, ![')
        print(',\n'.join('  '+showrow(v0) for v0 in v)+']⟩')
        print()

def begin(module):
    print(f"""module

public import Plaquette.{module}

/-! Generated by scripts/frames.py. All data are checked inside Lean. -/

@[expose] public section
noncomputable section
namespace Plaquette.Local
open Matrix

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
""")

def end():
    print("end Plaquette.Local")


def packets(bs):
    for k in range(5):
        for j in range(5):
            states=[str(s) for s in range(256) if spin(s)==(k,j)]
            ids=[i for i,(_,_,l) in enumerate(bs) if l[:2]==(k,j)]
            yield f'p{k}{j}',states,ids

def frame_list(ids):
    return '['+', '.join('f'+str(j) for j in ids)+']'

def tables():
    begin('Packet')
    bs=frames()
    make_lean(bs)
    names=[]
    for name,mask,ids in packets(bs):
        names.append(name)
        print(f'def {name} : Packet := ⟨['+', '.join(mask)+'],')
        print('  '+frame_list(ids)+'⟩\n')
    print('def packets : List Packet := [')
    for j in range(5):
        print('  '+', '.join(names[5*j:5*j+5])+(',' if j<4 else ']'))
    print()
    printslices=[('groupA',0,18),('groupB',19,66),('groupC',67,len(bs))]
    assert bs[18][2]==(1,1,0,1,1,1) and bs[66][2]==(2,2,0,1,-1,-1)
    for a,lo,hi in printslices:
        print(f'def {a} : List Frame := [')
        for j in range(lo,hi,10):
            print('  '+frame_list(range(j,min(j+10,hi)))[1:-1]+(',' if j+10<hi else ']'))
        print()
    print("""def highFrames := groupA ++ groupB ++ groupC

theorem split_frames :
    flatten packets = groupA ++ f18 :: (groupB ++ f66 :: groupC) := by rfl
""")
    end()

def checked():
    begin('Tables')
    bs=frames()
    names=[]
    for name,mask,ids in packets(bs):
        names.append(name)
        print(f'theorem {name}_cover : {name}.check = true := by decide +kernel')
        print(f'theorem {name}_inter : {name}.frames.all Frame.interAll = true := by decide +kernel')
        print()
    print('theorem states_once : once packets = true := by decide +kernel\n')
    for mode in ['cover','inter']:
        if mode=='cover':
            print('theorem states_cover : packets.all Packet.check = true := by')
            print('  simp only [packets,List.all_cons,List.all_nil,')
        else:
            print('theorem full_inter : (flatten packets).all Frame.interAll = true := by')
            print('  simp only [packets,flatten,List.flatMap_cons,List.flatMap_nil,')
            print('    List.all_append,List.all_nil,')
        for j in range(5):
            print('    '+', '.join(n+'_'+mode for n in names[5*j:5*j+5])+',')
        print('    Bool.and_true]\n')
    print("""theorem full_energy (U d X Y δ : ℝ) (x : Vec) :
    ((flatten packets).map fun f => f.energy U d X Y δ x).sum =
      144 * (x ⬝ᵥ (shifted U d X Y δ *ᵥ x)) :=
  packet_energy packets states_cover states_once full_inter U d X Y δ x
""")
    end()

if __name__=='__main__':
    import sys
    dict(tables=tables,checked=checked)[sys.argv[1]]()

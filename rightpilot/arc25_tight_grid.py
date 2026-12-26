"""Integer-grid diagnostic matching the S27 fixed-gate interval operations."""
from fractions import Fraction as Q
from math import isqrt

S = 10**14
def ceildiv(a,b): return -((-a)//b)
def point(x):
    x = Q(x)*S
    return (x.numerator//x.denominator,ceildiv(x.numerator,x.denominator))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    p = (x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1])
    return (min(p)//S,ceildiv(max(p),S))
def ca(x,y): return (add(x[0],y[0]),add(x[1],y[1]))
def cn(x): return (neg(x[0]),neg(x[1]))
def cm(x,y):
    return (sub(mul(x[0],y[0]),mul(x[1],y[1])),
            add(mul(x[0],y[1]),mul(x[1],y[0])))
def cs(x,y): return (mul(x,y[0]),mul(x,y[1]))
Z=point(0); ONE=(point(1),Z); I=(Z,point(1)); ZERO=(Z,Z)
LABELS=((0,8,15),(12,20,3),(21,5,12),(9,17,0),(23,7,14),
        (11,19,2),(22,6,13),(10,18,1),(4,12,17),(16,0,5))
def root_bounds(x):
    x=Q(x); n=isqrt(x.numerator*S*S//x.denominator)
    return n
def roots(lo,hi):
    return ((root_bounds(1-hi),root_bounds(1-lo)+1),
            (root_bounds(lo),root_bounds(hi)+1))
def trig(x):
    x=Q(x); e=Q(1,10**9)
    c=1-x**2/2+x**4/24-x**6/720+x**8/40320-x**10/3628800+x**12/479001600
    s=x-x**3/6+x**5/120-x**7/5040+x**9/362880-x**11/39916800
    def interval(v): return (point(v-e)[0],point(v+e)[1])
    return (interval(c),interval(s))
SHIFT=trig(Q(7,100))
Q0=((96592582628906,96592582628907),(-25881904510253,-25881904510251))
def vectors(lo,hi):
    a,b=roots(lo,hi)
    n=(a,neg(b)); p=cm(cm(SHIFT,n),cn(I)); ni=cm(I,n)
    normals=[ONE,cn(ONE),n,cn(n),Q0,cn(Q0),p,cn(p),ni,cn(ni)]
    x=(neg(b),a); e=(neg(a),neg(b))
    return [[v,cs(b,cm(x,v)),cs(a,cm(e,v))] for v in normals]
def cut(v,mask):
    out=[]
    for vs,labels in zip(v,LABELS):
        take=[i for i,l in enumerate(labels) if mask>>l&1]
        out.append(vs[take[0]] if len(take)==1 else
                   cn(vs[next(i for i in range(3) if i not in take)]) if len(take)==2 else ZERO)
    return out
def peak(lo,hi,weights,split,masks):
    v=vectors(lo,hi); w=list(map(point,weights)); sp=point(split)
    best=0
    for m in masks:
        x=ZERO
        for wi,vi in zip(w,cut(v,m)): x=ca(x,cs(wi,vi))
        sign=int(bool(m>>24&1))-int(bool(m&1))
        if sign: x=ca(x,(sp if sign==1 else neg(sp),Z))
        best=max(best,max(abs(t) for t in x[0])**2+max(abs(t) for t in x[1])**2)
    return Q(best,S*S)

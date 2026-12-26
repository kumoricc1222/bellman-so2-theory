"""Inspect historical rectangles using the Lean LargeBox interval expressions.

All comparisons are rational. This diagnostic proposes boxes for Lean; the
Lean kernel must still certify each squareBound and the mass obligations.
"""
from fractions import Fraction as Q
from math import isqrt, factorial
from pathlib import Path
import json

SOURCE = Path(__file__).resolve().with_name("proposal.json")
SCALE = 10**14

class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = Q(lo), Q(lo if hi is None else hi)
        assert self.lo <= self.hi
    def __add__(self, x):
        x=interval(x); return I(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,x): return self+-interval(x)
    def __rsub__(self,x): return interval(x)+-self
    def __mul__(self,x):
        x=interval(x)
        p=[self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi]
        return I(min(p),max(p))
    __rmul__=__mul__

def interval(x): return x if isinstance(x,I) else I(x)
def down(x): return Q((x*SCALE).numerator//(x*SCALE).denominator,SCALE)
def up(x): return -down(-x)
def sqrt_bounds(x, places=24):
    s=10**places; k=isqrt((x*s*s).numerator//(x*s*s).denominator)
    return Q(k,s), Q(k if Q(k,s)**2==x else k+1,s)
def trig_poly(x, cosine):
    if cosine:
        return sum(((-1)**k*x**(2*k)/factorial(2*k) for k in range(7)),Q(0))
    return sum(((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(6)),Q(0))
def box(z,s):
    al=sqrt_bounds(1-z.hi)[0]; ah=sqrt_bounds(1-z.lo)[1]
    bl=sqrt_bounds(z.lo)[0]; bh=sqrt_bounds(z.hi)[1]
    eps=Q(1,10**9)
    c=I(down(trig_poly(s.hi,True)-eps),up(trig_poly(s.lo,True)+eps))
    v=I(down(trig_poly(s.lo,False)-eps),up(trig_poly(s.hi,False)+eps))
    return [z,I(al,ah),I(bl,bh),c,v],(al,ah,bl,bh)

def neg(u): return (-u[0],-u[1])
ZERO=(I(0),I(0))
def pick3(m,i,j,k,u,v,t):
    bits=tuple((m>>x)&1 for x in (i,j,k))
    return {(0,0,0):ZERO,(0,0,1):t,(0,1,0):v,(0,1,1):neg(u),
            (1,0,0):u,(1,0,1):neg(v),(1,1,0):neg(t),(1,1,1):ZERO}[bits]
def pick2(m,i,j,u):
    return ZERO if (m>>i&1)==(m>>j&1) else u if m>>i&1 else neg(u)
MASKS=[1,2,3,4,6,7,8,12,14,15,16,24,28,30,31,63,127,255,256,512,768,1024,
       1536,1792,2048,3072,3584,3840,4096,6144,7168,7680,7936,8192,12288,14336,15360,15872,16128]
def square_bound(v,w,m):
    z,a,b,c,s=v; ac=a*c; bs=b*s; ass=a*s; bc=b*c; ab=a*b
    cols=[pick3(m,0,9,4,(I(1),I(0)),(-(1-z),-ab),(-z,ab)),
          pick3(m,13,3,8,(ac+bs,ass+-bc),(-bs,bc),(-ac,-ass)),
          pick3(m,0,10,5,(a,I(0)),(I(0),-b),(-a,b)),
          pick2(m,14,0,(I(1),I(0))),pick2(m,7,8,(-c,-s))]
    x=sum((w[i]*cols[i][0] for i in range(5)),I(0))
    y=sum((w[i]*cols[i][1] for i in range(5)),I(0))
    return (x*x+y*y).hi

def load():
    d=json.loads(SOURCE.read_text(encoding="utf-8"))
    return d["rectangles"],{p["z"]:Q(p["mass_upper"]) for p in d["point_targets"]}

def main():
    rows,targets=load(); fails=[]; worst=(Q(-1),None)
    for i,row in enumerate(rows):
        z=I(*row["z"]);s=I(*row["sigma"])
        v,_=box(z,s);w=list(map(Q,row["weights_rational"]))
        vals=[square_bound(v,w,m) for m in MASKS]
        mx=max(vals)
        if mx>worst[0]: worst=(mx,i)
        if mx>1: fails.append((i,float(mx),MASKS[vals.index(mx)]))
        assert min(w)>=0 and sum(w[:3])>=targets[row["z"][0]]
    print("rows",len(rows),"fails",fails,"worst",float(worst[0]),"row",worst[1])

if __name__=="__main__": main()

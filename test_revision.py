"""Exact finite checks for the review. No Lean files or input data are changed."""
from itertools import permutations
if not __debug__: raise RuntimeError('Run without -O')

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def norm2(a): return dot(a,a)
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def J(a): return (-a[1],a[0])
def total(vs):
    z=(0,0)
    for w in vs: z=add(z,w)
    return z

P={'A':(1,0),'B':(0,0),'C':(0,1)}
def winners(w):
    return {x for x in P if dot(w,P[x])==max(dot(w,p) for p in P.values())}
a,b,c=(0,0),(-1,0),(0,-1)
assert det(sub(b,a),sub(c,a))==1
rays=(J(sub(c,a)),J(sub(a,b)),J(sub(b,c)))
assert total(rays)==(0,0)
assert all(len(winners(w))==1 for w in rays)
W={next(iter(winners(w))):w for w in rays}
assert W=={'A':(1,0),'B':(-1,-1),'C':(0,1)}
path='ABC'
edge_sq=lambda s:[norm2(sub(P[x],P[y])) for x,y in zip(s,s[1:])]
assert edge_sq(path)==[1,1] and all(min(edge_sq(s))>=1 for s in permutations(path))
tails=[total(W[x] for x in path[m:]) for m in (1,2)]
assert list(map(norm2,tails))==[1,1]
boundary='ACB'
assert det(sub(P['C'],P['A']),sub(P['B'],P['A']))==1
p,q='A','AC'
assert boundary.startswith(p) and boundary.startswith(q)
assert q[len(p):]==path[2:] # TraceBlock, no rotation
# Angular order in eighth-turns. Each ray is an exact multiple of the specified direction.
directions=[(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
u,v=6,4
assert winners(directions[u])=={'A','B'} and winners(directions[v])=={'B','C'}
for pre,t in [(p,u),(q,v)]:
    face=winners(directions[t])
    assert len(face&set(pre))==len(face-set(pre))==1 # former face-only condition
assert directions[u]!=(1,1) # intended split A|C is AC
def lift(c,t): return (t-c-1)%8+c+1
def profile(c,t,pre):
    def load(w):
        th=lift(c,directions.index(w))
        if th==t or th==c+8: return w if winners(w)<=set(pre) else (0,0)
        return w if th<t else (0,0)
    return total(load(w) for w in rays)
for seam in [1,4,6]: # AC, CB, BA are all non-strict support directions
    assert len(winners(directions[seam]))==2
    x,y=lift(seam,u),lift(seam,v)
    diff=sub(profile(seam,y,q),profile(seam,x,p))
    assert norm2(diff)==2
    # Necessary samples of Separates. All eight rays are checked, including ties.
    def separated(pre,t):
        for k in range(seam+1,seam+8):
            face=winners(directions[k%8])
            if face & set(pre) and k>t: return False
            if face - set(pre) and k<t: return False
        return True
    assert not (separated(p,x) and separated(q,y))
    order=''.join(sorted(P,key=lambda z:lift(seam,directions.index(W[z]))))
    assert order=={1:"CBA",4:"BAC",6:"ACB"}[seam]
    cuts=[seam]+sorted(lift(seam,k) for k in (1,4,6) if k!=seam)+[seam+8]
    for i,t in enumerate(cuts):
        assert separated(order[:i],t)
        assert profile(seam,t,order[:i])==total(W[z] for z in order[:i])
    for m in [1,2]:
        found=0
        for i in range(4):
            for j in range(4):
                block=order[i:j] if i<=j else order[i:]+order[:j]
                if sorted(block)!=sorted(path[m:]): continue
                left=profile(seam,cuts[i],order[:i])
                right=profile(seam,cuts[j],order[:j])
                assert sub(right,left)==tails[m-1] and norm2(sub(right,left))==1
                found+=1
        assert found>0
    print('C6 seam',seam,order,'both true tails retained, spurious squared norm',norm2(diff),'rejected')
# C7: derivative <= 1/2 and invariant box, but the center-residual test at c=0 fails.
# g(x)=(x*x+3)/4, 0 <= x*x <= 1 on [-1,1].
from fractions import Fraction as Q
assert Q(3,4)>1-Q(1,2) and Q(3+1,4)==1
print('C7 self-map: g(0) = 3/4 > 1/2, g([-1,1]) = [3/4,1]')
# C3: first occurrence versus last occurrence
s='ABAC'
assert ''.join(dict.fromkeys(s))=='ABC' and ''.join(dict.fromkeys(s[::-1]))[::-1]=='BAC'
print('C3 first ABC, last BAC')

# C8: gamma(t)=t with nodes i²/n². Equal-time interpolation stays 1/4 away.
for n in (2,4,16,64):
    ts=[Q(i*i,n*n) for i in range(n+1)]
    assert max(b-a for a,b in zip(ts,ts[1:]))==Q(2*n-1,n*n)
    assert Q(1,2)-ts[n//2]==Q(1,4)
    for a,b in zip(ts,ts[1:]):
        t=(a+2*b)/3
        assert a+(t-a)/(b-a)*(b-a)==t
print('C8 nonuniform time nodes: equal-time error 1/4, original-time interpolation exact')

# Two sources at O before a zero displacement, example from the geometry review.
# Work in exact rationals. The sloping sides have squared length 101/100.
vertices=[(0,0),(-Q(1,10),1),(Q(1,10),1)]
loads=[(-2,-Q(1,2)),(2,-Q(1,2)),(0,1)]
assert total(loads)==(0,0)
assert all(dot(w,vertices[0])>max(dot(w,x) for x in vertices[1:]) for w in loads[:2])
assert [dot(loads[-1],x) for x in vertices]==[0,1,1]
assert sorted(norm2(sub(x,y)) for x,y in permutations(vertices,2))==[Q(1,25)]*2+[Q(101,100)]*4
assert norm2(total(loads[:2]))==1 and norm2((0,Q(1,2)))==Q(1,4)
assert all(norm2(w)==Q(17,4) for w in loads[:2])
print('C4/C5 virtual prefix squared norm 17/4, true tests 1 and 1/4')
# General support perturbation scales with the length of the query.
e=Q(1,17)
assert dot((2,0),(e,0))-dot((2,0),(0,0))==2*e>e
print('C8 support shift 2 epsilon for a query of norm 2')

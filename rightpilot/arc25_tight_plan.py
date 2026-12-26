"""Choose merged rational windows using the same integer grid as S27."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import arc25_tight_grid as grid

ROOT=Path(__file__).resolve().parents[1]
H=ROOT.parent/"sources/restored/history/research_bundle/project/research"
SOURCE=H/"arc_global_calibration_2026-10-21.json"
PART=H/"lower_z_refined_order_partition_2026-10-20.json"
HASHES={SOURCE:"b8c320d83809708deacc35d6c7c6fa19fb644506ca4b1e73c2480e7560026120",
        PART:"8fc458eedb956cbf8dc1e441c6090e3215ba01a9faed95e2f7d0bd9b110d8d1d"}
BLOCKS=[(0,31,Q(2097810,10**6)),(32,64,Q(2097531,10**6)),
        (65,98,Q(2097239,10**6)),(99,100,Q(209694,100000))]
def load():
    for p,h in HASHES.items():
        if sha256(p.read_bytes()).hexdigest()!=h: raise ValueError(f"digest mismatch: {p}")
    cells=json.loads(SOURCE.read_bytes())["cells"]
    groups=json.loads(PART.read_bytes())["groups"]
    pos=[0,6,2,3,4,10,5,13,7,8,9,11,12,18,14,15,16,22,17,1,19,20,21,23,24]
    kept=[0,1,2,3,4,6,7,8,9,10,11,12,14,15,16,17,18,20,21,22,23,24]
    mp={c:pos[k] for c,k in zip("TAdpoWBvqJkMertCUysHhF",kept)}
    masks={j:[sum(1<<mp[c] for i,c in enumerate(groups[j]["cyclic"]) if m>>i&1)
              for m in groups[j]["masks"]] for j in (6,10)}
    zs=[tuple(map(Q,c["z"])) for c in cells]
    if len(zs)!=101 or zs[0][0]!=Q(237,1000) or zs[-1][1]!=Q(119,500) or any(
            zs[i][1]!=zs[i+1][0] for i in range(100)): raise ValueError("invalid coverage")
    return cells,zs,masks
def weights(row,mass):
    w=list(map(Q,row["weights_rational"]))+[Q(0)]*3
    v=[w[0],w[1],w[3],w[4],w[5],w[6],w[9],Q(0),w[7],w[8]]
    if min(v)<0 or sum(v)<=0: raise ValueError("invalid weights")
    f=mass/sum(v)
    return [x*f for x in v],w[2]*f
def plan():
    cells,zs,masks=load()
    rows=[]
    for g,lo,hi,t in [(6,0,100,Q(1049,500))]+[(10,a,b,t) for a,b,t in BLOCKS]:
        def test(a,b):
            ks=sorted({a,(3*a+b)//4,(a+b)//2,(a+3*b)//4,b})
            best=None
            for k in ks:
                w,s=weights(cells[k]["finite_groups"][g],t+Q(1,10**8))
                p=grid.peak(zs[a][0],zs[b][1],w,s,masks[g])
                if best is None or p<best[0]: best=(p,k)
            return best
        a=lo
        while a<=hi:
            p,k=test(a,a)
            if p>=1: raise ValueError(f"single cell fails: {g} {a}, norm^2={float(p)}")
            end=a
            l,r=a+1,hi
            while l<=r:
                mid=(l+r)//2
                q,j=test(a,mid)
                if q<1:
                    end,p,k=mid,q,j
                    l=mid+1
                else:
                    r=mid-1
            rows.append((g,a,end,k,t,p))
            a=end+1
    return rows
if __name__=="__main__":
    rows=plan()
    for g,a,b,k,t,p in rows:
        print(g,a,b,"source",k,"threshold",t,"norm2",float(p))
    print("windows",len(rows))

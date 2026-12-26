import hashlib, importlib.util, json
from fractions import Fraction as Q
from pathlib import Path
import argparse
root=Path(__file__).resolve().parents[2]
source=root.parent/'sources/restored/history/research_bundle/project/research/lower_z_refined_global_certificate_2026-10-20.json'
digest='8ad2e293f7ae925bb0e277b5724c5f93a05078e37154f04477d48eef7719662a'
spec=importlib.util.spec_from_file_location('large',root/'rightpilot/large/generate.py')
g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
q=g.q

def module(data,start,end):
    out=['import Bellman.RightPilot.RefinedLargeValid',
         'open Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot Bellman.RightPilot.Large',
         'namespace Bellman.RightPilot.RefinedLarge.Data',
         'set_option maxHeartbeats 0','set_option maxRecDepth 10000']
    strips=data['large_strips']
    for i in range(start,end):
        s=strips[i]
        for j,r in enumerate(s['rectangles']):
            fake={'order_coverage':{'masks':data['adaptive_order_coverage']['masks']},
                  'large_strips':[{'sigma_rational':s['sigma_rational'],'rectangles':[r]}]}
            part=g.make_data(fake,0,1)
            part=part[part.index('def box_r0_0'):part.index('theorem row_0')]
            part=part.replace('r0_0',f'r{i}_{j}').replace('419 / 200','20966 / 10000').replace('419/200','20966/10000').replace('6/25 ≤ z','119/500 ≤ z').replace('z ≤ zEvent','z ≤ 6/25')
            out.append(part)
    def zcover(i,lo,hi):
        rs=strips[i]['rectangles']
        if hi-lo==1:
            zl,zh=map(Q,rs[lo]['z_rational'])
            name=f'rect_{i}_{lo}'
            out.extend([f'theorem {name} {{z σ : ℝ}} (a : ({q(zl)} : ℝ) ≤ z) (b : z ≤ ({q(zh)} : ℝ))',
                f'    (s : ({q(g.sigma_range(strips[i])[0])} : ℝ) ≤ σ ∧ σ ≤ ({q(g.sigma_range(strips[i])[1])} : ℝ))',
                '    (za : 119/500 ≤ z) (zb : z ≤ 6/25) : ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by',
                f'  exact ⟨_, sound_r{i}_{lo} ⟨a,b⟩ s za zb⟩'])
            return name
        mid=(lo+hi)//2
        l=zcover(i,lo,mid);r=zcover(i,mid,hi)
        zl=Q(rs[lo]['z_rational'][0]);cut=Q(rs[mid]['z_rational'][0]);zh=Q(rs[hi-1]['z_rational'][1])
        if Q(rs[mid-1]['z_rational'][1])!=cut: raise ValueError('z gap')
        sl,sh=g.sigma_range(strips[i]);name=f'zc_{i}_{lo}_{hi}'
        out.extend([f'theorem {name} {{z σ : ℝ}} (a : ({q(zl)} : ℝ) ≤ z) (b : z ≤ ({q(zh)} : ℝ))',
          f'    (s : ({q(sl)} : ℝ) ≤ σ ∧ σ ≤ ({q(sh)} : ℝ)) (za : 119/500 ≤ z) (zb : z ≤ 6/25) :',
          '    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by',
          f'  by_cases h : z ≤ ({q(cut)} : ℝ)',
          f'  · exact {l} a h s za zb',
          f'  · exact {r} (le_of_lt (lt_of_not_ge h)) b s za zb'])
        return name
    names=[]
    for i in range(start,end):
        rs=strips[i]['rectangles']; n=zcover(i,0,len(rs))
        if len(rs)==1: names.append((n,False))
        else: names.append((n,True))
    def cover(lo,hi):
        sl=g.sigma_range(strips[lo])[0];sh=g.sigma_range(strips[hi-1])[1]
        if hi-lo==1:
            n,_=names[lo-start];rs=strips[lo]['rectangles']
            zl=Q(rs[0]['z_rational'][0]);zh=Q(rs[-1]['z_rational'][1])
            name=f'row_{lo}'
            out.extend([f'theorem {name} {{z σ : ℝ}} (za : 119/500 ≤ z) (zb : z ≤ 6/25)',
             f'    (sl : ({q(sl)} : ℝ) ≤ σ) (sh : σ ≤ ({q(sh)} : ℝ)) : ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by',
             f'  apply {n} (by norm_num; linarith only [za]) (by norm_num; linarith only [zb]) ⟨sl,sh⟩ za zb'])
            return name
        mid=(lo+hi)//2;l=cover(lo,mid);r=cover(mid,hi);cut=g.sigma_range(strips[mid])[0]
        if g.sigma_range(strips[mid-1])[1]!=cut: raise ValueError('sigma gap')
        name=f'cover_{lo}_{hi}'
        out.extend([f'theorem {name} {{z σ : ℝ}} (za : 119/500 ≤ z) (zb : z ≤ 6/25)',
         f'    (sl : ({q(sl)} : ℝ) ≤ σ) (sh : σ ≤ ({q(sh)} : ℝ)) : ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by',
         f'  by_cases h : σ ≤ ({q(cut)} : ℝ)',f'  · exact {l} za zb sl h',
         f'  · exact {r} za zb (le_of_lt (lt_of_not_ge h)) sh'])
        return name
    cover(start,end)
    return '\n'.join(out+['end Bellman.RightPilot.RefinedLarge.Data',''])

def aggregate(data):
    strips=data['large_strips']; n=len(strips)
    out=[f'import Bellman.RightPilot.RefinedLargeData{i}' for i in range(0,n,10)]
    out+=['open Bellman.SO2.S26 Bellman.RightPilot',
          'namespace Bellman.RightPilot.RefinedLarge']
    def cover(lo,hi):
        if hi-lo<=10: return f'Data.cover_{lo}_{hi}'
        mid=lo+(((hi-lo+9)//10)//2)*10
        l=cover(lo,mid);r=cover(mid,hi)
        sl=g.sigma_range(strips[lo])[0];sh=g.sigma_range(strips[hi-1])[1]
        c=g.sigma_range(strips[mid])[0]
        name='refined_large_exists' if lo==0 and hi==n else f'merge_{lo}_{hi}'
        out.extend([f'theorem {name} {{z σ : ℝ}} (za : 119/500 ≤ z) (zb : z ≤ 6/25)',
          f'    (sl : ({q(sl)} : ℝ) ≤ σ) (sh : σ ≤ ({q(sh)} : ℝ)) :',
          '    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by',
          f'  by_cases h : σ ≤ ({q(c)} : ℝ)',
          f'  · exact {l} za zb sl h',
          f'  · exact {r} za zb (le_of_lt (lt_of_not_ge h)) sh'])
        return name
    cover(0,n)
    return '\n'.join(out+['end Bellman.RightPilot.RefinedLarge',''])

def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');args=p.parse_args()
    raw=source.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=digest: raise ValueError('source digest')
    d=json.loads(raw)
    for start in range(0,len(d['large_strips']),10):
        end=min(start+10,len(d['large_strips']))
        content=module(d,start,end)
        path=root/f'Bellman/RightPilot/RefinedLargeData{start}.lean'
        if args.check:
            if path.read_text(encoding='utf8')!=content: raise ValueError(str(path))
        else: path.write_text(content,encoding='utf8')
    path=root/'Bellman/RightPilot/RefinedLargeCoverage.lean'
    content=aggregate(d)
    if args.check:
        if path.read_text(encoding='utf8')!=content: raise ValueError(str(path))
    else: path.write_text(content,encoding='utf8')
    print('PASS',len(d['large_strips']),'strips')
if __name__=='__main__': main()

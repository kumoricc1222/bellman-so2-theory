"""Generate exact A-branch point checks for S25 fixed and sweep ceilings.

The frozen file contains point-box proposals. Lean checks their roots, parent
containment and mass bounds. B-branch points are deliberately excluded.
"""
import argparse
import json
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'Bellman/RightPilot/Continue25'
FROZEN = Path(__file__).with_name('continue25_price_points.json')
H = ROOT.parent/'sources/restored/history/research_bundle/project/research'
SOURCE = H/'arc_continuation_global_2026-10-21.json'
FIXED = Path(__file__).with_name('continue25_fixed_weights.json')
PARENTS = H/'arc_branch_resume_certificate_2026-10-20.json'
S = 10**14

def ceil6(x): return Q(-((-x.numerator*10**6)//x.denominator),10**6)
def radius(z):
    x=z*(1-z)
    return Q(isqrt(x.numerator*10**24//x.denominator),10**12)

def freeze():
    raw = SOURCE.read_bytes()
    if sha256(raw).hexdigest() != 'bd08aff17f1fdf2008fc9429d890fd21c87ef84c9e13173b199a04f71657f693':
        raise ValueError('unexpected historical source')
    d=json.loads(raw)
    parents=json.loads(PARENTS.read_bytes())['cells']
    fixed=json.loads(FIXED.read_text(encoding='utf-8'))
    requested={Q(w['lo']):Q(w['target']) for g in fixed['groups'] for w in g['windows']}
    for p in d['edge_cover']['point_targets']:
        z=Q(p['z']); t=ceil6(Q(p['mass_upper']))
        if z in requested and requested[z] != t: raise ValueError(('cap mismatch',z))
        requested[z]=t
    # The corresponding fixed/sweep gates admit this larger point ceiling.
    requested[Q(3603,16000)] = Q(2108728,10**6)
    points=[]
    for z,t in sorted(requested.items()):
        if z==Q(21,100): continue
        rows=[r for r in d['A_cells'] if Q(r['z'][0])<=z<=Q(r['z'][1])]
        choices=[]
        for r in rows:
            for side in (0,1):
                if Q(r['z'][side])==z:
                    choices.append((r['root']['parent_cell_index'],r['root']['endpoints'][side]['box']))
        if not choices:
            for p in d['edge_cover']['point_targets']:
                if Q(p['z'])==z:
                    choices.extend((v['parent_cell_index'],v['box']) for v in p['roots'] if v['branch']=='A')
        if not choices: raise ValueError(('missing A point',z))
        _,coords=choices[0]
        parent=next(i for i,c in enumerate(parents) if Q(c['z'][0])<=z<=Q(c['z'][1]))
        center=[round((Q(v[0])+Q(v[1]))*S/2) for v in coords]
        if (z*S).denominator != 1: raise ValueError(('non-grid z',z))
        points.append(dict(z=str(z),target=str(t),parent=parent,center=center,q=str(radius(z))))
    return dict(status='A point proposals; B at 21/100 excluded',source_sha256=sha256(raw).hexdigest(),
                fixed_sha256=sha256(FIXED.read_bytes()).hexdigest(),points=points)

HEADER = '''open Set Bellman.SO2 Bellman.RightPilot.Arc25
open Bellman.RightPilot.Arc25.Atlas Bellman.RightPilot.Arc25.Comparison
namespace Bellman.RightPilot.Continue25.Price
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false
'''

BASE = "import Bellman.RightPilot.Arc25.MassPoints\n\nopen Set Bellman.SO2 Bellman.RightPilot.Arc25\nopen Bellman.RightPilot.Arc25.Atlas Bellman.RightPilot.Arc25.Comparison\nnamespace Bellman.RightPilot.Continue25.Price\nset_option maxRecDepth 40000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\nprivate local instance : Add Formula := ⟨Formula.add⟩\nprivate local instance : Sub Formula := ⟨Formula.sub⟩\nprivate local instance : Neg Formula := ⟨Formula.neg⟩\nprivate local instance : Mul Formula := ⟨Formula.mul⟩\n\n/-- The cubic correction gives a sharper lower bound for the endpoint angle. -/\ndef estimatePrice : Formula :=\n  let z := Formula.coord 0\n  let p := Formula.coord 1\n  let q := Formula.coord 2\n  let r := Formula.coord 3\n  let one := Formula.lit 1\n  let a := Formula.sqrt (one-z)\n  let b := Formula.sqrt z\n  let t := b * Formula.inv a\n  let cr := Formula.cos r\n  let sr := Formula.sin r\n  let h := Formula.sqrt (one-z*(cr*cr))\n  let ss := b*h-a*b*cr\n  let cs := a*h+z*cr\n  let s := ss + ss*ss*ss * Formula.lit (1/6)\n  let il := Formula.inv (Formula.sqrt (p*p+q*q))\n  let ν := -(il*q) * Formula.inv b\n  let κ := cs + t*(-sr - -ss)\n  let η := -(il*p)\n  a*b*((κ + η) + (one-a)*ν + (one*Formula.inv a)*(r-s))\n\ntheorem estimatePrice_eval {z p q r : ℝ}\n    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :\n    estimatePrice.eval ![z,p,q,r] = approx z p q r\n      (Real.sin (endAngle z r) + (Real.sin (endAngle z r))^3/6) := by\n  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr\n  have hn : ‖pointP p q‖ = Real.sqrt (p*p+q*q) := by\n    rw [Complex.norm_def, Complex.normSq_apply]\n    rfl\n  have hx : (direction (pointP p q)).re = (Real.sqrt (p*p+q*q))⁻¹ * p := by\n    rw [direction, hn]\n    simp only [Complex.smul_re, smul_eq_mul, pointP]\n  have hy : (direction (pointP p q)).im = (Real.sqrt (p*p+q*q))⁻¹ * q := by\n    rw [direction, hn]\n    simp only [Complex.smul_im, smul_eq_mul, pointP]\n  have ha : Real.sqrt (1-z) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hz.2])).ne'\n  have hb : Real.sqrt z ≠ 0 := (Real.sqrt_pos.2 hz.1).ne'\n  simp [estimatePrice,Formula.eval,approx,weight,eta,nu,kappa,hx,hy,\n    u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,hc,hs,S28.radius,cosEnd,\n    sinEnd,height,legA,legB,div_eq_mul_inv,pow_two,ha,hb] <;> ring\n\ntheorem sin_cubic_le (x : ℝ) (hx : 0 ≤ x) :\n    Real.sin x + (Real.sin x)^3/6 ≤ x := by\n  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => y - Real.sin y - (Real.sin y)^3/6)\n      (1 - Real.cos y - (3 * (Real.sin y)^2 * Real.cos y)/6) y := by\n    convert ((hasDerivAt_id y).sub (Real.hasDerivAt_sin y)).sub\n      (((Real.hasDerivAt_sin y).pow 3).div_const 6) using 1 <;> ring\n  have hn (y : ℝ) : 0 ≤ 1 - Real.cos y - (3 * (Real.sin y)^2 * Real.cos y)/6 := by\n    have h := Real.sin_sq_add_cos_sq y\n    have h1 : Real.cos y ≤ 1 - (Real.sin y)^2/2 := by\n      nlinarith [sq_nonneg (Real.cos y - 1)]\n    have h2 := mul_le_mul_of_nonneg_right h1\n      (show 0 ≤ 1 + (Real.sin y)^2/2 by positivity)\n    nlinarith [sq_nonneg ((Real.sin y)^2)]\n  have hm : Monotone (fun y : ℝ => y - Real.sin y - (Real.sin y)^3/6) :=\n    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)\n      (fun y => by rw [(hd y).deriv]; exact hn y)\n  have h := hm hx\n  simp at h\n  linarith\n\ntheorem price_upper {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))\n    (hr : r ∈ Icc (0:ℝ) 1) : total z p q r ≤ estimatePrice.eval ![z,p,q,r] := by\n  rw [estimatePrice_eval hz hr]\n  have he := (endAngle_spec hz hr).2.2\n  have hs := sin_cubic_le (endAngle z r) he.1\n  have ha := legA_pos (by linarith only [hz.2] : z < 1)\n  unfold total mass approx\n  apply mul_le_mul_of_nonneg_left _ (radius_nonneg _)\n  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left\n    (sub_le_sub_left hs _) (one_div_nonneg.mpr ha.le))\n\ndef priceEnclose (B : Fin 4 → GridInterval) : Option GridInterval := do\n  let t ← estimatePrice.run (fun i => SlopeBox.const (ι := Fin 1) (B i))\n  return t.val\n\ntheorem priceEnclose_sound {B : Fin 4 → GridInterval}\n    {x : Fin 4 → ℝ} (h : ∀ i, (B i).Contains (x i)) {J : GridInterval}\n    (hc : priceEnclose B = some J) : J.Contains (estimatePrice.eval x) := by\n  simp only [priceEnclose,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc\n  obtain ⟨t,ht,rfl⟩ := hc\n  have v : ∀ i, (SlopeBox.const (ι := Fin 1) (B i)).Encloses\n      0 0 (x i) (x i) := fun i => SlopeBox.const_sound _ (h i)\n  exact (Formula.sound v ht).1\n\n/-- Identify a narrow root in a parent fibre and bound its normalized mass. -/\ntheorem point_bound {z : ℝ} {c parent : Cell} (hp : parent ∈ cells)\n    (hh : nested c.Z parent.Z ∧ nested c.P parent.P ∧\n      nested c.Q parent.Q ∧ nested c.R parent.R)\n    (hu : c.UniqueRoot) (ha : c.admissible) (hz : c.Z.Contains z)\n    (ht : z ∈ Ioo (0:ℝ) (1/2)) (q L : ℚ) (hq : 0 ≤ (q:ℝ)) (hL : 0 ≤ (L:ℝ))\n    (hr : (q:ℝ)^2 ≤ (1-z)*z)\n    (hj : (priceEnclose ![c.Z,c.P,c.Q,c.R]).any\n      (fun j => decide (j.rational.hi < q*L)) = true) :\n    mass z (Gap.P z) (Gap.r z) (Gap.s z) < (L:ℝ) := by\n  obtain ⟨x,⟨hx,he⟩,_⟩ := hu z hz\n  have hb : parent.Contains z (x 0) (x 1) (x 2) :=\n    ⟨nested_mem hh.1 hx.1,nested_mem hh.2.1 hx.2.1,\n      nested_mem hh.2.2.1 hx.2.2.1,nested_mem hh.2.2.2 hx.2.2.2⟩\n  have e : selected z = x := selected_eq ⟨⟨parent,hp,hb⟩,he⟩\n  have hz1 : z < 1 := by linarith only [ht.2]\n  have hrad : 0 < S28.radius z := mul_pos (legA_pos hz1) (legB_pos ht.1)\n  have hl : (q:ℝ) ≤ S28.radius z := by\n    apply (sq_le_sq₀ hq hrad.le).mp\n    rw [S28.radius,mul_pow,legA_sq hz1.le,legB_sq ht.1.le]\n    exact hr\n  have hr' : x 2 ∈ Icc (0:ℝ) 1 :=\n    (ha.range (x := x) hz ((Cell.domain_coords hz).mpr hx)).2\n  have hv : ∀ i, (![c.Z,c.P,c.Q,c.R] i : GridInterval).Contains\n      (![z,x 0,x 1,x 2] i) := by\n    intro i\n    fin_cases i\n    · exact hx.1\n    · exact hx.2.1\n    · exact hx.2.2.1\n    · exact hx.2.2.2\n  have hh' := price_upper (p := x 0) (q := x 1) ht hr'\n  apply lt_of_mul_lt_mul_left _ hrad.le\n  change total z (selected z 0) (selected z 1) (selected z 2) < _\n  rw [e]\n  cases h : priceEnclose ![c.Z,c.P,c.Q,c.R] with\n  | none => simp [h] at hj\n  | some j =>\n    simp only [h,Option.any_some,decide_eq_true_eq] at hj\n    have hc := (Rat.cast_lt (K := ℝ)).mpr hj\n    rw [Rat.cast_mul] at hc\n    exact ((hh'.trans (priceEnclose_sound hv h).2).trans_lt hc).trans_le\n      (mul_le_mul_of_nonneg_right hl hL)\n\nend Bellman.RightPilot.Continue25.Price\n"

def data_file(points, n):
    out = [f'import Bellman.RightPilot.Continue25.PriceBase\n/-! Generated by rightpilot/continue25_price.py. -/\n', HEADER]
    for i,p in points:
        z,t,q=map(Q,(p['z'],p['target'],p['q']))
        v=int(z*S); j=p['parent']; x,y,r=p['center']
        rx,ry,rr=(200000,300000,400000) if i == 19 else (10**6,)*3
        out.append(f'''private def point{i} : Cell :=
  ⟨⟨{v},{v}⟩,⟨{x-rx},{x+rx}⟩,⟨{y-ry},{y+ry}⟩,⟨{r-rr},{r+rr}⟩⟩

theorem price{i} :
    mass ({z}:ℝ) (Gap.P ({z}:ℝ)) (Gap.r ({z}:ℝ)) (Gap.s ({z}:ℝ)) < {t} := by
  have hu : (point{i}).UniqueRoot :=
    Cell.rootCheck_sound (Q := pre{j}) (by decide +kernel)
  have hp : cell{j} ∈ cells := List.mem_iff_getElem.mpr ⟨{j},by decide,rfl⟩
  have h := point_bound (z := ({z}:ℝ)) hp (c := point{i})
    (by decide +kernel) hu (by decide +kernel)
    (by rw [GridInterval.contains_iff]; norm_num [point{i},GridInterval.scale])
    (by norm_num) ({q}) ({t})
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  exact h
''')
    out.append('end Bellman.RightPilot.Continue25.Price\n')
    return '\n'.join(out)

def generate(data):
    pts=data['points']
    files={'PriceBase.lean':BASE}
    indexed=list(enumerate(pts))
    batches=[indexed[:1]]+[indexed[i:i+4] for i in range(1,len(pts),4)]
    for n,b in enumerate(batches): files[f'PriceData{n}.lean']=data_file(b,n)
    out=['\n'.join(f'import Bellman.RightPilot.Continue25.PriceData{i}' for i in range(len(batches))),HEADER]
    out.append('end Bellman.RightPilot.Continue25.Price\n')
    files['Price.lean']='\n'.join(out)
    return files

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--freeze',action='store_true')
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.freeze:
        if args.check: raise SystemExit('choose --freeze or --check')
        FROZEN.write_text(json.dumps(freeze(),indent=2)+'\n',encoding='utf-8',newline='\n')
    data=json.loads(FROZEN.read_text(encoding='utf-8'))
    files=generate(data)
    for name,body in files.items():
        path=OUT/name
        if args.check:
            if path.read_text(encoding='utf-8')!=body: raise SystemExit(f'mismatch: {name}')
        else: path.write_text(body,encoding='utf-8',newline='\n')
    print('PASS',len(files),'price files',len(data['points']),'A points')

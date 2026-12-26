"""Generate the Continue25 rectangle data and closed-cover proof.

The source certificate supplies rational weights. Square bounds are rechecked
by Lean. The target is the point mass upper rounded upward to 10^-6.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import ceil
import argparse
from diagnose import load, box, I

BASE=Path(__file__).resolve().parents[2]/"Bellman/RightPilot/Continue25"
CHECK=False
def q(x):
    x=Q(x)
    return f"({x.numerator} / {x.denominator} : ℚ)"
def data():
    rows,targets=load()
    return [(I(*r["z"]),I(*r["sigma"]),list(map(Q,r["weights_rational"])),
             Q(ceil(targets[r["z"][0]]*10**6),10**6)) for r in rows]
def write(name,s):
    path=BASE/name
    encodings=(s.encode("utf-8"),s.replace("\n","\r\n").encode("utf-8"))
    matches=path.exists() and path.read_bytes() in encodings
    if CHECK:
        if not matches:
            raise SystemExit(f"generated file differs: {path}")
        return
    if not matches:
        path.write_text(s,encoding="utf-8")
def main():
    rows=data()
    out="""import Bellman.RightPilot.Continue25.SweepRect

namespace Bellman.RightPilot.Continue25

"""
    for i,(z,s,w,t) in enumerate(rows):
        _,(al,ah,bl,bh)=box(z,s)
        out+=f"""def row{i} : Rect :=
  ⟨⟨{q(z.lo)}, {q(z.hi)}⟩, ⟨{q(s.lo)}, {q(s.hi)}⟩,
   {q(al)}, {q(ah)}, {q(bl)}, {q(bh)},
   ![{", ".join(q(v) for v in w)}], {q(t)}⟩

"""
    out+="def rows : Fin 90 → Rect :=\n  !["+", ".join(f"row{i}" for i in range(90))+"]\n\nend Bellman.RightPilot.Continue25\n"
    write("SweepRows.lean",out)
    # Each proof checks ten rows. Keeping batches separate bounds kernel memory.
    for b in range(9):
        text="""import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
        for i in range(10*b,10*b+10):
            text+=f"theorem good{i} : (rows {i}).Good := by\n  decide +kernel\n\n"
        text+=f"theorem checked{b} (j : Fin 10) : (rows ⟨{10*b} + j.val, by omega⟩).Good := by\n  fin_cases j\n"
        for i in range(10*b,10*b+10):
            text+=f"  · exact good{i}\n"
        text+="\n"
        write(f"SweepCheck{b}.lean",text+"end Bellman.RightPilot.Continue25\n")
    coverage(rows)
    aggregate()

def aggregate():
    out="".join(f"import Bellman.RightPilot.Continue25.SweepCheck{b}\n" for b in range(9))
    out+="""import Bellman.RightPilot.Continue25.SweepPartition

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25

theorem all_good (i : Fin 90) : (rows i).Good := by
"""
    for b in range(9):
        pad=" "*(2+2*b)
        if b<8: out+=f"{pad}by_cases h{b} : i.val < {10*b+10}\n{pad}·\n"
        sub=pad+"  " if b<8 else pad
        lo="0" if b==0 else f"{10*b}"
        out+=f"{sub}have hlo : {lo} ≤ i.val := by omega\n{sub}have he : (⟨{10*b} + i.val % 10, by omega⟩ : Fin 90) = i := Fin.ext (by dsimp; omega)\n{sub}simpa only [he] using checked{b} ⟨i.val % 10, by omega⟩\n"
        if b<8: out+=f"{pad}·\n"
    out+="""
theorem sweep_valid {z σ M : ℝ} (za : 21/100 ≤ z) (zb : z ≤ 237/1000)
    (sa : 0 ≤ σ) (sb : σ ≤ 513/1000)
    (hm : ∀ i : Fin 90, (rows i).Z.Contains z → M ≤ (rows i).target) :
    ∃ i : Fin 90, Bellman.RightPilot.ValidFor z σ M (fun j => ((rows i).w j : ℝ)) := by
  obtain ⟨i, hz, hs⟩ := cover za zb sa sb
  exact ⟨i, (rows i).sound (all_good i) hz hs (hm i hz)⟩

end Bellman.RightPilot.Continue25
"""
    write("SweepAll.lean",out)
def coverage(rows):
    cuts = sorted({v for z, _, _, _ in rows for v in (z.lo, z.hi)})
    assert cuts[0] == Q(21, 100) and cuts[-1] == Q(237, 1000)
    header = """import Bellman.RightPilot.Continue25.SweepTree

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def partition90 : Partition :=
"""
    def branch(items, axis, leaf, depth):
        pad = "  " * depth
        if len(items) == 1:
            return leaf(items[0], depth)
        n = len(items) // 2
        left = branch(items[:n], axis, leaf, depth + 1)
        right = branch(items[n:], axis, leaf, depth + 1)
        return f"{pad}(.split{axis} {q(items[n-1][1])}\n{left}\n{right})"

    def band(pair, depth):
        lo, hi = pair
        spans = sorted((s.lo, s.hi, i) for i, (z, s, _, _) in enumerate(rows)
                       if z.lo <= lo and hi <= z.hi)
        edge = Q(0)
        for a, b, _ in spans:
            assert edge == a < b
            edge = b
        assert edge == Q(513, 1000)
        return branch(spans, "S", lambda v, d: "  " * d + f"(.leaf {v[2]})", depth)

    tree = branch(list(zip(cuts, cuts[1:])), "Z", band, 1)
    footer = """

theorem partition_ok : partition90.check (21/100) (237/1000) 0 (513/1000) = true := by
  decide +kernel

theorem cover {z σ : ℝ} (za : 21/100 ≤ z) (zb : z ≤ 237/1000)
    (sa : 0 ≤ σ) (sb : σ ≤ 513/1000) :
    ∃ i : Fin 90, (rows i).Z.Contains z ∧ (rows i).S.Contains σ := by
  exact partition90.sound partition_ok (by push_cast; exact za) (by push_cast; exact zb)
    (by push_cast; exact sa) (by push_cast; exact sb)

end Bellman.RightPilot.Continue25
"""
    write("SweepPartition.lean", header + tree + footer)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    CHECK=parser.parse_args().check
    main()
    if CHECK: print("All generated sweep files match the frozen proposal")

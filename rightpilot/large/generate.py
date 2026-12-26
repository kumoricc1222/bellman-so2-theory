"""Generate Lean proofs from the frozen S26 large-angle rectangles."""
import argparse
import hashlib
import json
import math
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = ROOT / "rightpilot/gate/input.json"
DIGEST = "82f823a732f15cbb1c194f238668a66977f82a3ca7837f579cb4a3c3f9eb8cff"

def q(x):
    x = Q(x)
    return f"({x.numerator} / {x.denominator} : ℚ)"

def sqrtlo(x):
    d = 10**12
    return Q(math.isqrt((x*d*d).__floor__()), d)

def precise_sqrtlo(x):
    d = 10**24
    return Q(math.isqrt((x*d*d).__floor__()), d)

def cut(x):
    # Shared grid endpoints keep adjacent strips contiguous.
    d = 10**14
    return Q((Q(x)*d).__floor__(), d)

def sigma_range(stripe):
    return tuple(map(cut, stripe["sigma_rational"]))

def row_args(stripe, row):
    zl, zh = map(Q, row["z_rational"])
    sl, sh = sigma_range(stripe)
    al, ah = precise_sqrtlo(1-zh), sqrtlo(1-zl)+Q(1,10**12)
    bl, bh = sqrtlo(zl), sqrtlo(zh)+Q(1,10**12)
    return zl, zh, al, ah, bl, bh, sl, sh

def make_data(data, start, count):
    lines = ["import Bellman.RightPilot.LargeValid",
             "open Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot",
             "namespace Bellman.RightPilot.Large.Data",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 10000"]
    masks = data["order_coverage"]["masks"]
    for i in range(start, min(start+count, len(data["large_strips"]))):
        stripe = data["large_strips"][i]
        for j, row in enumerate(stripe["rectangles"]):
            tag = f"r{i}_{j}"
            zl, zh, al, ah, bl, bh, sl, sh = row_args(stripe, row)
            weights = list(map(Q, row["weights_rational"]))
            lines += [
                f"def box_{tag} : Fin 5 → RationalInterval := make {' '.join(map(q, (zl,zh,al,ah,bl,bh,sl,sh)))}",
                f"def w_{tag} : Fin 5 → ℚ := ![{', '.join(map(q, weights))}]",
                f"theorem bounds_{tag} : ∀ m ∈ ({masks} : List ℕ), squareBound box_{tag} w_{tag} m ≤ 1 := by",
                "  decide +kernel",
                f"theorem weights_{tag} : (∀ i, 0 ≤ w_{tag} i) ∧",
                f"    (419 / 200 : ℚ) ≤ w_{tag} 0 + w_{tag} 1 + w_{tag} 2 ∧",
                f"    w_{tag} 3 ≤ w_{tag} 0 + {q(al)} * w_{tag} 2 ∧",
                f"    w_{tag} 4 ≤ {q(al)} * w_{tag} 1 := by",
                f"  constructor",
                f"  · intro i; fin_cases i <;> decide +kernel",
                f"  · change (419/200 : ℚ) ≤ {q(weights[0])} + {q(weights[1])} + {q(weights[2])} ∧",
                f"      {q(weights[3])} ≤ {q(weights[0])} + {q(al)} * {q(weights[2])} ∧",
                f"      {q(weights[4])} ≤ {q(al)} * {q(weights[1])}",
                f"    norm_num",
                f"theorem sound_{tag} {{z σ : ℝ}}",
                f"    (hz : (⟨{q(zl)}, {q(zh)}⟩ : RationalInterval).Contains z)",
                f"    (hs : ({q(sl)} : ℝ) ≤ σ ∧ σ ≤ ({q(sh)} : ℝ))",
                f"    (za : 6/25 ≤ z) (zb : z ≤ zEvent) : ValidWeights z σ (fun k => (w_{tag} k : ℝ)) := by",
                f"  have hb := make_sound (al := {q(al)}) (ah := {q(ah)})",
                f"    (bl := {q(bl)}) (bh := {q(bh)}) hz hs",
                "    (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
                f"  apply valid_of_bounds za zb w_{tag} {q(al)} (hb 1).1",
                f"  · exact (weights_{tag}).1",
                f"  · exact (weights_{tag}).2.1",
                f"  · exact (weights_{tag}).2.2.1",
                f"  · exact (weights_{tag}).2.2.2",
                f"  · intro m hm; exact norm_bound z σ _ hb _ m 1 (bounds_{tag} m hm) le_rfl",
            ]
    stripes = data["large_strips"]
    for stripe in stripes:
        if len(stripe["rectangles"]) != 1:
            raise ValueError("expected one rectangle per strip")
        if stripe["rectangles"][0]["z_rational"] != stripes[0]["rectangles"][0]["z_rational"]:
            raise ValueError("strips must share the z interval")
    zl, zh = map(Q, stripes[0]["rectangles"][0]["z_rational"])
    def cover(lo, hi):
        if hi-lo == 1:
            sl, sh = sigma_range(stripes[lo])
            lines.extend([
              f"theorem row_{lo} {{z σ : ℝ}} (za : 6/25 ≤ z) (zb : z ≤ zEvent)",
              f"    (sl : ({q(sl)} : ℝ) ≤ σ) (sh : σ ≤ ({q(sh)} : ℝ)) :",
              "    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by",
              f"  have hz : (⟨{q(zl)}, {q(zh)}⟩ : RationalInterval).Contains z := ⟨by",
              "    norm_num; linarith only [za], by",
              "    have hh := zEvent_spec.1.2",
              "    norm_num [zEventHi] at hh ⊢",
              "    linarith only [zb, hh]⟩",
              f"  exact ⟨_, sound_r{lo}_0 hz ⟨sl, sh⟩ za zb⟩",
            ])
            return f"row_{lo}"
        mid = (lo+hi)//2
        left, right = cover(lo, mid), cover(mid, hi)
        sl = sigma_range(stripes[lo])[0]
        boundary = sigma_range(stripes[mid])[0]
        sh = sigma_range(stripes[hi-1])[1]
        if sigma_range(stripes[mid-1])[1] != boundary:
            raise ValueError("adjacent strips do not meet")
        name = f"cover_{lo}_{hi}"
        lines.extend([
          f"theorem {name} {{z σ : ℝ}} (za : 6/25 ≤ z) (zb : z ≤ zEvent)",
          f"    (sl : ({q(sl)} : ℝ) ≤ σ) (sh : σ ≤ ({q(sh)} : ℝ)) :",
          "    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by",
          f"  by_cases h : σ ≤ ({q(boundary)} : ℝ)",
          f"  · exact {left} za zb sl h",
          f"  · exact {right} za zb (le_of_lt (lt_of_not_ge h)) sh",
        ])
        return name
    cover(start, min(start+count, len(stripes)))
    return "\n".join(lines + ["end Bellman.RightPilot.Large.Data", ""])

def make_cover(data):
    stripes = data["large_strips"]
    n = len(stripes)
    starts = list(range(0, n, 10))
    lines = [f"import Bellman.RightPilot.LargeData{i}" for i in starts]
    lines += ["open Bellman.SO2.S26 Bellman.RightPilot",
              "namespace Bellman.RightPilot.Large",
              "set_option maxRecDepth 10000"]
    def cover(lo, hi):
        if hi-lo <= 10:
            return f"Data.cover_{lo}_{hi}"
        mid = lo + (((hi-lo+9)//10)//2)*10
        left, right = cover(lo, mid), cover(mid, hi)
        sl = sigma_range(stripes[lo])[0]
        boundary = sigma_range(stripes[mid])[0]
        sh = sigma_range(stripes[hi-1])[1]
        name = "large_exists" if lo == 0 and hi == n else f"merge_{lo}_{hi}"
        if name == "large_exists":
            if sl != Q(1,100) or sh != Q(513,1000):
                raise ValueError("incorrect outer sigma endpoints")
        lines.extend([
            f"theorem {name} {{z σ : ℝ}} (za : 6/25 ≤ z) (zb : z ≤ zEvent)",
            f"    (sl : ({q(sl)} : ℝ) ≤ σ) (sh : σ ≤ ({q(sh)} : ℝ)) :",
            "    ∃ w : Fin 5 → ℝ, ValidWeights z σ w := by",
            f"  by_cases h : σ ≤ ({q(boundary)} : ℝ)",
            f"  · exact {left} za zb sl h",
            f"  · exact {right} za zb (le_of_lt (lt_of_not_ge h)) sh",
        ])
        return name
    cover(0, n)
    return "\n".join(lines + ["end Bellman.RightPilot.Large", ""])

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--count", type=int, default=1)
    p.add_argument("--check", action="store_true")
    p.add_argument("--all", action="store_true")
    args = p.parse_args()
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("source SHA-256 mismatch")
    data = json.loads(raw)
    starts = range(0, len(data["large_strips"]), 10) if args.all else [args.start]
    for start in starts:
        count = min(10 if args.all else args.count, len(data["large_strips"])-start)
        content = make_data(data, start, count)
        dest = ROOT / f"Bellman/RightPilot/LargeData{start}.lean"
        if args.check:
            if dest.read_text(encoding="utf-8-sig") != content:
                raise ValueError(f"generated file differs: {dest}")
        else:
            dest.write_text(content, encoding="utf8")
    if args.all:
        dest = ROOT / "Bellman/RightPilot/LargeCoverage.lean"
        content = make_cover(data)
        if args.check:
            if dest.read_text(encoding="utf-8-sig") != content:
                raise ValueError(f"generated file differs: {dest}")
        else:
            dest.write_text(content, encoding="utf8")
    print("PASS", len(starts), "modules,", sum(
        min(10 if args.all else args.count, len(data["large_strips"])-start)
        for start in starts), "strips")

if __name__ == "__main__":
    main()

"""Export the five historical edge-cover rectangles as Lean Rect data.

The historical input is read only. Lean rechecks every box and weight.
Run from any directory with Python 3. No numerical solver is used.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import argparse
import json

DEFAULT = Path(__file__).resolve().with_name("input.json")
OUT = Path(__file__).resolve().parents[2] / "Bellman/RightPilot/Arc24/LowSweep"
TARGET = F(2126747, 1000000)


def sqrt_bounds(x):
    scale = 10**12
    n = isqrt(x.numerator * scale**2 // x.denominator)
    return F(n, scale), F(n + 1, scale)


def q(x):
    x = F(x)
    return f"({x.numerator} / {x.denominator} : ℚ)"


def render(source):
    data = json.loads(source.read_text(encoding="utf-8"))
    rows = data["rectangles"]
    assert len(rows) == 5
    lines = ["import Bellman.RightPilot.Continue25.SweepRect", "",
             "open Bellman.SO2 Bellman.RightPilot.Continue25",
             "namespace Bellman.RightPilot.Arc24.LowSweep", "",
             f"-- Historical JSON SHA-256 {data['source_sha256']}"]
    for i, row in enumerate(rows):
        zl, zh = map(F, row["z"])
        zl = F(207269, 1000000)
        sl, sh = map(F, row["sigma"])
        al = sqrt_bounds(1-zh)[0]
        ah = sqrt_bounds(1-zl)[1]
        bl = sqrt_bounds(zl)[0]
        bh = sqrt_bounds(zh)[1]
        w = [v * F(9998, 10000) for v in map(F, row["weights_rational"])]
        w[3] = min(w[3], w[0] + al * w[2])
        w[4] = min(w[4], al * w[1])
        assert sum(w[:3]) >= TARGET
        lines += [f"def row{i} : Rect :=",
                  f"  ⟨⟨{q(zl)}, {q(zh)}⟩, ⟨{q(sl)}, {q(sh)}⟩,",
                  f"   {q(al)}, {q(ah)}, {q(bl)}, {q(bh)},",
                  "   ![" + ", ".join(map(q, w)) + f"], {q(TARGET)}⟩", ""]
    lines += ["end Bellman.RightPilot.Arc24.LowSweep", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, default=DEFAULT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = render(args.source)
    dest = OUT / "Rows.lean"
    if args.check:
        assert dest.read_text(encoding="utf-8") == result
    else:
        OUT.mkdir(parents=True, exist_ok=True)
        dest.write_text(result, encoding="utf-8")
    print(f"PASS {dest}")


if __name__ == "__main__":
    main()




"""Propose root boxes for the shared small-angle interval.

The generated Lean checks certify the proposed endpoints. Run with
py -3 rightpilot/arc25_small_coefficients.py to regenerate the data file.
"""
from pathlib import Path
import argparse
import math
from arc25_small_diagnostic import coefficients


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    boxes = []
    for j in range(40):
        zlo, zhi = (9480+j)/40000, (9481+j)/40000
        y1, y2 = coefficients(zlo)[2], coefficients(zhi)[2]
        boxes.append((math.floor(min(y1, y2)*10**8)-200,
                      math.ceil(max(y1, y2)*10**8)+200))
    rows = ",\n  ".join(f"⟨{lo}/100000000, {hi}/100000000⟩" for lo, hi in boxes)
    out = """import Bellman.RightPilot.Coarse

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25.SmallCoefficients

def Z (j : Fin 40) : RationalInterval :=
  ⟨(9480+j.val)/40000, (9481+j.val)/40000⟩

def Y : Fin 40 → RationalInterval :=
  ![""" + rows + """]

end Bellman.RightPilot.Arc25.SmallCoefficients
"""
    path = (Path(__file__).resolve().parents[1] /
            "Bellman/RightPilot/Arc25/SmallCoefficientData.lean")
    if args.check:
        if out != path.read_text(encoding="utf-8"):
            raise SystemExit("small-angle root box mismatch")
        print("PASS 40 small-angle root proposals")
    else:
        path.write_text(out, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()

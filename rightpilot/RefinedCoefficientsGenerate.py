"""Reproduce the proposed rational root boxes in RefinedCoefficientsData.lean.

The decimal calculation proposes endpoints only. Lean's yRootBoxCheck
certifies both endpoints and the proved monotonicity covers each cell.
Run with --check to compare the committed proposal without writing files.
"""
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from pathlib import Path
import argparse
import re


def root(z: Decimal) -> Decimal:
    a = (1 - z).sqrt()
    d, k = 1 - a, 2 * a - 1

    def f(y: Decimal) -> Decimal:
        return (2 * z * y / (z * y * y + d * d).sqrt()
                + (y - a * k) / ((y - a * k) ** 2 + z * k * k).sqrt())

    lo, hi = Decimal(0), a * k
    for _ in range(180):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def boxes() -> list[tuple[int, int]]:
    with localcontext() as ctx:
        ctx.prec = 60
        result = []
        for j in range(40):
            lo = root(Decimal(4760 + j) / 20000)
            hi = root(Decimal(4761 + j) / 20000)
            lower = int((min(lo, hi) * 10**8).to_integral_value(rounding=ROUND_FLOOR)) - 2
            upper = int((max(lo, hi) * 10**8).to_integral_value(rounding=ROUND_CEILING)) + 2
            result.append((lower, upper))
        return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    proposal = boxes()
    if args.check:
        path = (Path(__file__).resolve().parents[1]
                / "Bellman/RightPilot/RefinedCoefficientsData.lean")
        actual = [(int(a), int(b)) for a, b in re.findall(
            r"⟨(\d+)/100000000,\s*(\d+)/100000000⟩", path.read_text(encoding="utf8"))]
        if actual != proposal:
            raise SystemExit("Root box proposals differ")
        print(f"PASS {len(proposal)} root boxes")
    else:
        print(",\n    ".join(f"⟨{a}/100000000, {b}/100000000⟩" for a, b in proposal))


if __name__ == "__main__":
    main()

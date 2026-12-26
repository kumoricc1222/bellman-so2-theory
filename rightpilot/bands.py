"""Recreate the 15 S26 non-template bands from the historical rational proposals.

Usage: python rightpilot/bands.py path/to/below_event_three_forest_bounds.json
This is an optional provenance check. The Lean kernel checks the embedded data independently.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

DIGEST = '1ab2b2d724832eaf1d57abf74000ac2784634fb5fff761e19334f4a767124fc9'
ROOT = Path(__file__).resolve().parents[1] / 'Bellman/RightPilot'
HEADER = """import Bellman.RightPilot.BandReplay

open Bellman.SO2
namespace Bellman.RightPilot

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

"""


def merge(cells):
    for i in range(0, len(cells), 4):
        group = cells[i:i+4]
        left, right = group[0], group[-1]
        mid = group[(len(group)-1)//2]
        lo = Q(left['z_rational'][0])
        hi = Q(right['z_rational'][1])
        # The root decreases. Widen both bounds before the Lean endpoint tests.
        y0 = Q(right['old_endpoint_y_brackets_rational'][1][0])
        y1 = Q(left['old_endpoint_y_brackets_rational'][0][1])
        yl = Q(int(y0 * 10**7) - 10, 10**7)
        yu = Q(int(y1 * 10**7) + 11, 10**7)
        yield (lo, hi, yl, yu, mid['groups'])


def emit(i, row):
    lo, hi, yl, yu, groups = row
    text = f'def row{i} : Band := ⟨⟨{lo}, {hi}⟩, ⟨{yl}, {yu}⟩⟩\n'
    text += f'def gates{i} : List S27.Gate := [\n'
    for g in groups:
        w = [Q(int(Q(x) * Q(9999, 10000) * 10**8), 10**8) for x in g['weights_rational']]
        split = w.pop(2)
        if len(w) == 8:
            w[6:6] = [0, 0]
        w.extend([0] * (10 - len(w)))
        text += f"  ⟨#[{', '.join(map(str, w))}], {split}, S27.LowOrderCover.groupMasks {g['group_index']}⟩,\n"
    return text + f']\ntheorem checked{i} : row{i}.check gates{i} = true := by verify_band\n\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--output', type=Path, help='Write to a separate directory instead of comparing')
    args = parser.parse_args()
    raw = args.input.read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise SystemExit('wrong historical input')
    rows = list(merge(json.loads(raw)['cells']))
    if len(rows) != 15:
        raise SystemExit('wrong row count')
    for j in range(3):
        name = f'Bands{j}.lean'
        text = HEADER + ''.join(emit(i, row) for i, row in enumerate(rows) if i//5 == j)
        text += 'end Bellman.RightPilot\n'
        if args.output:
            args.output.mkdir(parents=True, exist_ok=True)
            with (args.output / name).open('x', encoding='utf8', newline='\n') as f:
                f.write(text)
        elif (ROOT / name).read_text(encoding='utf8') != text:
            raise SystemExit('band mismatch in ' + name)
    print('PASS 15 bands, 150 gate proposals')


if __name__ == '__main__':
    main()

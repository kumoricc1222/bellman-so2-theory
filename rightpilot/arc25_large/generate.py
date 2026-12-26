"""Rebuild the shared-interval moving-forest rectangles and Lean modules.

Without --history this uses only the frozen rational witness in this repository.
The historical file is optional. Acceptance uses Lean's own interval checks.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DST = ROOT / 'Bellman/RightPilot/Arc25'
SOURCE = HERE / 'weights.json'
HISTORICAL = 'b8c320d83809708deacc35d6c7c6fa19fb644506ca4b1e73c2480e7560026120'
spec = importlib.util.spec_from_file_location('strips', ROOT/'rightpilot/refined_large/generate.py')
strips = importlib.util.module_from_spec(spec)
spec.loader.exec_module(strips)
FLOOR = 10**12


def lower(x):
    return Q(int(x * FLOOR), FLOOR)


def from_history(filename):
    raw = filename.read_bytes()
    if sha256(raw).hexdigest() != HISTORICAL:
        raise ValueError('historical source digest')
    source = json.loads(raw)
    rows = []
    for stripe in source['large_edge_stripes']:
        rect, = stripe['rectangles']
        if rect['z_rational'] != ['237/1000', '119/500']:
            raise ValueError('unexpected parameter cut')
        w = list(map(Q, rect['weights_rational']))
        if len(w) != 5 or min(w) < 0:
            raise ValueError('invalid source weight')
        ratio = Q(21001, 10000) / sum(w[:3])
        w = [lower(x * ratio) for x in w]
        al = strips.g.precise_sqrtlo(1-Q(119, 500))
        w[3] = min(w[3], lower(w[0]+al*w[2]))
        w[4] = min(w[4], lower(al*w[1]))
        rows.append([*map(str, map(strips.g.cut, stripe['sigma'])), *map(str, w)])
    return dict(history_sha256=HISTORICAL, masks=source['adaptive_order_data']['masks'], rows=rows)


def expand(d):
    rows = d['rows']
    if d['history_sha256'] != HISTORICAL or len(d['masks']) != 39 or len(rows) != 199:
        raise ValueError('unexpected dimensions or provenance')
    prev = Q(1, 100)
    entries = []
    for sl, sh, *w in rows:
        if Q(sl) != prev or not Q(sl) < Q(sh) or len(w) != 5:
            raise ValueError('incomplete stripe coverage')
        prev = Q(sh)
        if min(map(Q, w)) < 0 or sum(map(Q, w[:3])) < Q(21, 10):
            raise ValueError('mass or sign')
        entries.append(dict(sigma_rational=[sl, sh], rectangles=[dict(
            z_rational=['237/1000', '119/500'], weights_rational=w)]))
    if prev != Q(513, 1000):
        raise ValueError('last angle')
    return dict(large_strips=entries, adaptive_order_coverage=dict(masks=d['masks']))


def adapt(s):
    return (s.replace('Bellman.RightPilot.RefinedLarge', 'Bellman.RightPilot.Arc25.Sweep')
            .replace('refined_large_exists', 'sweep_exists')
            .replace('119/500 ≤ z', '237/1000 ≤ z').replace('z ≤ 6/25', 'z ≤ 119/500')
            .replace('20966 / 10000', '21 / 10').replace('20966/10000', '21/10'))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--history', type=Path)
    args = parser.parse_args()

    def write(path, text):
        if args.check:
            if path.read_text('utf8') != text:
                raise ValueError(str(path))
        else:
            path.write_text(text, encoding='utf8', newline='\n')

    if args.history:
        witness = from_history(args.history)
        write(SOURCE, json.dumps(witness, separators=(',', ':'))+'\n')
    data = expand(json.loads(SOURCE.read_text('utf8')))
    for start in range(0, 199, 10):
        src = strips.module(data, start, min(199, start+10))
        write(DST/f'SweepData{start}.lean', adapt(src))
    write(DST/'SweepCoverage.lean', adapt(strips.aggregate(data)))
    print('PASS 199 shared rectangles, 39 masks each')


if __name__ == '__main__':
    main()

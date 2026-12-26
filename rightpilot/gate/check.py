"""Check the archive's exact rational data independently of Lean code generation."""
import copy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[1] / 'Bellman'
DIGEST = '82f823a732f15cbb1c194f238668a66977f82a3ca7837f579cb4a3c3f9eb8cff'
Z_END = Q(12027646212601, 50000000000000)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cover(pairs, lo, hi):
    last = lo
    for pair in pairs:
        a, b = map(Q, pair)
        require(a == last and a < b, 'gap or reversed interval')
        last = b
    require(last == hi, 'missing endpoint')


def check_orders(archive):
    cycle = 'TpWvqJMCSrUsHhF'
    orders = archive['orders']
    require(archive['cyclic'] == cycle and len(set(orders)) == len(orders) == 512,
            'order count or label mismatch')
    masks = set()
    for order in orders:
        require(sorted(order) == sorted(cycle), 'bad permutation')
        require(order.index('S') < order.index('F') < order.index('C'), 'bad contact order')
        mask = 0
        for label in order[:-1]:
            mask |= 1 << cycle.index(label)
            masks.add(min(mask, 32767 ^ mask))
    require(len(masks) == 39 and sorted(masks) == archive['masks'], 'prefix masks disagree')
    source = SRC / 'SO2/S26/AdaptiveEdge.lean'
    if source.is_file():
        lean = source.read_text(encoding='utf8')
        actual = json.loads(re.search(r'def canonical39Masks .*?:= (\[.*\])', lean)[1])
        require(sorted(masks) == actual, 'Lean masks disagree')


def check(d):
    require(d['schema_version'] == 1, 'schema')
    require(list(map(Q, d['event_z_enclosure_rational'])) ==
            [Q(24055292425199, 10**14), Z_END], 'event enclosure')
    require(list(map(Q, d['linear_weight_derivatives_rational'])) ==
            [Q(11, 20), Q(29, 20), Q(-3, 2), Q(-11, 50)], 'small angle weights')
    check_orders(d['order_coverage'])
    cells, strips = d['small_cells'], d['large_strips']
    cover((c['z_rational'] for c in cells), Q(6, 25), Z_END)
    for c in cells:
        cover((x['sigma_rational'] for x in c['angle_cells']), 0, Q(1, 100))
        for x in c['angle_cells']:
            require(Q(x['positive_weight_or_split_lower_rational']) > 0 and
                    Q(x['weak_unit_core_lower_rational']) > 0, 'nonpositive small bound')
            require(Q(x['near_unit_squared_norm_sigma_derivative_upper_rational']) < 0 and
                    Q(x['other_squared_norm_upper_rational']) < 1, 'small strict bound')
    cover((s['sigma_rational'] for s in strips), Q(1, 100), Q(513, 1000))
    target = Q(d['Z_mass_upper_at_6_over_25_rational'])
    for s in strips:
        cover((b['z_rational'] for b in s['rectangles']), Q(6, 25), Z_END)
        for b in s['rectangles']:
            w = list(map(Q, b['weights_rational']))
            require(len(w) == 5 and min(w) >= 0, 'invalid weights')
            mass = Q(b['mass_rational'])
            require(sum(w[:3]) == mass, 'mass mismatch')
            require(mass - target == Q(b['mass_margin_lower_rational']) > 0, 'margin')
            require(Q(b['squared_norm_upper_rational']) < 1, 'large strict bound')
    require(len(cells) == 57 and sum(len(c['angle_cells']) for c in cells) == 570 and
            len(strips) == sum(len(s['rectangles']) for s in strips) == 199, 'counts')
    geom = (SRC / 'RightPilot/GateGeometry.lean').read_text(encoding='utf8')
    weights = re.findall(r'\((\d+) / (\d+) : ℝ\)', geom.split('firstWeights :')[1].split(']')[0])
    require([Q(int(a), int(b)) for a, b in weights] ==
            list(map(Q, strips[0]['rectangles'][0]['weights_rational'])), 'first weights')


def main():
    raw = (HERE / 'input.json').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DIGEST, 'unrecognized input')
    d = json.loads(raw)
    check(d)
    tests = [
        lambda m: m['small_cells'].pop(2),
        lambda m: m['large_strips'].pop(),
        lambda m: m['order_coverage']['masks'].pop(),
        lambda m: m['small_cells'][0]['angle_cells'][0].update(other_squared_norm_upper_rational='1'),
        lambda m: m['large_strips'][0]['rectangles'][0].update(mass_margin_lower_rational='1'),
        lambda m: m['large_strips'][0]['rectangles'][0].update(squared_norm_upper_rational='1'),
        lambda m: m.update(event_z_enclosure_rational=['0', '1']),
    ]
    for mutate in tests:
        bad = copy.deepcopy(d)
        mutate(bad)
        try:
            check(bad)
        except ValueError:
            continue
        raise ValueError('accepted corrupted data')
    print(f'PASS 570 small boxes, 199 large rectangles, 512 archived orders, '
          f'39 masks, {len(tests)} negative controls')


if __name__ == '__main__':
    main()

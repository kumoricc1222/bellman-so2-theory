"""Generate closed arithmetic facts. With --check this never writes files."""
import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEST = HERE.parents[1] / 'Bellman/RightPilot/GateBounds.lean'
DIGEST = '82f823a732f15cbb1c194f238668a66977f82a3ca7837f579cb4a3c3f9eb8cff'


def lean(s):
    q = Fraction(s)
    return f'({q.numerator} / {q.denominator} : ℚ)'


def declarations(data):
    for i, c in enumerate(data['small_cells']):
        for j, b in enumerate(c['angle_cells']):
            name = f'small_{i}_{j}'
            yield name + '_positive', '0 < ' + lean(b['positive_weight_or_split_lower_rational'])
            yield name + '_weak', '0 < ' + lean(b['weak_unit_core_lower_rational'])
            yield name + '_derivative', lean(b['near_unit_squared_norm_sigma_derivative_upper_rational']) + ' < 0'
            yield name + '_norm', lean(b['other_squared_norm_upper_rational']) + ' < 1'
    for i, s in enumerate(data['large_strips']):
        for j, b in enumerate(s['rectangles']):
            name = f'large_{i}_{j}'
            yield name + '_norm', lean(b['squared_norm_upper_rational']) + ' < 1'
            yield name + '_margin', '0 < ' + lean(b['mass_margin_lower_rational'])
            w = [lean(v) for v in b['weights_rational']]
            yield name + '_mass', ' + '.join(w[:3]) + ' = ' + lean(b['mass_rational'])
            for k, v in enumerate(w):
                yield f'{name}_weight_{k}', '0 ≤ ' + v


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    options = parser.parse_args()
    raw = (HERE / 'input.json').read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise SystemExit('input hash mismatch')
    out = ['import Mathlib', 'namespace Bellman.RightPilot.Gate', 'set_option maxHeartbeats 0']
    out.extend(f'theorem {name} : {expr} := by norm_num' for name, expr in declarations(json.loads(raw)))
    out.append('end Bellman.RightPilot.Gate')
    content = '\n'.join(out) + '\n'
    if options.check:
        if DEST.read_text(encoding='utf8') != content:
            raise SystemExit('generated Lean file mismatch')
    else:
        DEST.write_bytes(content.encode('utf8'))
    print(f'PASS {len(out)-4} closed rational declarations')


if __name__ == '__main__':
    main()

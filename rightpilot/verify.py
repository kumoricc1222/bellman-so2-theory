"""Build the right-triangle modules and audit their transitive theorem dependencies."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / '.lake' / 'rightpilot'
ENV = dict(os.environ, LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '2'))
PILOT = ['Bellman.RightPilot.Exact', 'Bellman.RightPilot.GateBounds',
         'Bellman.RightPilot.GateGeometry']
FULL = ['Bellman.RightPilot.Upper', 'Bellman.RightPilot.Adaptive']
AUDIT = ROOT / 'rightpilot/Audit.lean'


def run(label, *cmd):
    print('+', *cmd, flush=True)
    start = time.monotonic()
    log = OUT / (label + '.log')
    with log.open('wb') as f:
        p = subprocess.run(cmd, cwd=ROOT, env=ENV, stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text(encoding='utf8', errors='replace')
    print(f'{label}: {time.monotonic()-start:.1f}s, exit {p.returncode}', flush=True)
    if p.returncode:
        print(text[-4000:])
        raise SystemExit(p.returncode)
    return text


def check_rebuild():
    record = json.loads((ROOT / 'rightpilot/rebuild.json').read_text(encoding='utf8'))
    pending = ['Bellman.SO2.MasterTheorem', 'Bellman.SO2.S26.ToEventExact',
               'Bellman.SO2.S26.AdaptiveEdgeGeometry']
    sources = {}
    while pending:
        name = pending.pop().replace('.', '/') + '.lean'
        if name in sources:
            continue
        raw = (ROOT / name).read_bytes()
        sources[name] = hashlib.sha256(raw).hexdigest()
        pending.extend(re.findall(r'^[ \t]*import[ \t]+(Bellman[\w.]*)', raw.decode('utf-8-sig'), re.M))
    if len(sources) != 649 or sources != record['source_sha256']:
        raise SystemExit('legacy import closure or digest mismatch')
    print('PASS 649 historical module paths and integrated source digests')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upper', action='store_true', help='Include S26–S28 if the upper interval extension is installed')
    parser.add_argument('--s26', action='store_true', help='Check the solution from 119/500 and the S25 root and upper bound certificates')
    args = parser.parse_args()
    args.upper |= args.s26
    OUT.mkdir(parents=True, exist_ok=True)
    run('common', sys.executable, '-X', 'utf8', 'verify_common.py', '--source-only')
    if args.upper:
        check_rebuild()
    for name, extra in [('check', []), ('generate', ['--check'])]:
        print(run(name, sys.executable, '-X', 'utf8', f'rightpilot/gate/{name}.py', *extra).strip())
    targets = PILOT + FULL if args.upper else PILOT
    source = AUDIT.with_name('AuditUpper.lean') if args.upper else AUDIT
    if args.s26:
        print(run('large-check', sys.executable, '-E', '-X', 'utf8',
                  'rightpilot/large/generate.py', '--all', '--check').strip())
        print(run('coefficient-check', sys.executable, '-E', '-X', 'utf8',
                  'rightpilot/RefinedCoefficientsGenerate.py', '--check').strip())
        targets += ['Bellman.RightPilot.RefinedFull', 'Bellman.RightPilot.Arc25.Corner',
                    'Bellman.RightPilot.Arc25.MeshLimit', 'Bellman.RightPilot.Arc25.Phase',
                    'Bellman.RightPilot.Arc25.OrderWitness', 'Bellman.RightPilot.Arc25.RankedCircle',
                    'Bellman.RightPilot.Arc25.PhysicalBlock']
        source = AUDIT.with_name('AuditS26.lean')
    src = source.read_text(encoding='utf8')
    audit = source.relative_to(ROOT)
    mode = 's26' if args.s26 else ('upper' if args.upper else 'pilot')
    run(mode + '-build', 'lake', 'build', *targets)
    text = run(mode + '-axioms', 'lake', 'env', 'lean', '-j1', str(audit))
    counts = re.findall(r'^TOTAL\|(\d+)\|(.+)$', text, re.M)
    passed = set(re.findall(r'^PASS\|[^|]+\|(.+)$', text, re.M))
    bounds = (ROOT / 'Bellman/RightPilot/GateBounds.lean').read_text(encoding='utf8')
    facts = {'Bellman.RightPilot.Gate.' + n for n in re.findall(r'^theorem (\w+)', bounds, re.M)}
    if len(facts) != 3872 or not facts <= passed or len(counts) != 1:
        raise SystemExit('incomplete Lean audit')
    if args.s26:
        large = {f'Bellman.RightPilot.Large.Data.{kind}_r{i}_0'
                 for kind in ('bounds', 'weights', 'sound') for i in range(199)}
        if not large <= passed:
            raise SystemExit('incomplete large-angle audit: ' + str(sorted(large - passed)[:3]))
        refined = set()
        for start in range(0, 199, 10):
            name = ROOT / f'Bellman/RightPilot/RefinedLargeData{start}.lean'
            refined.update(re.findall(r'^theorem sound_r(\d+)_(\d+)\b',
                                      name.read_text(encoding='utf8'), re.M))
        if len(refined) != 212 or {int(i) for i, _ in refined} != set(range(199)):
            raise SystemExit('unexpected refined rectangle count or missing strip')
        required = {f'RefinedLarge.Data.{kind}_r{i}_{j}' for i, j in refined
                    for kind in ('bounds', 'weights', 'sound')}
        required.update(f'Refined.Fixed.group{i}' for i in range(12))
        required.update(f'RefinedDerivativeData.{kind}{i}' for i in range(8)
                        for kind in ('checked', 'derivChecked'))
        required.update(f'Arc25.Atlas.verified{i}' for i in range(141))
        required.update(f'Arc25.Atlas.root{i}' for i in range(141))
        required.update(f'Arc25.Atlas.seam{i}' for i in range(140))
        required.update({'Arc25.Atlas.branch_existsUnique', 'Arc25.Atlas.selected_upper'})
        required.update({'Arc25.Atlas.unique_crossing', 'Arc25.Atlas.strict_comparison',
                         'Arc25.min_lengths_not_differentiable', 'Arc25.window_chain_lower'})
        required.update(f'Arc25.Atlas.{kind}{i}' for kind in ('rises', 'slope') for i in range(13))
        required.update({'Arc25.Atlas.unique_onset', 'Arc25.Atlas.leg3_sign',
                         'Arc25.Atlas.arc_from_onset', 'Arc25.Atlas.shared_crossing'})
        required.update({'Arc25.allowedPairs_counts', 'Arc25.Order.prefix_mask',
                         'Arc25.Order.historical_mask_witness', 'Arc25.Gap.shared_chord',
                         'Arc25.Gap.before_enclosed', 'Arc25.Gap.block_lower',
                         'Arc25.cyclic_rank_cut', 'Arc25.Gap.chronology_cut',
                         'Arc25.Gap.atomic_bounds_of_support', 'Arc25.Gap.score_of_support',
                         'Arc25.Gap.ranked_circle', 'Arc25.Gap.physical_block_lower'})
        missing = {'Bellman.RightPilot.' + n for n in required} - passed
        if missing:
            raise SystemExit('missing refined declarations: ' + str(sorted(missing)[:5]))
    for name in re.findall(r'^#print axioms (\S+)', src, re.M):
        if f"'{name}' depends on axioms:" not in text and f"'{name}' does not depend on any axioms" not in text:
            raise SystemExit('missing audit: ' + name)
    result = dict(mode=mode, targets=targets, imported_Bellman_theorems=int(counts[0][0]),
                  axioms=counts[0][1], gate_arithmetic=len(facts),
                  audit_sha256=hashlib.sha256(src.encode('utf8')).hexdigest())
    if args.s26:
        result.update(large_rectangles=len(large)//3, masks_per_rectangle=39,
                      refined_rectangles=len(refined), refined_fixed_groups=12,
                      arc25_geometry_boxes=141, arc25_root_boxes=141, arc25_seams=140,
                      arc25_initial_secant_boxes=13, arc25_order_masks=57, arc25_cut_pairs=102)
    print(json.dumps(result, indent=2))
    (OUT / (mode + '.json')).write_text(json.dumps(result, indent=2) + '\n', encoding='utf8')


if __name__ == '__main__':
    main()

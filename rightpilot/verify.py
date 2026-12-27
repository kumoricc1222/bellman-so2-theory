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
    parser.add_argument('--s26', action='store_true', help='Check the SO(2) solution from the S24 prefix event through 1/2')
    parser.add_argument('--detail', action='store_true',
                        help='Also run #print axioms for each named S25/S26 audit entry')
    args = parser.parse_args()
    if args.detail and not args.s26:
        parser.error('--detail requires --s26')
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
        for label, script in [('fixed', 'arc25_fixed.py'), ('tight', 'arc25_tight_fixed.py'),
                              ('sweep', 'arc25_large/generate.py'),
                              ('continuation-fixed', 'continue25_fixed.py'),
                              ('continuation-price', 'continue25_price.py'),
                              ('continuation-mass', 'continue25_mass.py'),
                              ('continuation-sweep', 'continue25_large/generate.py'),
                              ('low-fixed', 'arc24_low_fixed/generate.py'),
                              ('low-sweep', 'arc24_low_sweep/generate.py')]:
            print(run('arc25-' + label, sys.executable, '-B', '-E', '-X', 'utf8',
                      'rightpilot/' + script, '--check').strip())
        targets += ['Bellman.RightPilot.Arc23.Angles', 'Bellman.RightPilot.Arc23.Sector',
                    'Bellman.RightPilot.Arc23.Determinant', 'Bellman.RightPilot.Arc24.ExactLow',
                    'Bellman.RightPilot.Arc24.PrefixEvent',
                    'Bellman.RightPilot.Arc24.NormalDisk',
                    'Bellman.RightPilot.Arc24.OtherDisk',
                    'Bellman.RightPilot.Arc24.SplitPairing',
                    'Bellman.RightPilot.Arc24.Bracket', 'Bellman.RightPilot.Arc24.Controls',
                    'Bellman.RightPilot.Continue25.ExactContact',
                    'Bellman.RightPilot.Arc25.ExactShared', 'Bellman.RightPilot.Arc25.WideProjection',
                    'Bellman.RightPilot.RefinedFull', 'Bellman.RightPilot.Arc25.Corner',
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
        required.update(f'Arc25.Sweep.Data.{kind}_r{i}_0' for i in range(199)
                        for kind in ('bounds', 'weights', 'sound'))
        required.update(f'Arc25.Fixed.group{i}' for i in (0,1,2,3,4,5,7,8,9))
        required.add('Arc25.Fixed.tight_group6')
        required.update(f'Arc25.Fixed.tight_group10_{i}' for i in range(4))
        tight = json.loads((ROOT / 'rightpilot/arc25_tight_weights.json').read_text('utf8'))
        rows = {f"Arc25.Fixed.row{r['group']}_{r['start']}" for r in tight}
        if len(rows) != 23:
            raise SystemExit('unexpected tight gate count')
        required.update(rows)
        required.update(f'Arc25.Atlas.priceCap{i}' for i in (0,32,65,99))
        required.update(f'Arc25.SmallCoefficients.checked{i}' for i in range(8))
        required.update(f'Arc25.SmallCritical.{kind}Checked{i}' for i in range(4)
                        for kind in ('coeff','deriv'))
        required.update({'Refined.lower_of_groups', 'Arc25.Gap.regroup_data',
                         'Arc25.Gap.geometric_visits', 'Arc25.Gap.refined_arc_lower',
                         'Arc25.Atlas.mass_strictAntiOn', 'Arc25.group_eleven',
                         'Arc25.all_fixed', 'Arc25.shared_of_angles',
                         'Arc25.SmallCritical.critical_bounds', 'Arc25.small_valid',
                         'Arc25.Sweep.sweep_exists', 'Arc25.exact_shared',
                         'Arc25.exact_arc', 'Arc25.exact_zigzag', 'Arc25.both_at_crossing',
                         'Arc25.value_not_differentiable', 'solution_from_237_1000',
                         'Arc25.Gap.compact_counts', 'Arc25.Gap.wide_of_refined',
                         'Arc25.Gap.first_to_post', 'Arc25.Gap.wide_chord'})
        required.update({'physical_bound_for', 'Refined.lower_of_groups_at',
                         'Arc25.Gap.window21', 'Arc25.Gap.physical_of_cuts',
                         'solution_from_221_1000'})
        required.update('Continue25.' + n for n in (
            'Fixed.fixed_all', 'profiles221', 'direct', 'lower', 'solves', 'arc_of_gates',
            'mass_strictAntiOn', 'Partition.sound', 'partition_ok', 'cover',
            'all_good', 'sweep_valid_sum', 'samples_ok',
            'fixed_covered', 'sweep_covered', 'price_bounds', 'finite_gates', 'exact_arc'))
        required.update({'solution_from_contact', 'solution_from_1707_8000'})
        required.update((
            'solution_from_21_100', 'Arc24.Joined.optimal', 'Arc24.MassCap.left_price_of_bound',
            'Arc24.MassCap.left_price', 'Arc24.Tail.signs', 'Arc24.Tail.bounds',
            'Arc24.Tail.Bounds.unit', 'Arc24.Tail.Bounds.diameter', 'Arc24.Tail.first_to_post',
            'Arc24.Tail.wide_chord', 'Arc24.Tail.chord', 'Arc24.Tail.radius21',
            'Arc24.Tail.window', 'Arc24.Tail.split_weight', 'Arc24.Tail.atoms_balance',
            'Arc24.Tail.atoms_work', 'Arc24.Tail.trace_atoms', 'Arc24.Tail.chain_of_cuts',
            'Arc24.Tail.sum_before', 'Arc24.Tail.before_enclosed', 'Arc24.Tail.cut_of_rank',
            'Arc24.Tail.physical_of_cuts', 'Arc24.Tail.supportsVisits_of_marked_max', 'Arc24.Tail.movingAngle_between',
            'Arc24.Tail.phase_between', 'Arc24.Tail.movingAngle_phase_sorted', 'Arc24.Tail.angleAt_mono',
            'Arc24.Tail.geometric_visits', 'Arc24.Tail.direct',
        ))
        required.update((
            'solution_from_prefix', 'Arc24.Joined.optimal_from_event', 'Arc24.Joined.optimal_low_of_certificates',
            'Arc24.Joined.flat_low', 'Arc24.Tail.direct_from_event', 'Arc25.Gap.refined_mark_support_of_mem',
            'Arc24.LowFixed.fixed_all', 'Arc24.LowSweep.sweep_valid',
        ))
        required.update(f'Arc24.LowFixed.group{i}' for i in range(8))
        required.update(f'Arc24.LowSweep.good{i}' for i in range(5))
        required.update(('Arc23.start_at_event', 'Arc23.finish_at_event',
                         'Arc23.expression_eq', 'Arc23.solves_at_event'))
        required.update(('Arc23.mass_at_event', 'Arc23.Events.Frame.determinant',
                         'Arc23.Events.Frame.nonsingular'))
        required.update('Arc23.' + n for n in (
            'Reflection.refl_adjoint', 'Reflection.refl_twice', 'Reflection.norm_refl',
            'Reflection.reflection_identity', 'Reflection.ur_quadrant', 'Reflection.force_jumps',
            'Reflection.force_units', 'Reflection.n0_factor', 'Reflection.lambda_balance',
            'Reflection.n0_eq', 'Reflection.d_lam', 'Reflection.d_nu',
            'Reflection.d_dot_w_nt', 'Reflection.reverse', 'Events.lower_decreases',
            'Events.upper_decreases', 'Events.left_spec', 'Events.right_spec',
            'Events.left_lt_right', 'Events.active_iff', 'Events.bounds',
            'Events.upper_gap', 'Events.lower_gap', 'Events.radicand_pos',
            'Events.signal_upper', 'Events.signal_lower', 'Events.disk_iff',
            'Events.Frame.d_eta', 'Events.Frame.d_cs', 'Events.Frame.d_ss',
            'Events.Frame.mu_scaled', 'Events.Frame.dn_scaled', 'Events.Frame.mu_sign',
            'Events.Frame.dn_sign', 'Events.Frame.root_of_angle', 'Events.Frame.mu_zero',
            'Events.Frame.dn_zero', 'Events.Frame.signs', 'Events.Frame.factor',
            'Events.Frame.disk', 'Events.Frame.unit_iff', 'Events.Frame.exterior',
            'Events.Frame.quadrant', 'Events.Frame.nu_pos', 'Events.Frame.lambda_pos',
            'Events.Frame.vertical', 'Events.Frame.kappa_pos', 'Events.Frame.entry',
            'EndGeometry.contact', 'EndGeometry.cy', 'EndGeometry.cx',
            'EndGeometry.tangent_eq', 'EndGeometry.tail_length', 'EndGeometry.unique_position',
            'Contacts.contact_iff', 'Contacts.contactSolution_spec', 'Contacts.contactSolution_unique',
            'Contacts.existsUnique_contact', 'Contacts.start_tangent_unit', 'Contacts.start_segment',
            'Contacts.start_length', 'PrefixAngle.cos_eq', 'PrefixAngle.sin_eq',
            'identified', 'event_eq', 'prefix_bracket',
            'mu_vanishes', 'active_range',
        ))
        required.update('Arc24.' + n for n in (
            'MassCap.term_eval', 'MassCap.term_upper', 'MassCap.left_checked',
            'MassCap.right_checked', 'MassCap.joint_check', 'MassCap.joint_bound',
            'MassCap.price', 'Joined.prices', 'Joined.moving',
            'Joined.solves_of_direct',
            'Left.checked', 'Left.unique', 'Left.at_junction',
            'Left.length_pos', 'Left.original_unique', 'Left.cover',
            'Left.other_positive', 'Joined.continuous', 'Joined.forces',
            'Joined.original_unique', 'Joined.original_sign', 'Joined.arc_order',
            'Frame.jumps', 'Band.front_positive', 'Segments.cover',
            'Segments.tail_positive', 'actual_tangents', 'Joined.other_positive',
            'Joined.straight_lengths', 'path_length', 'path_variation',
            'pairing', 'signed_sum', 'Joined.lengths_spec',
            'Joined.normalized_length', 'Joined.candidate_length', 'Joined.candidate_real_length',
            'Joined.candidate_rectifiable', 'Joined.at_threshold_points', 'Joined.length_at_threshold',
            'contacts24_of_contacts', 'escapes_of_cover', 'all_angles',
            'escapes', 'Joined.contacts_geometry', 'Joined.escape_of_margins',
            'Coordinates.values', 'Score.term_eval', 'Centered.bound_sound',
            'Angular.cover', 'Angular.good_sound', 'Angular.sound',
            'Angular.checked', 'Angular.margins', 'Joined.candidate_escapes',
            'Joined.upper', 'Joined.solves_at_threshold', 'NormalDisk.joined_bound',
            'OtherDisk.joined_x', 'OtherDisk.unit_u', 'Prefix.term_eval',
            'Prefix.gap_le_iff', 'Prefix.force_eq', 'Prefix.strict_decrease',
            'PrefixPoints.left_sign', 'PrefixPoints.right_sign', 'Prefix.G_continuous',
            'Prefix.event_exists', 'Prefix.event_spec', 'Prefix.event_lt_contact',
            'Prefix.disk_iff', 'Prefix.unit_iff', 'SplitPairing.pairing',
            'SplitPairing.length_difference', 'SplitPairing.equal_length_of_zero', 'SplitPairing.equal_length_of_unit',
            'Band.localized', 'Band.left_sign', 'Band.right_sign', 'Band.threshold_bounds',
            'Band.unit_directions', 'contacts_iff', 'Band.original_unique', 'Band.original_sign',
            'Equations.system_zero_iff', 'Equations.residual_eval', 'Box.unique',
            'Box.continuous_branch', 'Band.checked', 'Band.reject_singular',
            'Band.reject_missing_axis', 'Band.reject_reversed', 'Band.unique',
            'Band.pair_iff', 'Band.continuous', 'contact_root',
            'selected_contact_bounds', 'Band.at_threshold', 'Band.decreasing_sound',
            'Band.num_decreases', 'Band.den_pos', 'Band.det_pos',
            'Linear.length_equation', 'Linear.existsUnique_solves', 'Frame.atomic_iff',
            'Frame.center_eq', 'Frame.num_eq', 'Frame.den_eq',
            'collapsed_configuration', 'Band.unique_lengths', 'Band.length_of_fits',
            'Band.length_zero', 'Band.length_sign', 'Band.unique_event',
        ))
        required.update('Continue25.' + n for n in (
            'terminal_disk', 'terminal_sound', 'checked_terminal', 'sign_profiles',
            'edge91', 'profiles_edge', 'arc_to_crossing', 'contact_mem', 'contact_price'))
        required.update('Continue25.Contact.' + n for n in (
            'balance_decreases', 'continuous_balance', 'positive_left', 'negative_right',
            'norm_balance', 'disk_iff', 'force_at_threshold',
            'unique_contact', 'threshold_spec', 'sign_iff', 'first_gates', 'endpoint',
            'realizes', 'optimal_arc'))
        required.update(f'Continue25.Price.price{i}' for i in range(40))
        required.update(f'Continue25.massBand{i}' for i in range(84, 139))
        required.update(f'Continue25.good{i}' for i in range(90))
        required.update(f'Continue25.checked{i}' for i in range(9))
        fixed_counts = (2, 2, 2, 3, 1, 1, 12, 2)
        required.update(f'Continue25.Fixed.row{g}_{i}' for g, n in enumerate(fixed_counts)
                        for i in range(n))
        missing = {'Bellman.RightPilot.' + n for n in required} - passed
        if missing:
            raise SystemExit('missing refined declarations: ' + str(sorted(missing)[:5]))
    if args.s26:
        named = re.findall(r'^    ``(Bellman[.\w]+),?$', src, re.M)
        seen = re.findall(r'^NAMED\|(.+)$', text, re.M)
        if len(named) < 461 or len(set(named)) != len(named) or sorted(named) != sorted(seen):
            raise SystemExit('incomplete named dependency audit')
        if args.detail:
            detail = OUT / 'AuditDetail.lean'
            imports = [line for line in src.splitlines() if line.startswith('import ')]
            detail.write_text('\n'.join(imports + ['#print axioms ' + n for n in named]) + '\n',
                              encoding='utf8')
            report = run('s26-detail', 'lake', 'env', 'lean', '-j1', str(detail.relative_to(ROOT)))
            for n in named:
                if f"'{n}' depends on axioms:" not in report and f"'{n}' does not depend on any axioms" not in report:
                    raise SystemExit('missing detailed report: ' + n)
    for name in re.findall(r'^#print axioms (\S+)', src, re.M):
        if f"'{name}' depends on axioms:" not in text and f"'{name}' does not depend on any axioms" not in text:
            raise SystemExit('missing audit: ' + name)
    result = dict(mode=mode, targets=targets, imported_Bellman_theorems=int(counts[0][0]),
                  axioms=counts[0][1], gate_arithmetic=len(facts),
                  audit_sha256=hashlib.sha256(src.encode('utf8')).hexdigest())
    if args.s26:
        result.update(named_declarations=len(named), large_rectangles=len(large)//3, masks_per_rectangle=39,
                      refined_rectangles=len(refined), refined_fixed_groups=12,
                      arc25_geometry_boxes=141, arc25_root_boxes=141, arc25_seams=140,
                      arc25_initial_secant_boxes=13, arc25_order_masks=57, arc25_cut_pairs=102,
                      arc25_fixed_windows=9+len(rows), arc25_coefficient_cells=40,
                      arc25_derivative_rectangles=4*16, arc25_sweep_rectangles=199,
                      arc25_projected_masks=47, arc25_projected_pairs=130,
                      continuation_fixed_windows=sum(fixed_counts), continuation_prices=40+1,
                      continuation_secant_boxes=55, continuation_sweep_rectangles=90,
                      terminal_contact_bracket=['2130149/10000000', '21301505/100000000'],
                      arc24_force_interval=['207/1000', '1707/8000'],
                      arc24_geometric_interval=['207/1000', 'Continue25.Contact.threshold'],
                      arc24_fixed_and_moving_interval=['207269/1000000', 'Continue25.Contact.threshold'],
                      arc24_low_fixed_groups=8, arc24_low_moving_rectangles=5,
                      arc24_low_mass_cap='2126747/1000000',
                      arc24_direct_groups=[8, 9, 10, 11],
                      arc24_optimal_interval=['Arc24.Prefix.event', 'Continue25.Contact.threshold'],
                      arc24_root_subcells=12, arc24_angular_tests_per_cell=12,
                      arc24_prefix_event_bracket=['20726964769546/10^14', '20726964769547/10^14'],
                      arc23_normal_event_bracket=['20724201573709/10^14', '20724201573712/10^14'],
                      arc23_prefix_identification='Arc23.event_eq',
                      arc24_zero_length_event='Continue25.Contact.threshold',
                      solution_interval=['Arc24.Prefix.event', '1/2'])
    print(json.dumps(result, indent=2))
    (OUT / (mode + '.json')).write_text(json.dumps(result, indent=2) + '\n', encoding='utf8')


if __name__ == '__main__':
    main()

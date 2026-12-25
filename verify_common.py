"""Recheck the source-only Bellman distribution. Python 3.9+; no pip packages."""
from pathlib import Path
import argparse,sys,hashlib,json,re,subprocess,os,shutil
os.chdir(Path(__file__).resolve().parent)
os.environ.setdefault('LEAN_NUM_THREADS','2')
parser=argparse.ArgumentParser(description=__doc__)
mode=parser.add_mutually_exclusive_group()
mode.add_argument('--source-only',action='store_true')
mode.add_argument('--full',action='store_true')
opts=parser.parse_args()
def check(test,why):
    if not test: raise SystemExit(why)
def run(args,out=None):
    print('+',' '.join(args),flush=True)
    p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if out: Path(out).write_bytes(p.stdout)
    s=p.stdout.decode('utf-8','replace')
    if p.returncode: print(s[-4500:]); raise SystemExit(p.returncode)
    return s
def source(m):
    return Path(*m.split('.')).with_suffix('.lean')
def walk(m,seen):
    if m in seen:return
    check(m.startswith("Bellman.") and not re.search(r'\.S\d\d(?:\.|$)|\.MasterTheorem|\.AxiomAudit',m),m)
    seen.add(m)
    check(source(m).is_file(),f'missing module: {m}')
    s=source(m).read_text(encoding='utf-8-sig')
    check(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|trustCompiler|unsafe)\b',s),f'forbidden token: {m}')
    for imp in re.findall(r'^[ \t]*import\s+(Bellman[\w.]*)',s,re.M): walk(imp,seen)
general=set()
walk('Bellman.Common',general)
check(not any(m.startswith('Bellman.Specialization.') for m in general),'reverse dependency')
allmods=set()
walk('Bellman.Verify',allmods)
expected={source(m).as_posix() for m in allmods} | {'coverage.json','lakefile.toml','lake-manifest.json','lean-toolchain','verify_common.sh','verify_common.py'}
seen=set()
for line in Path('SOURCE_SHA256SUMS').read_text(encoding='utf8').splitlines():
    digest,f=line.split('  ',1)
    check(f in expected and f not in seen, f'unexpected or duplicate source: {f}')
    seen.add(f)
    check(hashlib.sha256(Path(f).read_bytes()).hexdigest()==digest,f'bad source digest: {f}')
check(seen == expected, f'missing sources: {expected-seen}')
check(Path('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.19.0','toolchain mismatch')
lock=json.loads(Path('lake-manifest.json').read_text())
check(any(p['name']=='mathlib' and p['rev']=='c44e0c8ee63ca166450922a373c7409c5d26b00b' for p in lock['packages']),'mathlib mismatch')
required_scopes = set("C1 C2 C3 C4 C4.1 C4.2 C5 C5.1 C6 C6.1 C6.2 C6.3 C6.4 C7 C7.root C8 AE Right".split())
review = json.loads(Path("coverage.json").read_text(encoding="utf8"))
check(set(review) == required_scopes, "incomplete coverage register")
anchors = set()
pending = []
printed = set(re.findall(r'^#print axioms (\S+)',source('Bellman.Verify').read_text(),re.M))
for key, row in review.items():
    check(row['tex'] and row['pdf'] and row['topic'], f'missing references: {key}')
    check(row['status'] in ('reviewed','open'), f'unknown status: {key}')
    if row['status'] != 'reviewed':
        pending.append(key)
    check(row['theorems'] and set(row['theorems']) <= printed, f'unchecked theorem: {key}')
    anchors.update(row['theorems'])
check(all(p in anchors for p in ['Bellman.General.Forest.unified',
    'Bellman.General.Forest.profile_lower','Bellman.Specialization.old_optimality',
    'Bellman.General.Forest.all_curves']), "missing principal theorem")
required_revision = {
    'C1': ['compact_plane_hull'],
    'C2': ['ordered_optimal_subsequence', 'glue_endpoint'],
    'C3': ['first_extreme_traversal'],
    'C4': ['adjacent_normal_cone', 'horizontal_chains', 'same_angle_transition'],
    'C4.1': ['initial_scan', 'two_table_scan'],
    'C4.2': ['degenerate_curve'],
    'C5': ['profile_identity', 'extend_circle'],
    'C6': ['directed_iff', 'separated_integral', 'split_origin', 'split_rebase'],
    'C6.1': ['fixed_envelope'],
    'C6.3': ['no_finite_support_all_atoms', 'moving_arc_windows'],
    'C6.4': ['timeLoad_variation', 'joint_work'],
    'C7': ['finite_windows', 'arc_support_cases'],
    'C8': ['timed_score', 'compact_perturbation'],
    'Right': ['angle_cost_chord', 'closed_strip_limit'],
}
for scope, keys in required_revision.items():
    present = {n.rsplit('.', 1)[-1] for n in review[scope]['theorems']}
    check(set(keys) <= present, f'missing revision theorem: {scope}')
if opts.source_only:
    print('source scan passed',len(allmods));sys.exit(0)
print(run(['lake','--version']))
version=run(['lake','env','lean','--version'])
print(version)
check('version 4.19.0,' in version,'wrong compiler')
for p in lock['packages']:
    where=Path('.lake/packages')/p['name']
    check(run(['git','-C',str(where),'rev-parse','HEAD']).strip()==p['rev'],f'wrong dependency: {where}')
if not Path('.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Complex/Basic.olean').exists():
    run(['lake','exe','cache','get'],'cache.log')
run(['lake','build','Bellman.Common'],'common-build.log')
run(['lake','build','Bellman.Specialization.Revision'],'specialization-build.log')
s=run(['lake','env','lean','-j2','Bellman/Verify.lean'],'axioms.log')
names=set(re.findall(r"^PASS\|[^|]+\|([^|]+)\|",s,re.M))
imports=set(re.findall(r"^IMPORT\|(\S+)",s,re.M))
check(imports==allmods-{'Bellman.Verify'},f'unexpected imports {imports ^ (allmods-{"Bellman.Verify"})}')
for name in re.findall(r'^#print axioms (\S+)',source('Bellman.Verify').read_text(),re.M):
    check(name in names and ("'"+name+"' depends on axioms:" in s or "'"+name+"' does not depend on any axioms" in s),'missing '+name)
total=re.findall(r'^TOTAL\|(\d+)',s,re.M)
check(total==[str(len(names))] and len(names)>0,'incomplete traversal')
print(f'Kernel checks passed for {len(names)} theorem declarations in {len(imports)} modules.')
if opts.full:
    check(anchors <= names, 'missing coverage anchors')
    if pending:
        print('Open review entries:', ', '.join(pending))
        sys.exit(2)
    print(f'Checked {len(review)} scope records and {len(anchors)} distinct theorem anchors.')
    print('Manuscript interpretation is documented in REVIEW.md and is not kernel-checked.')

"""Recheck the source-only Bellman distribution. Python 3.9+; no pip packages."""
from pathlib import Path
import sys,hashlib,json,re,subprocess,os,shutil
os.chdir(Path(__file__).resolve().parent)
os.environ.setdefault('LEAN_NUM_THREADS','2')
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
    s=source(m).read_text(encoding='utf-8-sig')
    check(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|trustCompiler|unsafe)\b',s),f'forbidden token: {m}')
    for imp in re.findall(r'^import\s+(Bellman[\w.]*)',s,re.M): walk(imp,seen)
general=set()
walk('Bellman.Common',general)
check(not any(m.startswith('Bellman.Specialization.') for m in general),'reverse dependency')
allmods=set()
walk('Bellman.Verify',allmods)
expected={source(m).as_posix() for m in allmods} | {'lakefile.toml','lake-manifest.json','lean-toolchain','verify_common.sh','verify_common.py'}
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
if '--source-only' in sys.argv:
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
run(['lake','build','Bellman.Specialization.ClosedAngle'],'specialization-build.log')
s=run(['lake','env','lean','-j2','Bellman/Verify.lean'],'axioms.log')
names=set(re.findall(r"^PASS\|[^|]+\|([^|]+)\|",s,re.M))
imports=set(re.findall(r"^IMPORT\|(\S+)",s,re.M))
check(imports==allmods-{'Bellman.Verify'},f'unexpected imports {imports ^ (allmods-{"Bellman.Verify"})}')
for name in re.findall(r'^#print axioms (\S+)',source('Bellman.Verify').read_text(),re.M):
    check(name in names and "'"+name+"' depends on axioms:" in s,'missing '+name)
total=re.findall(r'^TOTAL\|(\d+)',s,re.M)
check(total==[str(len(names))] and len(names)>0,'incomplete traversal')
print(f'Kernel checks passed for {len(names)} theorem declarations in {len(imports)} modules.')
print('See FORMALIZATION_AUDIT.md for remaining mathematical obligations.')
if '--full' in sys.argv and Path('OPEN.md').read_text(encoding='utf8').strip():
    print('Full specification still has open obligations.');sys.exit(2)

"""Propose per-group weights for the refined S26 interval.
The generated Lean proofs check the enclosures, every gate, and coverage.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
from refined import inputs

DIR = Path(__file__).resolve().parents[1] / 'Bellman/RightPilot'
DIGEST = '8ad2e293f7ae925bb0e277b5724c5f93a05078e37154f04477d48eef7719662a'
LABELS = [(0,8,15),(12,20,3),(21,5,12),(9,17,0),(23,7,14),(11,19,2),
          (22,6,13),(10,18,1),(4,12,17),(16,0,5)]
S = 10**14
ZERO, ONE = (0,0), (S,S)


def neg(a):
    return -a[1], -a[0]


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def mul(a, b):
    p = [x*y for x in a for y in b]
    return min(p)//S, -(-max(p)//S)


def cn(a):
    return neg(a[0]), neg(a[1])


def cm(a,b):
    x,y = a
    u,v = b
    return add(mul(x,u),neg(mul(y,v))), add(mul(x,v),mul(y,u))


def scale(c,t):
    return mul(c[0],t), mul(c[1],t)


def box(zl,zh):
    def root(x):
        return math.isqrt(int(x*S*S))
    a,b = (root(1-zh),root(1-zl)+1),(root(zl),root(zh)+1)
    u = a,neg(b)
    gamma = ((99755100025326,99755100025330),(6994284733751,6994284733756))
    q = ((96592582628906,96592582628907),(-25881904510253,-25881904510251))
    p = cm(cm(gamma,u),(ZERO,neg(ONE)))
    v = b,a
    normals = [(ONE,ZERO),u,q,p,v]
    vec = []
    for n in normals:
        for d in [n,cn(n)]:
            vec.append((d,scale(cm((neg(b),a),d),b),scale(cm((neg(a),neg(b)),d),a)))
    upper = Q(20966,10000)-3*(Q(872927,10**6)-Q(a[1],S))
    return [zl,zh,*[Q(x,S) for x in (*a,*b)]], vec, upper


def proposal(row, upper):
    w = list(map(Q,row['weights_rational']))
    split = w.pop(2)
    if len(w) == 9:
        w = w[:6] + [w[-1],Q(0)] + w[6:8]
    if len(w) == 8:
        w[6:6] = [Q(0),Q(0)]
    w.extend([Q(0)]*(10-len(w)))
    factor = (upper+Q(1,10**7))/sum(w)
    return [Q(int(x*factor*10**10),10**10) for x in w+[split]]


def valid(vec,masks,weights):
    split = int(weights[10]*S)
    rows = []
    for f,w in enumerate(weights[:10]):
        if w:
            t = int(w*S)
            x,y,z = [scale(c,(t,t)) for c in vec[f]]
            rows.append((LABELS[f],[(ZERO,ZERO),x,y,cn(z),z,cn(y),cn(x),(ZERO,ZERO)]))
    for m in masks:
        s = (((m>>24)&1)-(m&1))*split
        x,y = (s,s),ZERO
        for (i,j,k),v in rows:
            u,t = v[((m>>i)&1)+2*((m>>j)&1)+4*((m>>k)&1)]
            x,y = add(x,u),add(y,t)
        if max(map(abs,x))**2+max(map(abs,y))**2 > S**2-S*500:
            return False
    return True


def bands(cells,masks,g):
    def visit(i,j):
        zl,zh = Q(cells[i]['z_rational'][0]),Q(cells[j-1]['z_rational'][1])
        window,vec,upper = box(zl,zh)
        mid = (i+j-1)//2
        for k in dict.fromkeys([mid,i,j-1]):
            w = proposal(cells[k]['complement'][g],upper)
            if valid(vec,masks[g],w):
                return [(window,w)]
        if j-i < 2:
            raise ValueError((g,i,j,upper))
        return visit(i,mid+1)+visit(mid+1,j)
    return visit(0,len(cells))


def read(source):
    raw = (source/'lower_z_refined_global_certificate_2026-10-20.json').read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError('wrong certificate')
    masks = inputs(source/'lower_z_refined_order_partition_2026-10-20.json')[1]
    cells = json.loads(raw)['cells']
    return [bands(cells,masks,g) for g in range(12)]

HEADER = """import Bellman.RightPilot.RefinedReplay

open Bellman.SO2
namespace Bellman.RightPilot.Refined.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

"""
PARAMS = '{z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)'


def cast(x):
    return f'(({x} : ℚ) : ℝ)'


def emit_group(g,rows):
    s = ''
    for i,(window,w) in enumerate(rows):
        n = f'{g}_{i}'
        s += f'private def r{n} : Window := ⟨{", ".join(map(str,window))}⟩\n'
        s += f'private def w{n} : S27.Gate := ⟨#[{", ".join(map(str,w[:-1]))}], {w[-1]}, masks {g}⟩\n'
        s += f'private theorem checked{n} : w{n}.check r{n}.box r{n}.limit = true := by verify_refined_gate\n'
        s += f'private theorem row{n} {PARAMS}\n'
        s += f'    (a : {cast(window[0])} ≤ z) (b : z ≤ {cast(window[1])}) : Pass {g} z :=\n'
        s += f'  pass (r := r{n}) (w := w{n}) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked{n}\n\n'
    s += f'theorem group{g} {PARAMS} : Pass {g} z := by\n'
    s += f'  have a0 : {cast(rows[0][0][0])} ≤ z := by norm_num; exact lo\n'
    for i,(window,w) in enumerate(rows[:-1]):
        s += f'  by_cases b{i} : z ≤ {cast(window[1])}\n'
        s += f'  · exact row{g}_{i} lo hi a{i} b{i}\n'
        s += f'  have a{i+1} := (lt_of_not_ge b{i}).le\n'
    n = len(rows)-1
    return s+f'  exact row{g}_{n} lo hi a{n} (by norm_num; exact hi)\n\n'


def generate(source):
    rows = read(source)
    print('Proposed windows per group:', [len(r) for r in rows])
    for i,gs in enumerate([[0,1,2,3,4,5,7,8,9],[6],[10],[11]]):
        code = HEADER+''.join(emit_group(g,rows[g]) for g in gs)
        yield f'RefinedFixed{i}.lean',code+'end Bellman.RightPilot.Refined.Fixed\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path,help='Directory containing the frozen historical JSON files')
    p.add_argument('--output',type=Path,help='Create new files in this directory instead of comparing')
    args = p.parse_args()
    for name,code in generate(args.source):
        if args.output:
            with (args.output/name).open('x',encoding='utf8',newline='\n') as f:
                f.write(code)
        elif code != (DIR/name).read_text(encoding='utf8'):
            raise SystemExit('certificate differs: '+name)
    print('PASS refined fixed proposals')


if __name__ == '__main__':
    main()

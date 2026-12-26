"""Extract outward-rounded S25 input boxes. No root or optimizer is assumed."""
from pathlib import Path
from fractions import Fraction as Q
import argparse
import hashlib
import json

DIGEST = '655b9da995018129f6f3962d3983de6f591821f6d0fab11a6b935c650c114228'
DEST = Path(__file__).resolve().parents[1] / 'Bellman/RightPilot/Arc25'


def grid(pair):
    lo,hi = map(Q,pair)
    return f'⟨{(lo*10**14).__floor__()}, {(hi*10**14).__ceil__()}⟩'


def generate(src):
    raw = src.read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError('wrong S25 input')
    cells = json.loads(raw)['cells']
    if len(cells) != 141:
        raise ValueError('cell count')
    for start in range(0,141,15):
        out = ['import Bellman.RightPilot.Arc25.Cell', '',
               'namespace Bellman.RightPilot.Arc25.Atlas',
               'set_option maxHeartbeats 0', 'set_option maxRecDepth 40000',
               'set_option Elab.async false', '']
        for i in range(start,min(start+15,141)):
            row = cells[i]
            coords = ', '.join(map(grid,[row['z'],*row['root_box']]))
            out += [f'def cell{i} : Cell := ⟨{coords}⟩',
                    f'theorem verified{i} : cell{i}.check = true := by decide +kernel','']
        out += ['end Bellman.RightPilot.Arc25.Atlas','']
        yield f'Data{start}.lean','\n'.join(out)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('--output',type=Path)
    args = p.parse_args()
    for name,src in generate(args.source):
        if args.output:
            with (args.output/name).open('x',encoding='utf8',newline='\n') as f:
                f.write(src)
        elif (DEST/name).read_text(encoding='utf8') != src:
            raise SystemExit('different data: '+name)
    print('PASS 141 S25 input boxes')

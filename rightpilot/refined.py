import argparse
import json
import hashlib
from pathlib import Path

cycle = "TAdpo_WBvqJkM_ertCU_ysHhF"
labels = [0,6,2,3,4,10,5,13,7,8,9,11,12,18,14,15,16,22,17,1,19,20,21,23,24]
alphabet11 = [0,3,5,8,9,12,15,17,20,21,24]
exact = [1,8,9,32,40,41,256,288,296,297,809,4905,32768,131072,163840,1048576,1179648,1212416,2097152,3145728,3276800,3309568]

def inputs(source):
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "8fc458eedb956cbf8dc1e441c6090e3215ba01a9faed95e2f7d0bd9b110d8d1d":
        raise ValueError('wrong partition')
    alphabet, masks = [], []
    for g in json.loads(raw)['groups']:
        ids = [labels[cycle.index(ch)] for ch in g['cyclic']]
        alphabet.append(ids)
        masks.append(sorted(sum(1<<i for j,i in enumerate(ids) if m>>j & 1) for m in g['masks']))
    return alphabet+[alphabet11], masks+[exact]

def closure(alphabet, masks):
    whole = [sum(1<<i for i in xs) for xs in alphabet]
    def good(g, remaining):
        b = remaining & whole[g]
        return b == 0 or b == whole[g] or b in masks[g] or (b ^ whole[g]) in masks[g]
    seen, todo = set(), []
    def step(i, l, n, phase, live):
        if i in [24,12,0]:
            if i != 24-12*phase:
                return
            phase += 1
        rem = sum(1<<labels[(l+j)%25] for j in range(n))
        state = (l,n,phase,tuple(g for g in live if good(g,rem)))
        if state not in seen:
            seen.add(state)
            todo.append(state)
    for i in range(25):
        step(i,(i+1)%25,24,0,range(13))
    while todo:
        l,n,p,gs = todo.pop()
        if not n:
            if p == 3 and not gs:
                raise ValueError('uncovered terminal')
        elif n == 1:
            step(l,l,0,p,gs)
        else:
            step(l,(l+1)%25,n-1,p,gs)
            step((l+n-1)%25,l,n-1,p,gs)
    return sorted(seen)

def emit(source):
    alpha, masks = inputs(source)
    rows = closure(alpha, masks)
    out = """import Bellman.SO2.S27.EndpointOrder

/-! Refined 22-label partition. Three further, unused labels complete
the original 25-slot interface. The certified run visits every slot.
The actual forest labels are a permutation of the angular positions. -/
open Bellman.SO2 Bellman.SO2.S27 Bellman.SO2.S27.OrderCover
namespace Bellman.RightPilot.Refined

def positions : List (Fin 25) := LABELS

def label (i : ℕ) := positions.getD i 0

def alphabet (g : ℕ) : List (Fin 25) :=
  if g < 9 then FiniteGateFirstCell.alphabet17
  else if g = 9 then FiniteGateFirstCell.alphabet19
  else if g = 12 then EndpointOrder.alphabet11
  else ALPHA

def masks (g : ℕ) : List ℕ :=
  if g < 9 then LowOrderCover.groupMasks g
  else if g = 9 then NINE
  else if g = 10 then TEN
  else if g = 11 then ELEVEN
  else EndpointOrder.exactMasks

def next (phase i : ℕ) : Option ℕ :=
  if i = 24 then (if phase = 0 then some 1 else none)
  else if i = 12 then (if phase = 1 then some 2 else none)
  else if i = 0 then (if phase = 2 then some 3 else none)
  else some phase

def goodCut (first len g : ℕ) : Bool :=
  let whole := orderMask (alphabet g)
  let tail := orderMask ((strip 25 first len).map label) &&& whole
  let front := whole ^^^ tail
  decide (tail = 0 ∨ front = 0 ∨ front ∈ masks g ∨ tail ∈ masks g)

def config : Config := ⟨25,next,(fun n => decide (n = 3)),goodCut⟩
def groups := List.range 13

def states : Array State := #[
"""
    for tag, val in zip(["LABELS","ALPHA","NINE","TEN","ELEVEN"],
                        [labels,alpha[10],*masks[9:12]]):
        out = out.replace(tag, str(val))
    out += ',\n'.join(f'  ⟨{l},{n},{p},{list(gs)}⟩' for l,n,p,gs in rows)
    out += """]

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

"""
    chunks, names = [], []
    for i in range(0, len(rows), 32):
        chunk = f'(states.toList.drop {i})' if i else 'states.toList'
        if i+32 < len(rows):
            chunk = f'({chunk}.take 32)'
        chunks.append(chunk)
        names.append(f'scan{i}')
        out += f'private theorem scan{i} : {chunk}.all (checkState config states) = true := by decide +kernel\n'
    out += """
theorem checked : checkFast config (initial config 0 groups) states = true := by
  rw [checkFast_eq]
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  have split : states.toList = CHUNKS := rfl
  conv_lhs => rw [split]
  simp only [List.all_append,NAMES,Bool.and_self]

end Bellman.RightPilot.Refined
"""
    return out.replace("CHUNKS"," ++ ".join(chunks)).replace("NAMES",",".join(names))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description='Rebuild the refined finite-state proof input')
    p.add_argument('partition', type=Path)
    p.add_argument('--output', type=Path)
    args = p.parse_args()
    data = emit(args.partition)
    if args.output:
        with args.output.open('x', encoding='utf8', newline='\n') as f:
            f.write(data)
    else:
        path = Path(__file__).resolve().parents[1] / 'Bellman/RightPilot/RefinedData.lean'
        if path.read_text(encoding='utf8') != data:
            raise SystemExit('refined partition mismatch')
    print('PASS refined order table')

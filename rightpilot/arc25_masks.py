"""Replay the historical extra22_1 finite order selection, without optimization.

Run from any directory with Python 3. No third-party modules are needed.
By default the history directory is found beside the repository, in
sources/restored/history/research_bundle/project/research. Use --history
to point to a separately restored copy. Use --lean to override GapMasks.lean.
The recorded allowed-mask sets are inputs from the historical numerical proposal.
This checks the finite selection and mask projection, not geometric completeness
or validity of the numerical proposal.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
from collections import deque

REPO = Path(__file__).resolve().parents[1]
HISTORY = REPO.parent / "sources/restored/history/research_bundle/project/research"
PARENT = "lower_z_regroup_g9_z47_200_2026-10-20.json"
PROPOSAL = "lower_z_extra_forest_z119_500_gamma7_100_2026-10-20.json"
GENERATOR = "lower_z_extra_forest_proposals_2026_10_20.py"
PARTITION = "lower_z_refined_order_partition_2026-10-20.json"
LEAN = REPO / "Bellman/RightPilot/Arc25/GapMasks.lean"
EXPECTED = {
    PARENT: "576b05e8d02492ce1bef92c0460ed2ac020000f4821eba8048b0a915f1242f68",
    PROPOSAL: "35893b09ad81f16bfd78d35810580149ecd86881ff88c39fd17ad2925fe5d03f",
    GENERATOR: "d2835af09add25ef361dd4ecaa5d4ca21e021301b6b863f0b36f19db54841fa0",
    PARTITION: "8fc458eedb956cbf8dc1e441c6090e3215ba01a9faed95e2f7d0bd9b110d8d1d",
}
CY = "TAdpoWBvqJkMertCUysHhF"
OLD_CY = "TdpoWvqJkMertUysHhF"
EARLY = "FHUhsy"
CHAIN = "treMkJq"
LATE = "TWdopv"
FULL = (1 << len(CY)) - 1


def read_bound(name):
    data = (HISTORY / name).read_bytes()
    if sha256(data).hexdigest() != EXPECTED[name]:
        raise ValueError(f"historical input digest mismatch: {name}")
    return data


def children(parent):
    """All circular end-removal orders projecting to the given parent."""
    old = set(parent)
    if len(old) != len(parent) or not old <= set(CY) or not old:
        raise ValueError("invalid parent")

    def visit(prefix, rest, j):
        if not rest:
            assert j == len(parent)
            yield prefix
            return
        for side in ([0] if len(rest) == 1 else [0, -1]):
            v = rest[side]
            if v in old and (j == len(parent) or v != parent[j]):
                continue
            yield from visit(prefix + v, rest[1:] if side == 0 else rest[:-1],
                             j + int(v in old))

    for i, v in enumerate(CY):
        if v not in old or v == parent[0]:
            yield from visit(v, CY[i + 1:] + CY[:i], int(v in old))


def ordered_parents():
    """Circular end removals with EARLY < CHAIN < LATE in visit order."""
    assert len(set(EARLY + CHAIN + LATE)) == len(OLD_CY) == 19
    assert set(EARLY + CHAIN + LATE) == set(OLD_CY)
    before = {v: set() for v in OLD_CY}
    for v in CHAIN[:1]:
        before[v].update(EARLY)
    for a, b in zip(CHAIN, CHAIN[1:]):
        before[b].add(a)
    for v in LATE:
        before[v].add(CHAIN[-1])

    def visit(prefix, rest):
        if not rest:
            yield prefix
            return
        for side in ([0] if len(rest) == 1 else [0, -1]):
            v = rest[side]
            if before[v] <= set(prefix):
                yield from visit(prefix + v, rest[1:] if side == 0 else rest[:-1])

    for i, v in enumerate(OLD_CY):
        if not before[v]:
            yield from visit(v, OLD_CY[i + 1:] + OLD_CY[:i])


def masks(order):
    if len(order) != len(CY) or set(order) != set(CY):
        raise ValueError("invalid child")
    mask = 0
    out = set()
    for v in order[:-1]:
        mask |= 1 << CY.index(v)
        out.add(min(mask, FULL ^ mask))
    return frozenset(out)


def graph_data(allowed):
    """Generate proposed finite closure tables for independent Lean checking."""
    base, broad = allowed
    rel = ([(a, CHAIN[0]) for a in EARLY] + list(zip(CHAIN, CHAIN[1:]))
           + [(CHAIN[-1], b) for b in LATE])
    required = [sum(1 << CY.index(a) for a, b in rel if b == v) for v in CY]

    def step(state, i):
        m, flag = state
        if m < 0 or m > FULL:
            return None
        starts = m & (FULL ^ (((m << 1) & FULL) | (m >> 21)))
        if starts & (starts - 1):
            return None
        if m & (1 << i) or m & required[i] != required[i]:
            return None
        if m and not (m >> ((i - 1) % 22) & 1 or m >> ((i + 1) % 22) & 1):
            return None
        n = m + (1 << i)
        c = min(n, FULL ^ n)
        if n != FULL and c not in broad:
            return None
        return n, flag or (n != FULL and c not in base)

    forward = {(0, False)}
    q = deque(forward)
    while q:
        state = q.popleft()
        for i in range(22):
            t = step(state, i)
            if t is not None and t not in forward:
                forward.add(t)
                q.append(t)
    backward = {(FULL, True)}
    q = deque(backward)
    while q:
        t = q.popleft()
        for i in range(22):
            if not (t[0] >> i & 1):
                continue
            for flag in (False, True):
                s = t[0] ^ (1 << i), flag
                if step(s, i) == t and s not in backward:
                    backward.add(s)
                    q.append(s)
    live = forward & backward
    assert len(forward) == 90 and len(backward) == 226 and len(live) == 59
    return required, sorted(forward), sorted(backward), live, step


def emit_data(allowed):
    required, forward, backward, _, _ = graph_data(allowed)
    def ns(xs):
        return "[" + ", ".join(map(str, xs)) + "]"
    def states(xs):
        return "[" + ", ".join(f"({m}, {str(b).lower()})" for m, b in xs) + "]"
    print("import Bellman.RightPilot.Arc25.GapMasks")
    print("/-! Finite tables proposed by rightpilot/arc25_masks.py; closure is checked in OrderMasks. -/")
    print("namespace Bellman.RightPilot.Arc25.Order")
    for name, values in (("baseMasks", sorted(allowed[0])), ("broadMasks", sorted(allowed[1])),
                         ("requiredMasks", required)):
        print(f"def {name} : List Nat := {ns(values)}")
    print(f"def forward : List (Prod Nat Bool) := {states(forward)}")
    print(f"def backward : List (Prod Nat Bool) := {states(backward)}")
    print("end Bellman.RightPilot.Arc25.Order")


def emit_witnesses(allowed):
    _, _, backward, live, step = graph_data(allowed)
    back = set(backward)
    paths = {(0, False): []}
    queue = deque(paths)
    while queue:
        s = queue.popleft()
        for i in range(22):
            t = step(s, i)
            if t is not None and t not in paths:
                paths[t] = paths[s] + [i]
                queue.append(t)
    witnesses = {}
    for s in sorted(live):
        m, _ = s
        if m in (0, FULL):
            continue
        mask = min(m, FULL ^ m)
        suffix = []
        t = s
        while t != (FULL, True):
            for i in range(22):
                u = step(t, i)
                if u in back:
                    suffix.append(i)
                    t = u
                    break
            else:
                raise ValueError("no finishing path")
        witnesses.setdefault(mask, (s, paths[s], suffix))
    print("import Bellman.RightPilot.Arc25.OrderMasks")
    print("namespace Bellman.RightPilot.Arc25.Order")
    print("def witnesses : List (Prod Nat (Prod State (Prod (List (Fin 22)) (List (Fin 22))))) := [")
    def fins(xs):
        return "[" + ", ".join(map(str, xs)) + "]"
    rows = []
    for m, (s, xs, ys) in sorted(witnesses.items()):
        rows.append(f"({m}, ({s[0]}, {str(s[1]).lower()}), {fins(xs)}, {fins(ys)})")
    print(",\n".join(rows))
    print("]")
    print("end Bellman.RightPilot.Arc25.Order")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all replay checks are active")
    global HISTORY, LEAN
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, default=HISTORY,
                        help="historical research directory containing the bound inputs")
    parser.add_argument("--lean", type=Path, default=LEAN, help="GapMasks.lean path")
    parser.add_argument("--emit-order-data", action="store_true",
                        help="print the proposed Lean closure tables")
    parser.add_argument("--emit-witnesses", action="store_true",
                        help="print one successful Lean walk per historical mask")
    args = parser.parse_args()
    HISTORY, LEAN = args.history, args.lean
    raw = {name: read_bound(name) for name in EXPECTED}
    parent = json.loads(raw[PARENT])
    proposal = json.loads(raw[PROPOSAL])
    partition = json.loads(raw[PARTITION])
    assert proposal["cyclic"] == CY and len(proposal["groups"]) == 2
    assert proposal["parent_partition_source"] == PARENT
    assert partition["source_sha256"][PROPOSAL] == EXPECTED[PROPOSAL]
    allowed = [set(g["allowed_masks"]) for g in proposal["groups"]]
    if args.emit_order_data:
        emit_data(allowed)
        return
    if args.emit_witnesses:
        emit_witnesses(allowed)
        return
    recorded_parents = [r["order"] for r in parent["uncovered"]]
    parents = list(ordered_parents())
    assert set(parents) == set(recorded_parents)
    assert len(parents) == len(set(parents)) == 1024
    all_orders = []
    selected = [[], []]
    for p in parents:
        for order in children(p):
            all_orders.append(order)
            m = masks(order)
            # Replay first-fit against the two recorded allowed-mask sets.
            for k, permitted in enumerate(allowed):
                if m <= permitted:
                    selected[k].append(order)
                    break
            else:
                raise ValueError(f"unassigned child: {order}")
    assert len(all_orders) == len(set(all_orders)) == 8192
    for k, orders in enumerate(selected):
        recorded_orders = proposal["groups"][k]["orders"]
        assert len(orders) == len(set(orders)) == len(recorded_orders)
        assert set(orders) == set(recorded_orders)
        group = next(g for g in partition["groups"] if g["name"] == f"extra22_{k}")
        assert group["cyclic"] == CY and recorded_orders == group["orders"]
        assert sorted(set().union(*(masks(o) for o in orders))) == group["masks"]
    result = sorted(set().union(*(masks(o) for o in selected[1])))
    match = re.search(r"def historicalMasks : List ℕ := \[([^\]]+)\]",
                      LEAN.read_text(encoding="utf8"))
    assert match and list(map(int, match[1].split(","))) == result
    assert [len(g) for g in selected] == [6144, 2048] and len(result) == 57
    _, forward, backward, live, _ = graph_data(allowed)
    assert sorted({min(m, FULL ^ m) for m, _ in live if m not in (0, FULL)}) == result
    print(json.dumps({
        "status": "PASS",
        "source_sha256": EXPECTED,
        "parents": len(parents),
        "unique_children": len(all_orders),
        "first_fit_orders": [len(g) for g in selected],
        "extra22_1_masks": result,
        "scope": "historical finite selection and mask projection only",
    }, indent=2))


if __name__ == "__main__":
    main()

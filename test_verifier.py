"""Exercise the distribution's integrity checks only on disposable source copies."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
manifest = Path("SOURCE_SHA256SUMS")
entry = Path("Bellman/Common.lean")


def scan(name, expected, *arguments):
    result = subprocess.run([sys.executable, "-X", "utf8", "verify_common.py",
                             "--source-only", *arguments], cwd=tmp, text=True,
                            encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (result.returncode == 0) != (name == "baseline") or expected not in result.stdout:
        raise RuntimeError(f"{name} returned {result.returncode}\n{result.stdout}")
    print(f"PASS {name} ({result.returncode})")


with tempfile.TemporaryDirectory() as directory:
    tmp = Path(directory)
    lines = (root / manifest).read_bytes().splitlines(keepends=True)
    for path in [manifest] + [Path(line.decode().strip().split("  ", 1)[1]) for line in lines]:
        (tmp / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / path, tmp / path)
    scan("baseline", "source scan passed")
    scan("exclusive modes", "not allowed with argument", "--full")
    (tmp / manifest).write_bytes(b"".join(lines[1:]))
    scan("missing digest", "missing sources:")
    (tmp / manifest).write_bytes(b"".join(lines + lines[:1]))
    scan("duplicate digest", "unexpected or duplicate source:")
    shutil.copyfile(root / manifest, tmp / manifest)
    (tmp / entry).unlink()
    scan("missing import target", "missing module: Bellman.Common")
    for suffix, error in [("  ", "bad source digest:"),
                          ("theorem incomplete : True := by sorry", "forbidden token:"),
                          ("axiom fabricated : False", "forbidden token:"),
                          ("  import Bellman.S01.Hidden", "Bellman.S01.Hidden"),
                          ("import Bellman.Specialization.Transfer", "reverse dependency")]:
        (tmp / entry).write_bytes((root / entry).read_bytes() + b"\n" + suffix.encode())
        scan(suffix.strip() or "modified bytes", error)

    shutil.copyfile(root / entry, tmp / entry)
    coverage = Path("coverage.json")

    def mutate_review(name, edit, error):
        report = json.loads((root / coverage).read_text(encoding="utf8"))
        edit(report)
        blob = json.dumps(report).encode()
        (tmp / coverage).write_bytes(blob)
        # Rebind the digest to test the structural check independently.
        digest = hashlib.sha256(blob).hexdigest().encode()
        (tmp / manifest).write_bytes(b"".join(
            digest + line[64:] if line.strip().endswith(b"  coverage.json") else line
            for line in lines))
        scan(name, error)

    mutate_review("missing C6.1", lambda r: r.pop("C6.1"), "incomplete coverage register")
    mutate_review("empty C8 evidence", lambda r: r["C8"].update(theorems=[]), "unchecked theorem")
    mutate_review("unlisted theorem", lambda r: r["C5"]["theorems"].append("Bellman.nonexistent"),
                  "unchecked theorem")
    mutate_review("invalid review status", lambda r: r["C1"].update(status="unknown"), "unknown status")
    mutate_review("missing directed equivalence", lambda r: r["C6"]["theorems"].remove(
        "Bellman.General.Forest.directed_iff"), "missing revision theorem: C6")

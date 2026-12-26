"""Extract the historical proposal into a portable input.

Only this optional provenance check needs the historical file.
"""
import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHA256 = "bd08aff17f1fdf2008fc9429d890fd21c87ef84c9e13173b199a04f71657f693"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("history", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    raw = args.history.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise SystemExit("historical input SHA-256 mismatch")
    source = json.loads(raw)["edge_cover"]
    proposal = {
        "source_sha256": SHA256,
        "rectangles": [
            {"z": r["z"], "sigma": r["sigma"],
             "weights_rational": r["accepted"]["weights_rational"]}
            for r in source["rectangles"]
        ],
        "point_targets": [
            {"z": p["z"], "mass_upper": p["mass_upper"]}
            for p in source["point_targets"]
        ],
    }
    text = json.dumps(proposal, indent=2, ensure_ascii=False) + "\n"
    output = HERE / "proposal.json"
    if args.check:
        if not output.exists() or output.read_text(encoding="utf-8") != text:
            raise SystemExit("frozen proposal differs")
        print("Frozen proposal matches historical input")
    else:
        output.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()

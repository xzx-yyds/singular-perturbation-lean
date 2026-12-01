#!/usr/bin/env python3
"""Search the shipped public declaration index (no network, third-party packages or build needed)."""
import argparse
import csv
from pathlib import Path


def rows(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", help="Qualified name or case-insensitive name fragment")
    parser.add_argument("--exact", action="store_true", help="Require the exact case-sensitive qualified name")
    parser.add_argument("--limit", type=int, default=20, help="Maximum displayed matches (0: all)")
    args = parser.parse_args()
    if args.limit < 0 or not args.name.strip():
        parser.error("provide a nonempty name and a nonnegative limit")
    root = Path(__file__).resolve().parents[1]
    modules = {r["module"]: r for r in rows(root / "docs" / "Modules.tsv")}
    matches = []
    for r in rows(root / "DECLARATIONS.tsv"):
        n = r["declaration"]
        if r["visibility"] == "public" and (n == args.name if args.exact else args.name.casefold() in n.casefold()):
            matches.append(r)
    matches.sort(key=lambda r: r["declaration"])
    print(f"{len(matches)} public match(es)")
    for r in matches[:args.limit or None]:
        m = modules[r["module"]]
        print(f"{r['kind']} {r['declaration']}\n  import {r['module']}\n  {m['path']}:{r['line']}  (origin {r['source_id']}:{r['original_line']})\n  topic: {m['topic']}  representative example: {m['example']}")
    return 0 if matches else 1


if __name__ == "__main__":
    raise SystemExit(main())

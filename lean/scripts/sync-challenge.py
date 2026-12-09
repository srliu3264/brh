#!/usr/bin/env python3
"""Keep the definitions in Challenge.lean a verbatim copy of those in BRH/Statement.lean.

Comparator requires every declaration used by the advertised statements to be identical in the
Challenge and Solution environments. The Solution imports the definitions from the library module
BRH/Statement.lean. Challenge.lean may import only Mathlib, so it carries a verbatim copy of the
region between the `-- BEGIN DEFINITIONS` and `-- END DEFINITIONS` markers. Keeping the whole
region in one module on both sides also makes Lean's auxiliary proof terms identical.

Usage, from the Lean project root:
    python3 scripts/sync-challenge.py            # exit 1 if the copy is out of date
    python3 scripts/sync-challenge.py --write    # rewrite the copy from BRH/Statement.lean
"""
import pathlib
import re
import sys

SOURCE = "BRH/Statement.lean"
REGION = re.compile(r"-- BEGIN DEFINITIONS\n.*?-- END DEFINITIONS\n", re.S)


def region(text: str, where: str) -> str:
    found = REGION.findall(text)
    if len(found) != 1:
        raise SystemExit(f"{where}: expected exactly one BEGIN/END DEFINITIONS region")
    return found[0]


def main() -> int:
    root = pathlib.Path(__file__).resolve().parents[1]
    challenge = root / "Challenge.lean"
    original = challenge.read_text(encoding="utf-8")
    source = region((root / SOURCE).read_text(encoding="utf-8"), SOURCE)
    if region(original, "Challenge.lean") == source:
        print("Challenge.lean is in sync with " + SOURCE)
        return 0
    if "--write" in sys.argv[1:]:
        challenge.write_text(REGION.sub(lambda _: source, original, count=1), encoding="utf-8")
        print("Challenge.lean updated from " + SOURCE)
        return 0
    print("Challenge.lean is out of sync; run: python3 scripts/sync-challenge.py --write")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

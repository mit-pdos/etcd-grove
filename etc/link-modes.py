#!/usr/bin/env python3
"""The `Link.lean` files `etc/gen-link.py` generates: one line `MODE FILE` each, read off its usage text
(`etc/gen-link.py --MODE > FILE`), for the `links` step of `etc/gates.sh`.

Exits 1, saying why on stderr, when that step's comparison would pass without comparing anything
(2026-12-28: a merge committed an empty `gen-link.py` and an empty server `Link.lean`, and `links` said ok):
- `gen-link.py` lists no mode;
- a listed file is missing;
- a `Link.lean` of the repository, listed or not, is empty.

usage: etc/link-modes.py [--root DIR]
       etc/link-modes.py --selftest     (each case above is refused, and a good tree accepted)
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

GOOD = {"etc/gen-link.py": '"""\nusage: etc/gen-link.py --a > Proof/a/Link.lean\n"""\n',
        "Proof/a/Link.lean": "module\n", "Proof/b/Link.lean": "module\n"}
CASES = [  # name, files changed (None: not there), expected errors' text ("": accepted)
    ("good", {}, ""),
    ("empty generator", {"etc/gen-link.py": ""}, "lists no mode"),
    ("empty generator and Link", {"etc/gen-link.py": "", "Proof/a/Link.lean": ""}, "Proof/a/Link.lean is empty"),
    ("empty listed Link", {"Proof/a/Link.lean": ""}, "Proof/a/Link.lean is empty"),
    ("empty unlisted Link", {"Proof/b/Link.lean": "\n"}, "Proof/b/Link.lean is empty"),
    ("missing Link", {"Proof/a/Link.lean": None}, "Proof/a/Link.lean is missing"),
]


def read(root, f):
    with open(os.path.join(root, f), encoding="utf-8") as h:
        return h.read()


def check(root):
    """The (mode, file) pairs, and what is wrong."""
    modes = sorted(set(re.findall(r"etc/gen-link\.py (--[a-z0-9-]+) > ([^ \n]*Link\.lean)", read(root, "etc/gen-link.py"))))
    errs = [] if modes else ["etc/gen-link.py lists no mode (is it empty?)"]
    tracked = subprocess.run(["git", "-C", root, "ls-files", "-z", "--", "Link.lean", "*/Link.lean"],
                             check=True, capture_output=True, text=True).stdout.split("\0")
    for f in sorted({f for _, f in modes} | {f for f in tracked if f}):
        if not os.path.exists(os.path.join(root, f)):
            errs.append(f"{f} is missing")
        elif not read(root, f).strip():
            errs.append(f"{f} is empty")
    return modes, errs


def selftest():
    bad = 0
    for name, change, want in CASES:
        with tempfile.TemporaryDirectory() as d:
            for f, s in {**GOOD, **change}.items():
                if s is not None:
                    os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
                    with open(os.path.join(d, f), "w", encoding="utf-8") as h:
                        h.write(s)
            subprocess.run(["git", "init", "-q", d], check=True)
            subprocess.run(["git", "-C", d, "add", "."], check=True)
            modes, errs = check(d)
            ok = any(want in e for e in errs) if want else not errs and modes == [("--a", "Proof/a/Link.lean")]
            if not ok:
                bad += 1
                print(f"FAILED {name}: modes {modes}, errors {errs}, wanted {want!r}")
    print("link-modes selftest:", "FAILED" if bad else f"ok ({len(CASES)} cases)")
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest()
    modes, errs = check(a.root)
    for m, f in modes:
        print(m, f)
    for e in errs:
        print(f"links: {e}", file=sys.stderr)
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())

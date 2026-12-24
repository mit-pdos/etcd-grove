#!/usr/bin/env python3
"""Compare `etc/lean_header.py` with Lean's own two header parsers (`etc/LeanHeaderCompare.lean`) on every
`.lean` file under the repository and its packages, on the self-test's texts of `etc/import-all-check.py`,
and on random headers. Needs Lean; by hand, after a Lean bump or a change to `etc/lean_header.py`.

A difference (exit 1): a text ours accepts and either of Lean's accepts with another reading. A text both of
Lean's accept and ours rejects is reported, not an error (it is stricter on purpose), but no file may be one.

usage: etc/lean-header-compare.py [RANDOM_TEXTS (default 200000)] [SEED]
"""
import collections
import importlib.util
import os
import pathlib
import random
import subprocess
import sys

sys.dont_write_bytecode = True
ETC = pathlib.Path(__file__).resolve().parent
ROOT = ETC.parent
sys.path.insert(0, str(ETC))
from lean_header import HeaderError, parse  # noqa: E402

WORDS = ["module", "prelude", "import", "public", "meta", "all", "A", "A.B", "«A»", "A.«b c»", "A.", ".B", "1", "A.1",
         "αβ", "λ", "x'", "section", "open", "def", " ", "  ", "\n", "\n", "\t", "\r", "\r\n", "-- c\n", "--", "/- c -/",
         "/--/", "/-/", "-/", "/-", "/-! d -/", "/-- d -/", "-", "/", "\u00a0", "«", "»", "."]
COMMON = ["module", "import", "import", "public", "meta", "all", "A", "B.C", "«A»", " ", " ", "\n", "\n", "/- c -/", "-- c\n"]


def ours(t):
    try:
        h = parse(t)
    except HeaderError:
        return "error"
    return ("module" if h.module else "plain") + "".join(
        " " + "public:" * (i.public and h.module) + "meta:" * i.meta + "all:" * i.all + ".".join(i.name).replace("\n", "\1").replace("\t", "\2")
        for i in h.imports if i.name != ("Init",))


def lean(texts=None, files=None):
    data = "\0".join(texts) if files is None else "\n".join(files)
    r = subprocess.run(["lake", "env", "lean", "--run", str(ETC / "LeanHeaderCompare.lean")]
                       + (["--texts"] if files is None else []), cwd=ROOT, input=data.encode(),
                       stdout=subprocess.PIPE, check=True)
    return [tuple(x.split("\t")) for x in r.stdout.decode().split("\n")[:-1]]


def report(what, names, texts, theirs):
    if not len(names) == len(texts) == len(theirs):
        sys.exit(f"{what}: {len(texts)} texts, {len(theirs)} answers")
    count, wrong, strict = collections.Counter(), [], []
    for n, t, (lake, comp) in zip(names, texts, theirs):
        o = ours(t)
        if o != "error":
            if any(x not in ("error", o) for x in (lake, comp)):
                count["DIFFERENT"] += 1
                wrong.append((n, o, lake, comp))
            else:
                count["same" if o == lake == comp else "accepted by ours, rejected by one of Lean's or both"] += 1
        elif "error" in (lake, comp):
            count["rejected by ours and by one of Lean's or both"] += 1
            if what == "files":
                print("  rejected", n)
        elif lake != comp:
            count["rejected by ours, read differently by Lean's two"] += 1
        else:
            count["rejected by ours only"] += 1
            strict.append((n, lake))
    print(f"{what}: {len(texts)}: " + "; ".join(f"{v} {k}" for k, v in sorted(count.items())))
    for w in wrong[:20]:
        print("  DIFFERENT", *map(repr, w))
    return wrong, strict


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    files = []
    for base in (ROOT, *sorted((ROOT / ".lake" / "packages").glob("*"))):
        for d, subdirs, fs in os.walk(base):
            subdirs[:] = [s for s in subdirs if s not in (".lake", ".git")]
            files += [os.path.join(d, f) for f in fs if f.endswith(".lean")]
    texts = [pathlib.Path(f).read_bytes().decode("utf-8") for f in files]
    w1, s1 = report("files", files, texts, lean(files=files))
    for s in s1[:20]:
        print("  only ours rejects", *map(repr, s))
    spec = importlib.util.spec_from_file_location("import_all_check", ETC / "import-all-check.py")
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    cases = [(name, t) for name, t, _ in check.CASES]
    w2, s2 = report("self-test texts", [c[0] for c in cases], [c[1] for c in cases], lean([c[1] for c in cases]))
    for s in s2:
        print("  only ours rejects", *map(repr, s))
    rand = []
    for i in range(n):
        words = WORDS if i % 2 else COMMON
        sep = "" if i % 4 < 2 else " "
        rand.append(("module" + sep if i % 3 else "") + sep.join(rng.choice(words) for _ in range(rng.randint(0, 14))))
    w3, s3 = report("random texts", rand, rand, lean(rand))
    for s in rng.sample(s3, min(12, len(s3))):
        print("  only ours rejects", *map(repr, s))
    return 1 if w1 or w2 or w3 or s1 else 0


if __name__ == "__main__":
    sys.exit(main())

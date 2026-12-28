#!/usr/bin/env python3
"""model-fields-check: our models of real Go packages declare the structs that the packages declare.

Reflection reads a struct's fields (Perennial #775: `reflect.Value.Field`, `NumField`, and so `%v` of a
struct), and a proof over a model sees the model's. A model that declares a struct with other fields than
the real package makes that reading wrong: `%v` of a `log/slog.Record`, which our model empties, is `{}`
in the model. Perennial makes its own models' redeclared types opaque to reflection
(`go.layoutModelled`); that list does not name ours (its docs/KNOWN_LIMITATIONS.md, `reflect`).

So this script compares every struct type of every model in models/ with the real package's
(models/internal/fieldsdiff, which reads both sources), and every difference must be in
etc/model-fields-allow.txt with its reason:

    TYPE KIND : reason        TYPE is <import path>.<name>

KIND is `exported` (the exported fields differ: name, type, order), `private` (only unexported ones do)
or `added` (the real package has no such type). A struct that differs from the real one must have an
unexported or a blank field: reflection is stuck on it, so that `%v` of one is stuck and not wrong. No
entry allows one without (coordinator-E, #102 8125356257). An entry that matches nothing is stale and fails, so does
a directory of models/ with Go files that is neither compared nor listed below as no model of a package.
It compares declarations only: that a model fills an exported field as Go does is the model's own claim.

    etc/model-fields-check.py            check (exit 1 on a difference not listed, or a stale entry)
    etc/model-fields-check.py --list     print every difference, with the fields
"""

import concurrent.futures
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODELS = os.path.join(ROOT, "models")
sys.path.insert(0, MODELS)
import diff  # noqa: E402
import goroot  # noqa: E402

# the release the models are of, whatever the caller runs (etc/gates.sh exports an older one)
os.environ["GOTOOLCHAIN"] = goroot.GO_VERSION

ALLOW = os.path.join(ROOT, "etc", "model-fields-allow.txt")
KINDS = ("exported", "private", "added")

# Files spliced into a real standard-library package by goose (a Code/<pkg>.toml's [model] table).
STD_SPLICED = ["go/token", "hash/crc32", "internal/godebug", "net", "net/netip", "os", "syscall"]
# The same, of this repository's packages: the model's directory -> the package's.
OWN_SPLICED = {"github.com/mit-pdos/etcd-grove/examples/lib/durable": "examples/lib/durable"}
# No model of a real package: our codec helpers, schema dumps, tests and tools.
NO_MODEL = ["jsoncodec", "jsondesc", "pbcodec", "pbdesc", "pbtext", "pbtexttest", "rpcdesc", "internal"]


def pairs():
    """(import path, real directory, model directory) of every model package."""
    src = os.path.join(goroot.goroot(), "src")
    out = [(p, os.path.join(src, p), os.path.join(MODELS, p))
           for p in sorted(set(STD_SPLICED) | set(goroot.STD_MODELS))]
    out += [(p, os.path.join(ROOT, d), os.path.join(MODELS, p)) for p, d in OWN_SPLICED.items()]
    for m, (path, _) in diff.MODULE_MODELS.items():
        for md, ud in diff.upstream_dir(m):
            if diff.go_files(md):
                rel = os.path.relpath(md, os.path.join(MODELS, m))
                out.append((path if rel == "." else f"{path}/{rel}", ud, md))
    return out


def uncovered(ps):
    seen = {os.path.realpath(md) for _, _, md in ps}
    bad = []
    for d, _, _ in os.walk(MODELS):
        rel = os.path.relpath(d, MODELS)
        if diff.go_files(d) and os.path.realpath(d) not in seen \
                and not any(rel == n or rel.startswith(n + "/") for n in NO_MODEL):
            bad.append(rel)
    return sorted(bad)


def read_allow():
    out = {}
    with open(ALLOW, encoding="utf-8") as fh:
        for i, line in enumerate(fh, 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            head, sep, reason = line.partition(" : ")
            f = head.split()
            if not sep or not reason.strip() or len(f) != 2 or f[1] not in KINDS or f[0] in out:
                sys.exit(f"model-fields-check: {ALLOW}:{i}: want one `TYPE KIND : reason` per type")
            out[f[0]] = f[1]
    return out


def main():
    ps = pairs()
    bad = [f"models/{d}: neither compared with a real package nor listed as no model (NO_MODEL)"
           for d in uncovered(ps)]
    with tempfile.TemporaryDirectory(prefix="fieldsdiff-") as tmp:
        exe = os.path.join(tmp, "fieldsdiff")
        env = dict(os.environ, GOWORK="off")
        subprocess.run(["go", "build", "-o", exe, "./internal/fieldsdiff"], cwd=MODELS, env=env, check=True)

        def run(p):
            return subprocess.run([exe, p[1], p[2]], capture_output=True, text=True)
        with concurrent.futures.ThreadPoolExecutor(8) as ex:
            rs = list(ex.map(run, ps))
    found, count = {}, 0
    for (path, _, _), r in zip(ps, rs):
        if r.returncode != 0:
            sys.exit(f"model-fields-check: {path}: {r.stderr.strip()}")
        for line in r.stdout.splitlines():
            name, kind, *fields = line.split("\t")
            if name == "#":
                count += int(kind)
            else:
                if kind.endswith("-bare"):
                    kind = kind.removesuffix("-bare")
                    bad.append(f"{path}.{name}: differs from the real struct, and has no unexported or blank "
                               f"field to make `%v` of one stuck: {fields[0]}")
                found[f"{path}.{name}"] = (kind, fields[0])
    if "--list" in sys.argv[1:]:
        for t, (kind, fields) in sorted(found.items()):
            print(f"{t} {kind} {fields}")
        return 0
    allow = read_allow()
    for t, (kind, fields) in sorted(found.items()):
        if allow.get(t) != kind:
            bad.append(f"{t}: {kind}: {fields}")
    bad += [f"{t} {k}: stale entry of etc/model-fields-allow.txt" for t, k in allow.items() if t not in found]
    for b in bad:
        print("model-fields-check:", b)
    if bad:
        print("model-fields-check: FAILED (declare the struct as the real package does, or list it in "
              "etc/model-fields-allow.txt with the reason it is safe)")
        return 1
    print(f"model-fields-check: ok ({count} struct types of {len(ps)} packages; {len(found)} listed differences)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

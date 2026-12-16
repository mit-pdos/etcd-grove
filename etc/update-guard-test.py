#!/usr/bin/env python3
"""Tests of the refusal gate for baseline writers (etc/proof_roots.py's `build_fingerprint` and
`check_update`; etcd-grove#91, 2026-12-16): `etc/tcb-report.py --check --update` (the trust base, a
collection, with or without `--reuse`) and `etc/pin-check.py --check --update` write nothing unless
the data they write from was computed on the current, complete build. On a synthetic build, with
`check_built` (`lake build --no-build`) replaced: no Lean, no Lake, under a few seconds. Run by
etc/gates.sh."""
import contextlib
import importlib.util
import io
import json
import os
import sys
import tempfile

sys.dont_write_bytecode = True
ETC = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ETC)
import proof_roots  # noqa: E402

fails = []


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    if not cond:
        fails.append(what)


def script(name):
    spec = importlib.util.spec_from_file_location(name.replace("-", "_"), os.path.join(ETC, name))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def run_main(mod, argv):
    """`mod.main()` with `argv`: (exit status, output)."""
    out = io.StringIO()
    old = sys.argv
    sys.argv = [mod.__file__, *argv]
    try:
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            try:
                st = mod.main()
            except SystemExit as e:
                st = e.code
    finally:
        sys.argv = old
    if isinstance(st, str):
        out.write(st + "\n")
        st = 1
    return st or 0, out.getvalue()


def read(p):
    with open(p, encoding="utf-8") as f:
        return f.read()


def write(p, text):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f:
        f.write(text)


# loaded before root_modules is replaced (they read the real roots at import)
tcb = script("tcb-report.py")
pin = script("pin-check.py")

with tempfile.TemporaryDirectory() as tmp:
    lib = os.path.join(tmp, "build", "lib", "lean")
    manifest = os.path.join(tmp, "lake-manifest.json")
    write(manifest, '{"packages": []}\n')
    for m in ("Proof/A/Link", "Proof/B/Link"):
        for ext in (".olean", ".ilean", ".olean.private"):
            write(os.path.join(lib, m + ext), m + ext)
    write(os.path.join(lib, "Proof/A/Link.trace"), "{}")

    # the fingerprint: stable; any artifact recompiled, restored, added or removed changes it
    fp = lambda: proof_roots.build_fingerprint(lib, manifest)  # noqa: E731
    f0 = fp()
    check(fp() == f0, "fingerprint: stable")
    write(os.path.join(lib, "Proof/A/Link.trace"), '{"x": 1}')
    check(fp() == f0, "fingerprint: a .trace is not an artifact")
    olean = os.path.join(lib, "Proof/A/Link.olean")
    st = os.stat(olean)
    os.utime(olean, ns=(st.st_atime_ns, st.st_mtime_ns + 10**9))
    f1 = fp()
    check(f1 != f0, "fingerprint: a recompiled .olean (mtime) changes it")
    os.utime(olean, ns=(st.st_atime_ns, st.st_mtime_ns))
    check(fp() == f0, "fingerprint: back to the same file, same fingerprint")
    keep = os.path.join(tmp, "keep")
    os.link(olean, keep)  # the old inode stays allocated: the replacement gets another
    tmpf = olean + ".new"
    write(tmpf, read(olean))
    os.utime(tmpf, ns=(st.st_atime_ns, st.st_mtime_ns))
    os.replace(tmpf, olean)
    check(fp() != f0, "fingerprint: a restored .olean (same bytes and mtime, new inode) changes it")
    priv = os.path.join(lib, "Proof/B/Link.olean.private")
    os.remove(priv)
    check(fp() != f0, "fingerprint: a removed .olean.private changes it")
    write(manifest, '{"packages": [1]}\n')
    f2 = fp()
    write(priv, "Proof/B/Link.olean.private")
    check(fp() != f2, "fingerprint: an added artifact changes it")

    # check_update on a JSON, with the build "up to date" or not
    proof_roots.BUILD_LIB = lib
    real_fp = proof_roots.build_fingerprint
    proof_roots.build_fingerprint = lambda lib=None, manifest_=None: real_fp(lib, manifest)
    mods = ["Proof.A.Link", "Proof.B.Link"]
    proof_roots.root_modules = lambda: list(mods)
    built = {"ok": True, "calls": 0}

    def fake_check_built(prog, env):
        built["calls"] += 1
        if not built["ok"]:
            sys.exit(f"{prog}: the build is not up to date (Proof.B.Link and what imports them)")
    proof_roots.check_built = fake_check_built
    js = os.path.join(tmp, "tcb.json")

    def write_json(build, modules=mods, body=()):
        meta = {"t": "meta", "modules": modules, "head": "x", "watch": proof_roots.watch_args()}
        if build is not None:
            meta["build"] = build
        write(js, "\n".join(json.dumps(o, separators=(",", ":")) for o in [meta, *body]) + "\n")

    def upd():
        proof_roots._BUILT_FP = None
        try:
            with contextlib.redirect_stderr(io.StringIO()):
                proof_roots.check_update("t", js)
            return None
        except SystemExit as e:
            return str(e.code)

    write_json(proof_roots.build_fingerprint())
    check(upd() is None, "check_update: a JSON of the current, up-to-date build passes")
    built["ok"] = False
    check("not up to date" in (upd() or ""), "check_update: a stale or failed build refuses")
    built["ok"] = True
    write_json(None)
    check("no build fingerprint" in (upd() or ""), "check_update: a JSON without a build refuses")
    write_json("changed")
    check("changed while" in (upd() or ""), "check_update: a build during the run refuses")
    write_json(proof_roots.build_fingerprint(), modules=mods[:1])
    check("1 missing: Proof.B.Link" in (upd() or ""), "check_update: a root module missing refuses")
    write_json(proof_roots.build_fingerprint())
    os.utime(olean)  # a module rebuilt after the JSON
    check("another build" in (upd() or ""), "check_update: a JSON of an earlier build refuses")

    # etc/tcb-report.py: `--reuse --collection C --check --update` on a JSON of an earlier build
    # (the 2026-12-16 run) writes nothing; `--check` alone is not refused
    coll = os.path.join(tmp, "coll.txt")
    coll_text = "roots ^nothing-matches$\naxiom stale.axiom\n"
    write(coll, coll_text)
    write_json("0" * 32)
    st_, out = run_main(tcb, ["--json", js, "--reuse", "--collection", coll, "--check", "--update"])
    check(st_ != 0 and "refusing to write the collections" in out and read(coll) == coll_text,
          f"tcb-report --reuse --collection --check --update: refused, nothing written ({st_})")
    st_, out = run_main(tcb, ["--json", js, "--reuse", "--check", "--update"])
    check(st_ != 0 and "refusing to write etc/tcb-baseline.txt" in out,
          f"tcb-report --reuse --check --update: refused ({st_})")
    st_, out = run_main(tcb, ["--json", js, "--reuse", "--collection", coll, "--check"])
    check("refusing" not in out and read(coll) == coll_text,
          "tcb-report --reuse --collection --check: not refused (unchanged)")

    # etc/pin-check.py --check --update
    base = os.path.join(tmp, "pin-baseline.txt")
    raw = os.path.join(tmp, "raw.jsonl")
    ax = {"t": "axiom", "name": "Perennial.EtcdGrove.a.wp_proof", "module": "Proof.A.Link", "i": 0}

    def write_base(n):
        pin.write_baseline(base, {f"unpinned gone{i}.wp_proof k.F" for i in range(n)})
        return read(base)

    def write_raw(build, runs=1, done=1):
        objs = ([{"t": "pinmeta", "build": build, "runs": runs}] if build is not None else []) \
            + [{"t": "done", "axioms": 1, "ms": 0}] * done
        write(raw, "".join(json.dumps(o) + "\n" for o in objs))

    def pin_upd():
        return run_main(pin, ["--json", js, "--baseline", base, "--reuse-raw", raw,
                              "--check", "--update"])

    cur = proof_roots.build_fingerprint()
    b = write_base(3)
    write_json("0" * 32, body=[ax])
    write_raw(cur)
    st_, out = pin_upd()
    check(st_ != 0 and "refusing" in out and read(base) == b,
          f"pin-check --update: a JSON of another build refused, nothing written ({st_})")
    write_json(cur, body=[ax])
    write_raw(None)
    st_, out = pin_upd()
    check(st_ != 0 and "records no build" in out and read(base) == b,
          "pin-check --update --reuse-raw: an output without its build refused")
    write_raw(cur, runs=2, done=1)
    st_, out = pin_upd()
    check(st_ != 0 and "1 of 2 Lean runs finished" in out and read(base) == b,
          "pin-check --update: a Lean run cut short refused")
    b = write_base(60)
    write_raw(cur)
    st_, out = pin_upd()
    check(st_ != 0 and "refusing to remove 60 of 60" in out and read(base) == b,
          "pin-check --update: removing 60 of 60 lines with an axiom walked by no run refused")
    write_base(3)
    st_, out = pin_upd()
    check(st_ == 0 and read(base).count("\nunpinned ") == 0,
          f"pin-check --update: a complete, current run removes the 3 stale lines ({st_})")
    write_base(3)
    write_json("0" * 32, body=[ax])
    st_, out = run_main(pin, ["--json", js, "--baseline", base, "--reuse-raw", raw, "--check"])
    check("refusing" not in out and st_ == 1 and "3 stale" in out,
          "pin-check --check: not refused (unchanged: reports the stale lines)")

if fails:
    print(f"update-guard-test: {len(fails)} FAILED")
    sys.exit(1)
print("update-guard-test: ok")

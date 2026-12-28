#!/usr/bin/env python3
"""pbgen's pbmodel mode on etcd's and raft's own message packages, in a scratch copy of the forks.

    examples/models/pbetcd/pbmodel_forks.py [--keep] [--scale X] [--no-race]

The same-package methods (models/protobuf/pbgen.py --pbmodel; models/protobuf/pbgen_core.py's doc,
"THE SAME-PACKAGE METHODS") are written into each message type's own package. This script never
writes into the forks: it copies the modules the examples' go.mod pins (etcd's api/v3, server/v3,
client/v3 and pkg/v3 at the fork's edc800c, raft at d2c16c5: etc/goose.py's pins, which
`etc/goose.py --check` keeps equal to examples/go.mod's) out of the module cache into a temporary
directory, makes a module whose go.mod is the examples' with `replace`s of those by the copies (and
the examples' relative replaces made absolute), and there:

  0. checks that no type embedding a message declares its own ProtoReflect or Reset
     (embedcheck/: protobuf-go would dispatch to it, the protobuf model to the embedded message's
     PbModel* methods; #37, the S3 review's item 3), in every package of the five modules at the
     pins, of the examples' own module (the kits Goose translates) and of the grpc model
     (models/grpc, through models/grpc/gomodel.py);
  1. checks that no Go file of the copies, nor of the grpc model, names a generated method
     (PbModel...) or the generated file's import names: the methods are the only code that may
     (#37, D1's condition 1);
  2. runs pbgen --pbmodel on this directory's protobuf.toml (the roots of the codec mode, plus the
     types etcd keeps in bbolt or the WAL that zeldovich's review named), which writes
     pbmodel_gen.go and pbmodel_gen_test.go into every package of the closure;
  3. runs `go test -tags pbmodel` on those packages (each package's generated tests against
     protobuf-go v1.36.12: Marshal, Unmarshal with mutations and unknown fields, Size, Clone, the
     size cache's interleavings), and their concurrent test again under -race.

  4. runs pbgen --pbtext on pbtext.toml (the messages whose String() the server formats, and the two
     legacy types of raft_internal_stringer.go), which writes pbtext_gen.go and pbtext_gen_test.go into
     their packages, and runs those tests (tags pbmodel, pbtextchoose) against the real String(), and
     etcd's stringers over the methods against the same over the real ones (stringers_test.go.txt).
     `--record` writes their corpora (models/pbtexttest/corpus) afresh; `--text-only` runs only this and 5;
  5. runs the two legacy messages' own String(), proto.CompactTextString(m), with etcd's file unchanged, over
     the real github.com/golang/protobuf v1.5.4 and over its model (models/golang-protobuf, whose
     CompactTextString calls PbModelCompactText), and compares the transcripts (compacttext_test.go.txt).

Prints the per-package counts; exits 1 on any failure. `--keep` leaves the scratch directory.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EXAMPLES = os.path.normpath(os.path.join(HERE, "..", ".."))
ROOT = os.path.normpath(os.path.join(EXAMPLES, ".."))
PBGEN = os.path.join(ROOT, "models", "protobuf", "pbgen.py")
MODULES = ["go.etcd.io/etcd/api/v3", "go.etcd.io/etcd/server/v3", "go.etcd.io/etcd/client/v3",
           "go.etcd.io/etcd/pkg/v3", "go.etcd.io/raft/v3"]
GRPC_MODEL = os.path.join(ROOT, "models", "grpc")
EMBEDCHECK = os.path.join(HERE, "embedcheck")
# the generated methods' names (every one starts with the prefix) and the generated file's import
# names (etc/gates.sh checks the repository's Go code for the same)
PREFIX = re.compile(r"\bPbModel\w*|\bpbmodel(codec|atomic)\b")


def packages(mod, d):
    """The import paths of the Go packages of module `mod` in directory d (no testdata, no nested
    module, no test-only directory)."""
    out = []
    for dp, dns, fns in os.walk(d):
        dns[:] = sorted(x for x in dns if x != "testdata" and not x.startswith((".", "_")))
        if dp != d and os.path.exists(os.path.join(dp, "go.mod")):
            dns[:] = []
            continue
        if any(f.endswith(".go") and not f.endswith("_test.go") for f in fns):
            rel = os.path.relpath(dp, d)
            out.append(mod if rel == "." else mod + "/" + rel.replace(os.sep, "/"))
    return out


def embedcheck(cmd, cwd, env, pkgs, what, tags=None):
    """go list -export -json -deps of pkgs (cmd: the go command, or gomodel.py's), into embedcheck;
    with tags, that build's files (`goose`: the files the translation sees, #37's review)."""
    flags = ["-tags", tags] if tags else []
    if tags:
        what = f"{what}, -tags {tags}"
    lst = subprocess.run(cmd + ["list", "-e", "-export", "-json", "-deps"] + flags + pkgs, cwd=cwd, env=env,
                         capture_output=True, text=True)
    if lst.returncode != 0:
        sys.exit(f"pbmodel_forks: go list for embedcheck ({what}) failed:\n{lst.stderr[-3000:]}")
    r = subprocess.run(["go", "run", "."], cwd=EMBEDCHECK, env=env, input=lst.stdout, capture_output=True,
                       text=True)
    print(f"{what}: " + r.stdout.strip().replace("\n", f"\n{what}: "))
    if r.returncode != 0:
        sys.exit(f"pbmodel_forks: a type embedding a message declares ProtoReflect or Reset ({what}):\n{r.stderr}")


def go(args, cwd, env, check=True):
    r = subprocess.run(["go"] + args, cwd=cwd, env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        sys.exit(f"go {' '.join(args)} (in {cwd}) failed:\n{r.stdout}{r.stderr}")
    return r


def written(out, name, mods):
    """The import paths of the packages pbgen wrote a file `name` into."""
    pkgs = []
    for line in out.splitlines():
        if line.startswith("wrote ") and line.endswith("/" + name):
            d = os.path.dirname(line[len("wrote "):])
            for m, md in mods.items():
                if d.startswith(md + os.sep) or d == md:
                    pkgs.append(m + d[len(md):].replace(os.sep, "/"))
    return pkgs


def pbmodel_step(a, mod, mods, env):
    # 2. the methods and their tests, written into the copies
    toml = os.path.join(HERE, "protobuf.toml")
    r = subprocess.run([sys.executable, PBGEN, toml, mod, "--pbmodel"], cwd=mod, env=env,
                       capture_output=True, text=True)
    print(r.stdout, end="")
    if r.returncode != 0:
        sys.exit(f"pbgen --pbmodel failed (exit {r.returncode}):\n{r.stderr}")
    pkgs = written(r.stdout, "pbmodel_gen.go", mods)
    # 3. the generated tests, and the concurrent one under -race
    tenv = dict(env, PBGEN_TEST_SCALE=a.scale)
    r = go(["test", "-count=1", "-v", "-tags", "pbmodel", "-timeout", "60m"] + pkgs, mod, tenv, check=False)
    for line in r.stdout.splitlines():
        if re.search(r"^(ok|FAIL|---)|encodings,|decoded,|comparisons|operations compared", line):
            print(line)
    if r.returncode != 0:
        print(r.stdout[-6000:] + r.stderr[-3000:])
        sys.exit("pbmodel_forks: the generated methods differ from protobuf-go")
    if not a.no_race:
        r = go(["test", "-count=1", "-race", "-tags", "pbmodel", "-run", "TestPbModelConcurrent|TestPbModelCache",
                "-timeout", "60m"] + pkgs, mod, tenv, check=False)
        print(r.stdout, end="")
        if r.returncode != 0:
            print(r.stderr[-3000:])
            sys.exit("pbmodel_forks: the -race run failed")
    return pkgs


def compacttext_step(tmp, mod, mods, env):
    # 5. CompactTextString: the real golang/protobuf and the model, on etcd's unchanged stringers
    d = os.path.join(mods["go.etcd.io/etcd/api/v3"], "etcdserverpb")
    if "PbModel" in open(os.path.join(d, "raft_internal_stringer.go")).read():
        sys.exit("pbmodel_forks: step 5 runs before step 4 rewrites raft_internal_stringer.go")
    test = os.path.join(d, "compacttext_test.go")
    shutil.copy(os.path.join(HERE, "compacttext_test.go.txt"), test)
    model = os.path.join(tmp, "golang-protobuf-model")
    r = subprocess.run([sys.executable, os.path.join(ROOT, "models", "golang-protobuf", "gomodel.py"), "assemble", model],
                       cwd=mod, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"pbmodel_forks: golang-protobuf/gomodel.py assemble failed:\n{r.stdout}{r.stderr}")
    outs = {}
    for what in ("real", "model"):
        if what == "model":
            go(["mod", "edit", f"-replace=github.com/golang/protobuf={model}"], mod, env)
        out = os.path.join(tmp, f"compacttext-{what}.txt")
        r = go(["test", "-count=1", "-v", "-tags", "pbmodel", "-run", "TestCompactTextTranscript",
                "go.etcd.io/etcd/api/v3/etcdserverpb"], mod, dict(env, COMPACTTEXT_OUT=out), check=False)
        if r.returncode != 0 or "compacttext: " not in r.stdout:
            sys.exit(f"pbmodel_forks: compacttext ({what}) failed:\n{r.stdout[-4000:]}{r.stderr[-3000:]}")
        used = go(["list", "-f", "{{.Dir}}", "github.com/golang/protobuf/proto"], mod, env).stdout.strip()
        if used.startswith(model) != (what == "model"):
            sys.exit(f"pbmodel_forks: compacttext ({what}) ran with golang/protobuf from {used}")
        outs[what] = open(out).read().splitlines()
    go(["mod", "edit", "-dropreplace=github.com/golang/protobuf"], mod, env)
    os.remove(test)
    if outs["real"] != outs["model"]:
        i = next((i for i, (x, y) in enumerate(zip(outs["real"], outs["model"])) if x != y), min(map(len, outs.values())))
        sys.exit("pbmodel_forks: CompactTextString differs at message "
                 f"{i}:\nreal:  {outs['real'][i:i + 1]}\nmodel: {outs['model'][i:i + 1]}")
    print(f"CompactTextString: golang/protobuf v1.5.4 and the model equal on {len(outs['real'])} messages")


def pbtext_generate(mod, mods, env):
    # 4. the text methods and their tests
    toml = os.path.join(HERE, "pbtext.toml")
    r = subprocess.run([sys.executable, PBGEN, toml, mod, "--pbtext"], cwd=mod, env=env, capture_output=True,
                       text=True)
    print(r.stdout, end="")
    if r.returncode != 0:
        sys.exit(f"pbgen --pbtext failed (exit {r.returncode}):\n{r.stderr}")
    return written(r.stdout, "pbtext_gen.go", mods)


def pbtext_step(a, mod, mods, env, pkgs):
    # etcd's own stringers over the methods (stringers_test.go.txt): in the scratch copy, String and
    # CompactTextString of a message dispatch on a variable
    d = os.path.join(mods["go.etcd.io/etcd/api/v3"], "etcdserverpb")
    gen = open(os.path.join(d, "pbtext_gen.go")).read()
    n = 0
    for f, old, new in (("rpc.pb.go", "protoimpl.X.MessageStringOf(x)", "x.PbModelText()"),
                        ("raft_internal.pb.go", "protoimpl.X.MessageStringOf(x)", "x.PbModelText()"),
                        ("raft_internal_stringer.go", "proto.CompactTextString(m)", "m.PbModelCompactText()")):
        lines = open(os.path.join(d, f)).read().split("\n")
        for i, l in enumerate(lines):
            if old not in l:
                continue
            decl = l if l.startswith("func") else lines[i - 1]
            t = re.match(r"func \(\w+ \*(\w+)\) String\(\) string \{", decl)
            if not t:
                sys.exit(f"pbmodel_forks: {f}:{i + 1}: not a String method")
            if re.search(rf"func \(m \*{t[1]}\) {new[2:-2]}\(", gen):
                lines[i] = l.replace("return " + old, f"if pbtextUseModel {{ return {new} }}; return {old}")
                n += 1
        with open(os.path.join(d, f), "w") as fh:
            fh.write("\n".join(lines))
    with open(os.path.join(d, "pbtext_use.go"), "w") as fh:
        fh.write("//go:build pbmodel\n\npackage etcdserverpb\n\nvar pbtextUseModel bool\n")
    shutil.copy(os.path.join(HERE, "stringers_test.go.txt"), os.path.join(d, "stringers_test.go"))
    print(f"etcd's stringers: {n} String methods dispatch on the test's variable")
    tenv = dict(env)
    if a.record:
        tenv["PBTEXT_RECORD"] = os.path.join(ROOT, "models", "pbtexttest", "corpus")
    r = go(["test", "-count=1", "-v", "-tags", "pbmodel pbtextchoose", "-run", "TestPbModelText|TestPbModelCompactText|TestStringer",
            "-timeout", "60m"] + pkgs, mod, tenv, check=False)
    for line in r.stdout.splitlines():
        if re.search(r"^(ok|FAIL|---)|pbtexttest:", line):
            print(line)
    if r.returncode != 0 or "--- PASS: TestStringerPanics" not in r.stdout:
        print(r.stdout[-6000:] + r.stderr[-3000:])
        sys.exit("pbmodel_forks: the text methods differ from the real String()")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--keep", action="store_true", help="keep the scratch directory")
    ap.add_argument("--scale", default="0.3", help="PBGEN_TEST_SCALE for the generated tests")
    ap.add_argument("--no-race", action="store_true", help="skip the -race run")
    ap.add_argument("--text-only", action="store_true", help="only step 4, the text mode")
    ap.add_argument("--record", action="store_true", help="step 4 writes models/pbtexttest/corpus")
    a = ap.parse_args()
    env = dict(os.environ, GOWORK="off", GOFLAGS="-mod=mod")
    env.setdefault("GOPROXY", "off")
    tmp = tempfile.mkdtemp(prefix="pbmodel-forks-")
    ok = False
    try:
        # the pinned modules' directories (the module cache), copied, writable
        mods = {}
        for m in MODULES:
            j = json.loads(go(["list", "-m", "-json", m], EXAMPLES, env).stdout)
            d = (j.get("Replace") or j)["Dir"]
            dst = os.path.join(tmp, "src", m.replace("/", "_"))
            shutil.copytree(d, dst)
            for dp, dns, fns in os.walk(dst):
                os.chmod(dp, 0o755)
                for f in fns:
                    os.chmod(os.path.join(dp, f), 0o644)
            mods[m] = dst
        # 0. no type embedding a message declares ProtoReflect or Reset: the five modules at the
        # pins and the examples' own packages (in the examples' module), the grpc model
        pins = [p for m, d in mods.items() for p in packages(m, d)]
        # (each also in the goose build, whose files goose translates: a `//go:build goose` file
        # with such a type would otherwise go unseen)
        for tags in () if a.text_only else (None, "goose"):
            embedcheck(["go"], EXAMPLES, env, pins + ["./..."], "the forks and the examples", tags)
            embedcheck([sys.executable, os.path.join(GRPC_MODEL, "gomodel.py"), EXAMPLES], EXAMPLES, env,
                       packages("google.golang.org/grpc", GRPC_MODEL), "the grpc model", tags)
        # 1. nothing but the generated methods names the prefix
        bad = []
        for m, d in list(mods.items()) + [("google.golang.org/grpc (model)", GRPC_MODEL)]:
            for dp, _, fns in os.walk(d):
                for f in fns:
                    if f.endswith(".go"):
                        p = os.path.join(dp, f)
                        for i, line in enumerate(open(p, encoding="utf-8", errors="replace"), 1):
                            if PREFIX.search(line):
                                bad.append(f"{os.path.relpath(p, d)}:{i}: {line.strip()}")
        if bad:
            sys.exit("pbmodel_forks: the forks or the grpc model name the generated methods' prefix:\n" +
                     "\n".join(bad))
        # the scratch module: the examples' go.mod and go.sum, relative replaces made absolute, the
        # three modules replaced by the copies
        mod = os.path.join(tmp, "mod")
        os.makedirs(mod)
        shutil.copy(os.path.join(EXAMPLES, "go.mod"), mod)
        shutil.copy(os.path.join(EXAMPLES, "go.sum"), mod)
        j = json.loads(go(["mod", "edit", "-json"], mod, env).stdout)
        edits = []
        for r in j.get("Replace") or []:
            new = r["New"]
            if not new.get("Version") and new["Path"].startswith("."):
                old = r["Old"]["Path"] + ("@" + r["Old"]["Version"] if r["Old"].get("Version") else "")
                edits.append(f"-replace={old}={os.path.normpath(os.path.join(EXAMPLES, new['Path']))}")
        edits += [f"-replace={m}={d}" for m, d in mods.items()]
        go(["mod", "edit"] + edits, mod, env)
        pkgs = [] if a.text_only else pbmodel_step(a, mod, mods, env)
        text = pbtext_generate(mod, mods, env)
        compacttext_step(tmp, mod, mods, env)
        pbtext_step(a, mod, mods, env, text)
        print(f"pbmodel_forks: ok ({len(pkgs)} packages: {', '.join(pkgs)}; text: {', '.join(text)})")
        ok = True
    finally:
        if a.keep:
            print(f"(kept {tmp})")
        else:
            shutil.rmtree(tmp, ignore_errors=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

"""The root theorems of `etc/tcb-report.py` and `etc/verified-code.py`, and running
`etc/tcb-report.lean` on them (shared by the two; not a script).

The layout (CLAUDE.md): `Code/<pkg>` and `GeneratedProof/<pkg>` are Goose translations,
`Spec/<pkg>/<fn>.lean` and `Proof/<pkg>/<fn>.lean` a Go function's spec and proof, and
a package's `Proof/<pkg>/Link.lean` links every proof to its callees' (`T.wp_M :
T.M.spec`; `Results.lean` beside it restates exported results).  A project of
`etc/goose.py` may translate more packages into a module root of its own (a `Part`,
`<root>/Code/`, ..., `<root>/Proof/`), for a Go path that is also translated from another
source; the modules that reach one part root's translations cannot be imported with
those that reach another's, or the main root's same path.  A project translated into a
root of its own (`Project.root`: the witness experiment's `RaftWitness/`; raft v3.7's parallel tree `Raft37/` was one) is a part root
here too.

The roots are the theorems of every `Link.lean`, `MainLinked.lean` (an example's `Main` linked
by hand) and `Results.lean` under `Proof/` and
`<root>/Proof/`, so a new package's proofs are picked up when its directory has them.
`etc/tcb-report.lean` imports the modules of one run into one environment; the runs
group the root modules by the part roots they reach (none, for most), and by the local
translations they reach of a standard-library package Perennial also translates (`Code.os`,
project `bboltfs`: it declares the same names as `Perennial.Code.os`, which raft's
translation imports), read off the import graph of this repository's files.

The JSON (`.lake/tcb.json` by default) starts with a `{"t":"meta", ...}` line naming the
modules it was computed from and the commit; `load` refuses one that is not of the
current modules (the result of an interrupted or failed run, or of an older layout).
A new run keeps the previous JSON's axiom and `dh` lines (the deep fingerprints and the
definitions' hashes they are made of) in `prev_path(json_path)` (`.lake/tcb.prev.json`), so
that `etc/tcb-report.py --check` can name the definitions whose change changed an axiom's.
"""

import concurrent.futures
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.dont_write_bytecode = True  # no etc/__pycache__
sys.path.insert(0, os.path.join(ROOT, "etc"))
import goose  # noqa: E402  (etc/goose.py: the projects, their parts)

# The module roots of the projects' parts and of the projects translated into a root of
# their own (`<root>/Code/`, ..., `<root>/Proof/`).
PART_ROOTS = sorted({root for p in goose.PROJECTS for root, _, _, _ in goose.pieces(p) if root})
# This repository's specs and proofs, as module prefixes and directories.
# (`SpecPlan/`, the spec plan, is not a project's root: specs only, no proofs, no roots, no
# axioms or `sorry`s; the scripts built on these lists ignore it. CLAUDE.md, Layout.)
PROJECT_MODS = tuple(["Spec.", "Proof."] + [f"{r}.{d}." for r in PART_ROOTS
                                             for d in ("Spec", "Proof")])
PROJECT_DIRS = tuple(m.rstrip(".").replace(".", "/") for m in PROJECT_MODS)
ROOT_DIRS = ("Proof",) + tuple(os.path.join(r, "Proof") for r in PART_ROOTS)
LOCAL_DIRS = ("Code", "TrustedCode", "GeneratedProof", "ManualProof", "Spec", "Proof") + tuple(
    PART_ROOTS)
# `MainLinked.lean`: an example's `Main` linked by hand over its callees' Links (no
# `etc/gen-link.py` mode links several packages); its results are linked results too
ROOT_FILES = ("Link.lean", "MainLinked.lean", "Results.lean", "TopLevelRobustness.lean")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(.*)$", re.M)
NAMESPACE = re.compile(r"^namespace\s+(\S+)", re.M)


def module_of(path):
    """`Proof/<pkg>/Link.lean` -> `Proof.<pkg>.Link`."""
    return os.path.relpath(path, ROOT).removesuffix(".lean").replace(os.sep, ".")


def path_of(mod):
    return os.path.join(ROOT, *mod.split(".")) + ".lean"


def mod_path(m):
    return m.replace(".", "/") + ".lean"


def is_project(mod):
    """Whether module `mod` is one of this repository's specs or proofs."""
    return mod.startswith(PROJECT_MODS)


def root_modules():
    """Every `Link`/`Results` module, sorted."""
    mods = []
    for d in ROOT_DIRS:
        for dp, _, fs in os.walk(os.path.join(ROOT, d)):
            mods += [module_of(os.path.join(dp, f)) for f in fs if f in ROOT_FILES]
    return sorted(mods)


def link_modules():
    return [m for m in root_modules() if m.endswith((".Link", ".MainLinked"))]


def namespace():
    """The namespace this repository's declarations are in (`A.B.`: the longest common
    prefix of the namespaces the `Link.lean` files open before their first theorem),
    stripped from the names shown."""
    common = None
    opened = []
    for m in link_modules():
        with open(path_of(m), encoding="utf-8") as f:
            text = f.read()
        first = re.search(r"^theorem\b", text, re.M)
        ns = [c for n in NAMESPACE.findall(text[: first.start() if first else None])
              for c in n.split(".")]
        opened.append((m, ns))
        if common is None:
            common = ns
        else:
            k = 0
            while k < min(len(common), len(ns)) and common[k] == ns[k]:
                k += 1
            common = common[:k]
    # A `Link.lean` whose namespace leaves the one the others share shortens the common prefix,
    # which renames every name the reports show (each baseline entry then reads as gone): fail
    # loudly instead, naming it (remote 2026-11-21, dsv-epaxos 2026-11-23). Generic: the shared
    # prefix is the two-component namespace most `Link`s open.
    heads = {}
    for m, ns in opened:
        heads.setdefault(".".join(ns[:2]), []).append(m)
    if len(heads) > 1:
        major = max(heads, key=lambda h: len(heads[h]))
        odd = [f"{path_of(m)} (namespace {h or '(none)'})"
               for h, ms in heads.items() if h != major for m in ms]
        raise SystemExit("proof_roots: these Link.lean files open a namespace outside "
                         f"{major}, which every other Link.lean shares; that would rename every "
                         "axiom in the reports. Put their results under it (or name the file "
                         "Results.lean if it is not a link):\n  " + "\n  ".join(odd))
    return "".join(c + "." for c in common or [])


def link_namespace(mod):
    """The namespace a `Link.lean` opens before its first theorem beyond `namespace()`
    (`concurrency.`, `btree.`; usually empty): its results are named in it."""
    with open(path_of(mod), encoding="utf-8") as f:
        text = f.read()
    first = re.search(r"^theorem\b", text, re.M)
    ns = "".join(c + "." for n in NAMESPACE.findall(text[: first.start() if first else None])
                 for c in n.split("."))
    return ns.removeprefix(namespace())


def link_pending(mod):
    """The results of a `Link.lean` that rest on a function specified but not proved yet (its
    `section links_pending`, `etc/gen-link.py`'s `fn: ?`): their names, as declared (`T.wp_M`)."""
    with open(path_of(mod), encoding="utf-8") as f:
        text = f.read()
    m = re.search(r"^section links_pending\b(.*?)^end links_pending\b", text, re.M | re.S)
    return set(re.findall(r"^theorem ([\w.«»']+)", m.group(1), re.M)) if m else set()


_LOCAL_DIRS_SET = frozenset(LOCAL_DIRS)
_PART_ROOTS_SET = frozenset(PART_ROOTS)
_NET_PART_RE = re.compile(r"Net\.(Code|GeneratedProof|TrustedCode|ManualProof|Spec|Proof)\.net\.")


def _read_header_imports(path):
    """Read local `import` targets from a `.lean` file's header (stopping at the first
    declaration, instead of reading and regex-scanning the entire file)."""
    res = []
    try:
        with open(path, encoding="utf-8") as f:
            in_block = 0
            for line in f:
                s = line.lstrip()
                if in_block:
                    i = 0
                    n = len(s)
                    while i < n:
                        if s.startswith("/-", i):
                            in_block += 1
                            i += 2
                        elif s.startswith("-/", i):
                            in_block -= 1
                            i += 2
                            if in_block == 0:
                                s = s[i:].lstrip()
                                break
                        else:
                            i += 1
                    else:
                        continue
                if not s or s.startswith("--"):
                    continue
                if s.startswith("/-"):
                    i = 0
                    n = len(s)
                    while i < n:
                        if s.startswith("/-", i):
                            in_block += 1
                            i += 2
                        elif s.startswith("-/", i):
                            in_block -= 1
                            i += 2
                            if in_block == 0:
                                s = s[i:].lstrip()
                                break
                        else:
                            i += 1
                    if in_block or not s or s.startswith("--"):
                        continue
                if s.startswith(("import ", "public ", "meta ", "private ", "prelude", "module")):
                    m = IMPORT.match(line)
                    if m:
                        for tok in m.group(1).split():
                            if tok.partition(".")[0] in _LOCAL_DIRS_SET:
                                res.append(tok)
                    continue
                break
    except OSError:
        pass
    return res


def _imports(mod, memo={}):
    if mod not in memo:
        memo[mod] = _read_header_imports(path_of(mod))
    return memo[mod]


def _prefetch_imports(mods):
    """Populate `_imports`'s memo for the transitive local import closure of `mods` in parallel."""
    memo = _imports.__defaults__[0]
    seen = set(mods)
    frontier = list(dict.fromkeys(mods))
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as ex:
        while frontier:
            todo = [m for m in frontier if m not in memo]
            if todo:
                for m, imps in zip(todo, ex.map(lambda x: _read_header_imports(path_of(x)), todo)):
                    memo[m] = imps
            next_frontier = []
            for m in frontier:
                for imp in memo.get(m, ()):
                    if imp not in seen:
                        seen.add(imp)
                        next_frontier.append(imp)
            frontier = next_frontier


def _perennial_dir():
    """Perennial's checkout as Lake resolves it: the `perennial` entry of the manifest Lake reads
    (`--packages=FILE` in `$LAKE_OPTS`, as `etc/tcb-report.py` passes it to Lake, else
    `lake-manifest.json`), its `dir` for a `path` dependency, else `<packagesDir>/perennial`."""
    manifest = os.path.join(ROOT, "lake-manifest.json")
    opts = shlex.split(os.environ.get("LAKE_OPTS", ""))
    for i, o in enumerate(opts):
        if o.startswith("--packages="):
            manifest = o.split("=", 1)[1]
        elif o == "--packages" and i + 1 < len(opts):
            manifest = opts[i + 1]
    manifest = os.path.join(ROOT, manifest)
    try:
        with open(manifest, encoding="utf-8") as f:
            man = json.load(f)
    except (OSError, ValueError):
        man = {}
    pkgs_dir = os.path.join(ROOT, man.get("packagesDir", os.path.join(".lake", "packages")))
    for p in man.get("packages", []):
        if p.get("name") == "perennial" and p.get("type") == "path" and p.get("dir"):
            return os.path.join(ROOT, p["dir"])
    return os.path.join(pkgs_dir, "perennial")


PERENNIAL = _perennial_dir()


_SHADOWS_MEMO = {}


def shadows_perennial(mod):
    """Whether `mod` is this repository's translation `Code.<pkg>` of a package Perennial
    translates too (`Perennial.Code.<pkg>`): the two declare the same names, so no environment
    can hold both."""
    if not mod.startswith("Code."):
        return False
    res = _SHADOWS_MEMO.get(mod)
    if res is None:
        res = _SHADOWS_MEMO[mod] = os.path.exists(
            os.path.join(PERENNIAL, "Perennial", *mod.split(".")) + ".lean")
    return res


# (net-swap, etcd-dist D2, 2026-11-22) the part `Net/`'s `net` is also the main tree's: its modules
# (the translation's and `Net/{Spec,Proof}/net/`'s, not `net/http`, `net/rpc`, `net/textproto` nor the
# part's `Init` over its own initializer copies) do not make a module one of the part's.
def shared_net(m):
    if m in ("Net.Code.net", "Net.TrustedCode.net", "Net.GeneratedProof.net", "Net.ManualProof.net"):
        return True
    # (2026-11-23) `Net/Statement/`: the distributed statements' vocabulary, over Perennial and the net
    # extension only (no copy of the main tree's modules): putget's distributed theorem imports it
    if m.startswith("Net.Statement."):
        return True
    # (#24 J3, 2026-11-23) models.lab's codec helpers (`models_lab.jsoncodec`, the part's translation,
    # `models.lab=Net`) are the main tree's too: membership's generated JSON methods call them (not the
    # part's `Init` over its own initializer copies: the main tree has its own, `Proof/models_lab/`)
    for d in ("Net.Code.models_lab.", "Net.GeneratedProof.models_lab.", "Net.Spec.models_lab.",
              "Net.Proof.models_lab."):
        if m.startswith(d):
            return not m.endswith(".Init")
    for d in ("Net.Spec.net.", "Net.Proof.net."):
        if m.startswith(d):
            rest = m[len(d):]
            return not rest.startswith(("http", "rpc", "textproto")) and rest != "Init"
    return False


_PARTS_REACHED_MEMO = {}


def _parts_reached_set(mod, visiting):
    res = _PARTS_REACHED_MEMO.get(mod)
    if res is not None:
        return res
    r = set()
    top = mod.partition(".")[0]
    if top in _PART_ROOTS_SET and not shared_net(mod):
        r.add(top)
        # (etcd-safe-main, 2026-11-24) the part's own `net/http`, `net/textproto`, `net/rpc`
        # declare the main tree's names: a root reaching the part only through other modules
        # (the dist client's `lib/remote`) and the main tree's `net/http` runs apart from them
        if _NET_PART_RE.match(mod):
            r.add("Net.net")
    if shadows_perennial(mod):
        r.add(mod)
    visiting.add(mod)
    for imp in _imports(mod):
        if imp not in visiting:
            r |= _parts_reached_set(imp, visiting)
    visiting.remove(mod)
    res = frozenset(r)
    _PARTS_REACHED_MEMO[mod] = res
    return res


def parts_reached(mod):
    """The part roots whose modules `mod` imports, transitively, and the local translations it
    imports that shadow Perennial's (`shadows_perennial`)."""
    return tuple(sorted(_parts_reached_set(mod, set())))


def lean_runs():
    """The root modules in the groups `etc/tcb-report.lean` imports together."""
    mods = root_modules()
    _prefetch_imports(mods)
    runs = {}
    for m in mods:
        runs.setdefault(parts_reached(m), []).append(m)
    return [runs[k] for k in sorted(runs)]


def lean_args():
    """`etc/tcb-report.lean`'s options: which modules are this repository's."""
    return [f"--part={r}" for r in PART_ROOTS]


def local_roots():
    """The module roots of this repository's Lake libraries (`lakefile.toml`'s `lean_lib`
    globs, `Code.+` giving `Code`): its modules, as against its dependencies' (Lean, Std,
    Mathlib, Iris, Perennial)."""
    import tomllib
    with open(os.path.join(ROOT, "lakefile.toml"), "rb") as f:
        libs = tomllib.load(f).get("lean_lib", [])
    return sorted({g.split(".")[0] for lib in libs
                   for g in lib.get("globs", lib.get("roots", [lib["name"]]))})


# Collection files outside `etc/tcb-collections/` whose criterion names `watch_args` adds (set by
# `etc/tcb-report.py --collection`).
EXTRA_COLLECTIONS = []


def watch_args():
    """`etc/tcb-report.lean`'s criterion options: `--require=NAME` and `--mention=NAME` for the
    `require NAME` and `nomention NAME` lines of every collection (`etc/tcb-collections/*.txt` and
    `EXTRA_COLLECTIONS`), so that one run serves every collection."""
    d = os.path.join(ROOT, "etc", "tcb-collections")
    files = [os.path.join(d, f) for f in sorted(os.listdir(d)) if f.endswith(".txt")] \
        if os.path.isdir(d) else []
    req, men = set(), set()
    for path in files + list(EXTRA_COLLECTIONS):
        with open(path, encoding="utf-8") as f:
            for line in f:
                kind, _, rest = line.strip().partition(" ")
                if kind == "require" and rest.strip():
                    req.add(rest.strip())
                elif kind == "nomention" and rest.strip():
                    men.add(rest.strip())
    return [f"--require={x}" for x in sorted(req)] + [f"--mention={x}" for x in sorted(men)]


def tcb_args():
    """`etc/tcb-report.lean`'s own options: `lean_args()`, this repository's module roots
    (`--local=ROOT`), the modules its trusted `opaque`s are counted in and walked through, and
    the collections' criterion names (`watch_args`)."""
    return lean_args() + [f"--local={r}" for r in local_roots()] + watch_args()


def shown(path):
    """`path` relative to the working directory if it is below it, else absolute."""
    r = os.path.relpath(path)
    return os.path.abspath(path) if r.startswith("..") else r


def git_head():
    r = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT,
                       capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else "?"


_NATIVE_EXTERN_RE = re.compile(
    r"-- NATIVE_EXTERN_BEGIN\b.*?-- NATIVE_EXTERN_END", re.S
)
_NATIVE_EXTERN_STUB = (
    '@[extern "tcb_collect_const"]\n'
    'opaque cCollectConst (type : @& Expr) (val? : @& Option Expr)\n'
    '    (checkProj : Bool) (clsName : @& Name) (projIdx : @& Nat) :\n'
    '    Array Name × Bool × Nat\n'
    '@[extern "tcb_expr_used_consts"]\n'
    'opaque cExprUsedConsts (e : @& Expr) : Array Name'
)


def lean_script(script, env=None):
    """The command that runs the Lean script `script` (`etc/<name>.lean`, a `main` importing
    only Lean's own modules) under `lake env`: a native build of it, else `lean --run script`.
    The same program either way (the compiler's IR, compiled to C instead of interpreted; the
    script's own interpreted loops were half of etc/tcb-report.lean's largest run: 392s
    interpreted, 208s native, the same JSON, 2026-11-17). The build is kept in
    `.lake/lean-scripts/`, named by a SHA-256 of the script's text and the toolchain
    (`lean --version`, `lean --print-prefix`), and made once (`lean -c`, then `leanc` against
    the toolchain's shared library: a few seconds); a failed build falls back to `lean --run`.
    `$LEAN_SCRIPTS_NATIVE=0` always runs `lean --run`."""
    if os.environ.get("LEAN_SCRIPTS_NATIVE", "1") == "0":
        return ["lean", "--run", script]
    env = env or dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep
                      + os.environ.get("PATH", ""))
    src = os.path.join(ROOT, script)
    stem = os.path.splitext(os.path.basename(script))[0]
    walk_c = os.path.join(os.path.dirname(src), f"{stem}-walk.c")
    extra_c = [walk_c] if os.path.exists(walk_c) else []

    def out(*cmd, use_lake=False, cwd=ROOT):
        full = lake("env", *cmd) if use_lake else list(cmd)
        r = subprocess.run(full, cwd=cwd, env=env, capture_output=True, text=True, check=False)
        return r.returncode, r.stdout.strip(), r.stderr.strip()
    try:
        rc1, ver, _ = out("lean", "--version")
        rc2, prefix, _ = out("lean", "--print-prefix")
        if rc1 or rc2:
            rc1, ver, _ = out("lean", "--version", use_lake=True)
            rc2, prefix, _ = out("lean", "--print-prefix", use_lake=True)
        if rc1 or rc2:
            raise OSError("lean --version / --print-prefix failed")
        with open(src, "rb") as f:
            src_bytes = f.read()
        h = hashlib.sha256(src_bytes + b"\0" + ver.encode() + b"\0" + prefix.encode())
        for cf in extra_c:
            with open(cf, "rb") as f:
                h.update(b"\0" + f.read())
        key = h.hexdigest()
        d = os.path.join(ROOT, ".lake", "lean-scripts")
        exe = os.path.join(d, f"{stem}-{key[:16]}")
        if not os.path.exists(exe):
            os.makedirs(d, exist_ok=True)
            tmp = tempfile.mkdtemp(dir=d, prefix=".build-")
            try:
                c = os.path.join(tmp, "main.c")
                lean_in = src
                lean_cwd = ROOT
                if extra_c:
                    text = src_bytes.decode("utf-8")
                    patched, nsub = _NATIVE_EXTERN_RE.subn(_NATIVE_EXTERN_STUB, text, count=1)
                    if nsub == 1:
                        lean_in = os.path.join(tmp, "main.lean")
                        with open(lean_in, "w", encoding="utf-8") as f:
                            f.write(patched)
                        lean_cwd = tmp
                    else:
                        extra_c = []
                lean_bin = os.path.join(prefix, "bin", "lean")
                rc, _, err = out(lean_bin, "-c", c, lean_in, cwd=lean_cwd)
                if rc:
                    raise OSError(f"lean -c: {err[-500:]}")
                lib = os.path.join(prefix, "lib", "lean")
                r = subprocess.run([os.path.join(prefix, "bin", "leanc"), "-O3", "-o",
                                    os.path.join(tmp, "exe"), c, *extra_c, f"-L{lib}",
                                    "-lleanshared", f"-Wl,-rpath,{lib}"],
                                   cwd=ROOT, env=env, capture_output=True, text=True, check=False)
                if r.returncode:
                    raise OSError(f"leanc: {r.stderr.strip()[-500:]}")
                os.replace(os.path.join(tmp, "exe"), exe)
            finally:
                shutil.rmtree(tmp, ignore_errors=True)
        return [exe]
    except OSError as e:
        print(f"{script}: no native build ({e}); running `lean --run`", file=sys.stderr)
        return ["lean", "--run", script]


def lake(*args):
    """The `lake` command line, with `$LAKE_OPTS`."""
    return ["lake", *os.environ.get("LAKE_OPTS", "").split(), *args]


def check_built(prog, env):
    """Exit unless the build of every root module is up to date.  Nothing here builds:
    `lake build --no-build` only checks, and `etc/tcb-report.lean` reads the `.olean`s
    as they are, so on a stale build it would report on the proofs as last built."""
    r = subprocess.run(lake("build", "--no-build", *root_modules()), cwd=ROOT, env=env,
                       capture_output=True, text=True, check=False)
    if r.returncode == 0:
        return
    out = r.stdout + r.stderr
    tail = out.split("Some required targets logged failures:\n")[-1]
    stale = re.findall(r"^- (\S+)$", tail, re.M)
    if r.returncode == 3 and stale:
        more = f", and {len(stale) - 5} more" if len(stale) > 5 else ""
        sys.exit(f"{prog}: the build is not up to date ({', '.join(stale[:5])}{more} "
                 "and what imports them); run `lake build` (or `etc/timed-build.py`), "
                 "then rerun")
    sys.exit(f"{prog}: `{' '.join(lake('build', '--no-build'))} <root modules>` failed "
             f"(exit {r.returncode}):\n" + "\n".join(out.splitlines()[-20:]))


# The refusal gate for baseline writers (etcd-grove#91, 2026-12-16): a `--check --update` of
# `etc/tcb-report.py` (the trust base, a collection) or `etc/pin-check.py` writes a baseline only
# from data computed on the build as it is now, and only when that build is complete and up to
# date. On 2026-12-16 `lake build` died mid-way (EMFILE) and `tcb-report.py --reuse --collection
# ... --check --update` rewrote the collections from a `.lake/tcb.json` of an earlier build: `--reuse`
# skipped `check_built`, and nothing tied the JSON to the build it was computed on.
BUILD_LIB = os.path.join(ROOT, ".lake", "build", "lib", "lean")
BUILD_ARTIFACTS = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir")


def build_fingerprint(lib=None, manifest=None):
    """A fingerprint of the build as it is now: every compiled module's artifacts under `lib`
    (`.lake/build/lib/lean`, every lean_lib of the lakefile, the parts' too) by path, size, inode
    and mtime -- a module recompiled, restored from Lake's artifact cache (a new file or link) or
    removed changes it -- and `lake-manifest.json` (the packages' builds are fixed by their pins).
    Cheap (stats only, no hashing)."""
    lib = lib or BUILD_LIB
    h = hashlib.sha256()
    try:
        with open(manifest or os.path.join(ROOT, "lake-manifest.json"), "rb") as f:
            h.update(f.read())
    except OSError:
        h.update(b"no manifest")
    entries, stack, n = [], [lib], len(lib) + 1
    while stack:
        d = stack.pop()
        try:
            it = os.scandir(d)
        except (FileNotFoundError, NotADirectoryError):
            continue
        with it:
            for e in it:
                if e.is_dir(follow_symlinks=False):
                    stack.append(e.path)
                elif e.name.endswith(BUILD_ARTIFACTS):
                    try:
                        st = e.stat(follow_symlinks=False)
                    except FileNotFoundError:
                        continue
                    entries.append(f"{e.path[n:]}\0{st.st_size}\0{st.st_ino}\0{st.st_mtime_ns}")
    entries.sort()
    h.update(f"{len(entries)}\n".encode())
    h.update("\n".join(entries).encode())
    return h.hexdigest()[:32]


_BUILT_FP = None  # the fingerprint of the build `check_built_once` found up to date, this process


def check_built_once(prog, env):
    """`check_built`, once per process while the build does not change (its fingerprint)."""
    global _BUILT_FP
    fp = build_fingerprint()
    if fp != _BUILT_FP:
        check_built(prog, env)
        _BUILT_FP = fp


def json_meta(path):
    """The `meta` line of a `.lake/tcb.json`, or None."""
    try:
        with open(path, encoding="utf-8") as f:
            o = json.loads(f.readline() or "null")
    except (OSError, ValueError):
        return None
    return o if isinstance(o, dict) and o.get("t") == "meta" else None


def check_update(prog, json_path, env=None, what="a baseline"):
    """Exit, writing nothing, unless `what` may be written from `json_path` (`etc/tcb-report.py`'s
    output): the build of every root module is complete and up to date (`check_built`), and
    `json_path` was computed on this very build (its meta line's `build` is `build_fingerprint()`,
    taken after `check_built` and unchanged through the run), of every current root module."""
    if env is None:
        env = dict(os.environ)
        env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    check_built_once(prog, env)
    meta = json_meta(json_path)
    rerun = (f"rerun `etc/tcb-report.py` without --reuse after a complete `lake build`, "
             f"then the update")
    if meta is None:
        sys.exit(f"{prog}: refusing to write {what}: {shown(json_path)} has no meta line; {rerun}")
    want = root_modules()
    if meta.get("modules") != want:
        missing = sorted(set(want) - set(meta.get("modules") or ()))
        sys.exit(f"{prog}: refusing to write {what}: {shown(json_path)} is not of every current root "
                 f"module ({len(missing)} missing: {', '.join(missing[:5])}); {rerun}")
    if meta.get("build") != build_fingerprint():
        why = ("the build changed while it was computed" if meta.get("build") == "changed"
               else "it was computed on another build than the current one" if meta.get("build")
               else "it records no build fingerprint (an older etc/proof_roots.py)")
        sys.exit(f"{prog}: refusing to write {what}: {shown(json_path)}: {why}; {rerun}")


def _avail_mem_bytes():
    """Available memory for sizing parallel `tcb-report.lean` lanes: min of `/proc/meminfo`'s
    `MemAvailable` and cgroup v2 `memory.max` (if bounded)."""
    avail = None
    try:
        with open("/proc/meminfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    avail = int(line.split()[1]) * 1024
                    break
    except (OSError, ValueError):
        pass
    for cg in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
        try:
            with open(cg, encoding="utf-8") as f:
                val = f.read().strip()
            if val.isdigit():
                lim = int(val)
                if 0 < lim < (1 << 50):
                    avail = lim if avail is None else min(avail, lim)
                    break
        except (OSError, ValueError):
            pass
    return avail


def _tcb_default_jobs():
    """Default parallel lanes for `etc/tcb-report.lean` when `$TCB_JOBS` is unset: 2 on small
    machines (largest group ~20 GiB + 1 small group ~6 GiB), scaling up to 6 when plenty of
    memory and cores are available."""
    avail = _avail_mem_bytes()
    cpus = os.cpu_count() or 4
    if avail is None:
        return 2
    # Reserve 22 GiB for the largest group + 6 GiB per extra concurrent small group.
    by_mem = 1 + max(1, (avail - (22 << 30)) // (6 << 30))
    by_cpu = max(2, cpus // 4)
    return max(2, min(6, by_mem, by_cpu))


def run_groups(fn, groups, size=len, default_jobs=2):
    """`[fn(g) for g in groups]`, computed in parallel lanes: the groups' Lean runs are
    independent (each imports its own modules and reads only the `.olean`s), so the result is
    the same as one after another. `$TCB_JOBS` lanes (default `default_jobs`), the largest group
    first."""
    jobs = max(1, int(os.environ.get("TCB_JOBS") or default_jobs))
    order = sorted(range(len(groups)), key=lambda i: -size(groups[i]))
    out = [None] * len(groups)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = {ex.submit(fn, groups[i]): i for i in order}
        for f in concurrent.futures.as_completed(futs):
            out[futs[f]] = f.result()
    return out


TCB_CACHE_VERSION = "tcb-report-cache 3"  # 3: the closure from the .ileans
TCB_CACHE_SCRIPTS = ("tcb-report.lean", "tcb-report-walk.c", "proof_roots.py", "goose.py", "lean_cache.py")
TCB_CACHE_MAX_BYTES = 40 << 30  # the largest group's entry is 560 MB
TCB_GROUP_LINE = b'{"t":"group"}\n'


def _lake_env(env):
    """Capture `lake env`'s environment once so each group runs `script` directly instead of
    invoking `lake` per group."""
    r = subprocess.run(
        lake("env", sys.executable, "-c",
             "import json, os; print(json.dumps(dict(os.environ)))"),
        cwd=ROOT, env=env, capture_output=True, text=True, check=False,
    )
    if r.returncode == 0 and r.stdout.strip():
        try:
            return json.loads(r.stdout)
        except ValueError:
            pass
    return None


def _complete(body):
    """Whether `body` is one whole run's output of `etc/tcb-report.lean`: its `group` line first
    and only, every line ended, no NUL. A run whose output another process truncated (an empty
    body was cached on the VM, 2026-12-06: every root of its 150 modules missing) is not."""
    return (body.startswith(TCB_GROUP_LINE) and body.endswith(b"\n")
            and body.count(TCB_GROUP_LINE) == 1 and b"\0" not in body)


def run(json_path, prog):
    """Run `etc/tcb-report.lean` on every root module into `json_path` (replaced only
    when every run succeeds), if their build is up to date.  The groups' runs are
    independent: they run in parallel (`run_groups`), each into its own file, concatenated
    in the groups' order, so the JSON is the same as run one after another."""
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    # Overlap read-only `lean_runs()` and `lean_script()` with `check_built` (`lake build --no-build`).
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as prep:
        fut_runs = prep.submit(lean_runs)
        fut_script = prep.submit(lean_script, "etc/tcb-report.lean", env)
        check_built(prog, env)
        runs = fut_runs.result()
        script = fut_script.result()
    # the build the JSON is computed on (`check_update`: a baseline is written only from a JSON of
    # the current build); "changed" if a build ran under this run
    global _BUILT_FP
    build_fp = _BUILT_FP = build_fingerprint()
    # this process's own temporary files (two runs in one worktree, as `etc/gates.sh`'s collection
    # and errorf-wrap checks after a failed trust-base check, truncated and removed each other's,
    # 2026-12-06); each group's output is read back through the file object its run wrote, so a
    # file removed under it (`vm-build.sh`'s rsync --delete of `.lake/`) still reads whole
    tmp = f"{json_path}.tmp.{os.getpid()}"
    outs = [f"{tmp}.{i}" for i in range(len(runs))]
    files = [None] * len(runs)
    tcb_a = tcb_args()
    run_env = _lake_env(env)

    # a group's output from the cache (etc/lean_cache.py: keyed by everything the run can read,
    # its whole import closure's `.olean`s with their proofs, `.olean.private`, among it), when
    # the cache is on (`$TCB_CACHE` a directory; `etc/gates.sh` sets it, nothing else does)
    cache_dir = os.environ.get("TCB_CACHE") or None
    ctx, keys, hits = None, [None] * len(runs), 0
    if cache_dir:
        import lean_cache
        try:
            lp = run_env.get("LEAN_PATH") if run_env is not None else None
            ctx = lean_cache.KeyContext(env, TCB_CACHE_VERSION, TCB_CACHE_SCRIPTS, ("TCB_",),
                                        os.path.join(ROOT, ".lake", "tcb-report-hashes.json"),
                                        lean_path=lp)
            keys = [k for k, _ in ctx.keys([([*tcb_a, *mods], mods) for mods in runs])]
        except lean_cache.NoCache as e:
            print(f"{prog}: not using the cache: {e}", file=sys.stderr)
            ctx = None

    def one(i):
        if ctx is not None:
            body = lean_cache.cache_get(cache_dir, keys[i], "tcb-report")
            if body is not None and not _complete(body):
                print(f"{prog}: ignoring an incomplete cache entry {keys[i]}", file=sys.stderr)
                body = None
            if body is not None:
                files[i] = f = open(outs[i], "w+b")
                f.write(body)
                return "hit"
        t0 = time.monotonic()
        files[i] = f = open(outs[i], "w+b")
        cmd = [*script, *tcb_a, *runs[i]] if run_env is not None else lake("env", *script, *tcb_a, *runs[i])
        rc = subprocess.run(
            cmd,
            cwd=ROOT, stdout=f, env=run_env if run_env is not None else env, check=False,
        ).returncode
        print(f"{prog}: Lean run of {len(runs[i])} root modules ({runs[i][0]}, ...): "
              f"{time.monotonic() - t0:.0f}s", file=sys.stderr)
        if rc == 0:
            f.seek(0)
            body = f.read()
            if not _complete(body):
                print(f"{prog}: the output of etc/tcb-report.lean {' '.join(runs[i])} is "
                      f"incomplete ({len(body)} bytes)", file=sys.stderr)
                return "incomplete"
            if ctx is not None:
                try:
                    same = ctx.key([*tcb_a, *runs[i]], runs[i])[0] == keys[i]
                except lean_cache.NoCache:
                    same = False
                if same:  # nothing rebuilt during the run
                    lean_cache.cache_put(cache_dir, keys[i], body, {
                        "modules": len(runs[i]), "head": git_head(), "root": ROOT}, "tcb-report")
        return rc

    try:
        codes = run_groups(one, list(range(len(runs))), size=lambda i: len(runs[i]),
                           default_jobs=_tcb_default_jobs())
        hits = codes.count("hit")
        codes = [0 if c == "hit" else c for c in codes]
        if ctx is not None:
            ctx.hasher.save()
            lean_cache.prune(cache_dir, TCB_CACHE_MAX_BYTES)
            print(f"{prog}: {hits} of {len(runs)} Lean runs from the cache", file=sys.stderr)
        for mods, rc in zip(runs, codes):
            if rc != 0:
                sys.exit(f"{prog}: etc/tcb-report.lean {' '.join(mods)} failed (exit {rc})")
        with open(tmp, "wb") as f:
            if build_fingerprint() != build_fp:
                build_fp = "changed"
            meta = {"t": "meta", "modules": sorted(m for r in runs for m in r), "head": git_head(),
                    "watch": watch_args(), "build": build_fp}
            f.write(json.dumps(meta).encode() + b"\n")
            for g in files:
                g.seek(0)
                while True:
                    b = g.read(1 << 24)
                    if not b:
                        break
                    f.write(b)
        keep_prev(json_path)
        os.replace(tmp, json_path)
    finally:
        for g in files:
            if g is not None:
                g.close()
        for o in outs + [tmp]:
            try:
                os.remove(o)
            except FileNotFoundError:
                pass


def prev_path(json_path):
    """Where `run` keeps the previous JSON's fingerprint lines (`keep_prev`)."""
    base, ext = os.path.splitext(json_path)
    return f"{base}.prev{ext}"


PREV_KINDS = (b'{"t":"meta"', TCB_GROUP_LINE.rstrip(b"\n"), b'{"t":"axiom"', b'{"t":"dh"')


def keep_prev(json_path):
    """Copy the `meta`, `group`, `axiom` and `dh` lines of `json_path`, if it exists, to
    `prev_path(json_path)`: what the deep fingerprints are made of, a few percent of the file."""
    if not os.path.exists(json_path):
        return
    tmp = f"{prev_path(json_path)}.tmp.{os.getpid()}"
    with open(json_path, "rb") as f, open(tmp, "wb") as g:
        for line in f:
            if line.startswith(PREV_KINDS):
                g.write(line)
    os.replace(tmp, prev_path(json_path))


def _names(objs):
    """`objs` with each root's `axioms`, `defs` and `opaques` by name: `etc/tcb-report.lean` writes
    them as the indices (`i`) of its run's axiom, def and opaque lines (each run starting with a `group` line)."""
    out, group = [], []

    def flush():
        if not group:
            return
        ax, df, oq, dh = {}, {}, {}, {}
        for o in group:
            t = o["t"]
            if t == "axiom":
                ax[o.pop("i", None)] = o["name"]
            elif t == "def":
                df[o.pop("i", None)] = o["name"]
            elif t == "opaque":
                oq[o.pop("i", None)] = o["name"]
            elif t == "dh":
                dh[o.pop("i", None)] = o["name"]
        ax_get = ax.__getitem__
        df_get = df.__getitem__
        oq_get = oq.__getitem__
        dh_get = dh.__getitem__
        for o in group:
            t = o["t"]
            if t == "root":
                xs = o["axioms"]
                if xs and type(xs[0]) is int:
                    o["axioms"] = list(map(ax_get, xs))
                xs = o["defs"]
                if xs and type(xs[0]) is int:
                    o["defs"] = list(map(df_get, xs)) if df else []
                xs = o.get("opaques")
                if xs:
                    if type(xs[0]) is int:
                        o["opaques"] = list(map(oq_get, xs))
                else:
                    o["opaques"] = []
            elif t == "dh":
                xs = o["d"]
                if xs:
                    o["d"] = list(map(dh_get, xs))
            out.append(o)
        group.clear()
    for o in objs:
        t = o["t"]
        if t == "group":
            flush()
        elif t == "meta":
            out.append(o)
        else:
            group.append(o)
    flush()
    return out


def load(json_path, prog, reuse, skip_types=()):
    """The objects of `json_path`, after (re)computing it unless `reuse` and it is of the
    current root modules."""
    if not (reuse and os.path.exists(json_path)):
        run(json_path, prog)
    loads = json.loads
    skip_prefixes = tuple(f'{{"t":"{t}"' for t in skip_types)
    with open(json_path, encoding="utf-8") as f:
        if skip_prefixes:
            objs = [loads(line) for line in f if line.strip() and not line.startswith(skip_prefixes)]
        else:
            objs = [loads(line) for line in f if line.strip()]
    meta = objs[0] if objs and objs[0]["t"] == "meta" else None
    objs = _names(objs)
    want = root_modules()
    if meta is None:
        sys.exit(f"{prog}: {shown(json_path)} is empty or of an older etc/tcb-report.py "
                 "(no meta line); rerun without --reuse")
    if meta["modules"] != want:
        missing = sorted(set(want) - set(meta["modules"]))
        extra = sorted(set(meta["modules"]) - set(want))
        sys.exit(f"{prog}: {shown(json_path)} is not of the current root modules"
                 + (f" (missing {', '.join(missing)})" if missing else "")
                 + (f" (no longer roots: {', '.join(extra)})" if extra else "")
                 + "; rerun without --reuse")
    unwatched = sorted(set(watch_args()) - set(meta.get("watch", [])))
    if unwatched:
        sys.exit(f"{prog}: {shown(json_path)} was computed without the collections' criterion "
                 f"names {' '.join(unwatched)}; rerun without --reuse")
    if meta["head"] != git_head():
        print(f"{prog}: note: {shown(json_path)} was computed at {meta['head']}, "
              f"HEAD is {git_head()}", file=sys.stderr)
    return objs[1:]

#!/usr/bin/env python3
"""What etcd's `main` runs at package initialization and the model does not: `etc/omitted-inits.txt`.

  etc/omitted-inits.py            print the differences between the list and the comparison below
  etc/omitted-inits.py --check    the same, exit 1 if there is one, or a line has no class or reason
  etc/omitted-inits.py --update   rewrite the list: drop the lines that no longer hold, add the missing ones with
                                  class and reason `TODO`; class and reason of the others are kept

The list is trusted input for a reader: whatever is left out runs in the real binary and not in the
model. One line per item, ` | ` between the columns:

  class | kind | package | item | source | since | reason

Everything but `class` and `reason`, which are written by hand, is computed and checked:

  kind    `package`     a package of the deployed program's Go import closure (examples/etcd/dist/server, which imports
                        etcdmain; `go list -deps` in examples/, etc/goose.py's BUILD_TAGS and Go toolchain, CGO_ENABLED=0,
                        examples/go.mod's pins) that is not in the import closure of the
                        translation's `PkgInfo` (`pkgImportedPkgs`): the model runs none of its initializer
          `skip`        a variable with an initializer that is a goose `[[skip]]`
          `trusted`     an `init` function or a variable's initializer replaced by a hand-written model
                        (`trusted`, `TrustedCode/`)
          `names-only`  a variable or `init` function whose initializer the translation leaves unspecified (an `opaque`)
          `unaccounted` a variable or `init` function found in none of these and not in the translation
          The last four are listed for the packages that the start-up work added: those in the model's closure of
          etcdmain and not in that of the deployment's earlier main (examples/etcd/dist/server's imports but etcdmain and
          embed, what it was before it imported etcdmain). embed is excluded with etcdmain because it is etcdmain's
          start-up library: the program reached it only through etcdmain until it imported it directly too, for its
          default discovery timeouts (2026-12-28), and that import adds no package to what runs. What the earlier main's packages leave out is recorded in their
          Code/**/*.toml and in etc/tcb-baseline.txt.
  source  file:line at the pin; for a package, of the first thing it runs, with their number (`_` not counted)
  since   `new`: the package is not in the Go closure of the earlier main; `old`: it is, and was left out there too

  class   `goose`  Goose or the framework does not translate or model it
          `large`  it needs a large untranslated dependency (the reason says how large)
          `empty`  nothing is left out: the package has no initialized variable (but `var _`) and no `init`
          `model`  replaced by its model: the only code that imports the package is code our program does not contain, because a Go model
                   of ours stands in for it. The reason ends in `model: models/<dir>`. Checked: the directory holds Go code, and every Go
                   importer in the closure is the modelled package, a package below it, or itself on this list
          `importer`  it goes with a package on this list: the reason ends in `importer: <package>`. Checked: that package is listed with
                   class `large`, and every Go importer in the closure is on this list. When the importer's line goes, this one must too
          `runtime`  its variables are copies of values that the Go runtime sets before any initializer runs, which the model has not
          `before-main`  accepted for today's programs only: the reason ends in `before-main: B<n>`, an entry of the plan's section "Before
                   a top-level theorem runs etcd's main"
          `OTHER`  any other reason: not one of those that were accepted for leaving code out
          `temporary`  not accepted: to be translated. The reason says what is missing and ends in `tracked: T<n>`, an entry
                   of notes/real-startup-plan.md's section "Temporary omissions". Listed at the end, under a heading
"""
import json, os, re, subprocess, sys, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "etc"))
os.chdir(ROOT)
import goose  # noqa: E402

LIST = "etc/omitted-inits.txt"
MAIN = "go.etcd.io/etcd/server/v3/etcdmain"
START_UP = (MAIN, "go.etcd.io/etcd/server/v3/embed")  # the program's imports that the start-up work added (docstring, `kind`)
OLD_MAIN = "github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
CLASSES = ("goose", "large", "empty", "model", "importer", "runtime", "before-main", "OTHER", "temporary")
PLAN = "notes/real-startup-plan.md"
MODELS = {"grpc": "google.golang.org/grpc"}  # a directory of models/ whose name is not the import path
# the main tree's translations, Perennial's, and `net`'s, which goose.py's `net=Net` puts in Net/ (the first that has a package)
CODE = ["Code", ".lake/packages/perennial/Perennial/Code", "Net/Code"]


ENV = dict(os.environ, GOTOOLCHAIN=goose.GO_TOOLCHAIN, CGO_ENABLED="0", GOWORK="off", GOFLAGS="", GOOS="linux", GOARCH="amd64")


def go_deps(cwd, pkg):
    """import path -> `go list` entry, for the import closure of `pkg`."""
    return go_deps_many(cwd, [pkg])


def go_deps_many(cwd, pkgs):
    """import path -> `go list` entry, for the import closure of `pkgs`."""
    r = subprocess.run(["go", "list", "-deps", "-tags", ",".join(goose.BUILD_TAGS),
                        "-json=ImportPath,Dir,GoFiles,Imports,ImportMap", *pkgs], cwd=cwd, env=ENV, capture_output=True, text=True)
    if r.returncode:
        sys.exit("omitted-inits: go list: " + r.stderr[-1500:])
    dec, s, i, res = json.JSONDecoder(), r.stdout, 0, {}
    while s[i:].strip():
        while s[i].isspace():
            i += 1
        x, i = dec.raw_decode(s, i)
        res[x["ImportPath"]] = x
    return res


def lean_name(p):
    return re.sub(r"[.\-]", "_", p).replace("/", ".")


def model_imports():
    """Lean package name -> (its translation's file, the packages its `PkgInfo` says it imports)."""
    res = {}
    for root in CODE:
        for d, _, fs in os.walk(root):
            for f in fs:
                if f.endswith(".lean"):
                    s = open(os.path.join(d, f)).read()
                    m = re.search(r"instance info' : PkgInfo pkg_id\.(\S+) where\s*pkgImportedPkgs := \[(.*?)\]", s, re.S)
                    if m:
                        un = lambda x: re.sub("[«»]", "", x.strip())
                        res.setdefault(un(m[1]), (os.path.join(d, f), [un(x)[len("pkg_id."):] for x in m[2].split(",") if x.strip()]))
    return res


def closure(imp, p):
    seen, todo = set(), [p]
    while todo:
        q = todo.pop()
        if q not in seen:
            if q not in imp:
                sys.exit(f"omitted-inits: no translation of {q}")
            seen.add(q)
            todo += imp[q][1]
    return seen


def runs(deps):
    """package -> what Go runs at its initialization (etc/omitted-inits.go)."""
    inp = "".join(f"{p}\t{x['Dir']}\t{' '.join(x.get('GoFiles') or [])}\n" for p, x in deps.items())
    r = subprocess.run(["go", "run", "etc/omitted-inits.go"], input=inp, env=ENV, capture_output=True, text=True)
    if r.returncode:
        sys.exit("omitted-inits: " + r.stderr[-1500:])
    return json.loads(r.stdout)


def compute():
    """(kind, package, item) -> (source, since), and package -> the packages of the closure that import it"""
    # The deployed program (examples/etcd/dist/server) imports etcdmain since the member's choice between our start and etcd's
    # `main` (plan piece J, 2026-12-28): its Go closure, at examples/go.mod's pins, is what runs. The earlier main is that program
    # without etcdmain and embed (START_UP): its other imports, in Go and in the model.
    deps = go_deps("examples", OLD_MAIN)
    importers = {}
    for p, x in deps.items():
        for q in x.get("Imports") or []:
            importers.setdefault((x.get("ImportMap") or {}).get(q, q), set()).add(p)
    rest = [q for q in deps[OLD_MAIN].get("Imports") or [] if q not in START_UP]
    old = {OLD_MAIN} | set(go_deps_many("examples", rest))
    imp = model_imports()
    model = closure(imp, lean_name(OLD_MAIN))
    old_model = {lean_name(OLD_MAIN)}.union(*(closure(imp, q) for q in imp[lean_name(OLD_MAIN)][1] if q not in map(lean_name, START_UP)))
    items, res = runs(deps), {}
    for p in deps:
        its = [i for i in items[p] if i["name"] != "_"]
        since = "old" if p in old else "new"
        k = lean_name(p)
        if k not in model:
            src = "-" if not its else f"{its[0]['file']}:{its[0]['line']}" + (f" (1 of {len(its)})" if len(its) > 1 else "")
            res["package", p, "*"] = (src, since)
            continue
        if k in old_model:
            continue
        lean = imp[k][0]
        text = open(lean).read()
        cfg = lean[:-len(".lean")] + ".toml"
        cfg = tomllib.load(open(cfg, "rb")) if os.path.exists(cfg) else {}
        skips = {n for s in cfg.get("skip", []) for n in s["names"]}
        trusted = set(cfg.get("trusted", []))
        opaque = {re.sub("[«»]", "", x) for x in re.findall(r"^\s*(?:opaque|axiom) (init\.«?\d+»?|\S+\.init)(?=[\s.])", text, re.M)}
        run = text[text.index("def initialize' "):] if "def initialize' " in text else ""
        for i in its:
            n = i["name"]
            f = n if re.fullmatch(r"init\.\d+", n) else n + ".init"
            kind = "skip" if n in skips else "trusted" if f in trusted else "names-only" if f in opaque else None
            if kind is None:
                q = re.sub(r"\.(\d+)$", r".«\1»", n)
                if re.search(r"(?<![\w.«])(\w+\.)*«?" + re.escape(q) + r"»?(?![\w'])", run):
                    continue
                kind = "unaccounted"
            res[kind, p, n] = (f"{i['file']}:{i['line']}", since)
    return res, importers


HEADER = """\
# What etcd's `main` (go.etcd.io/etcd/server/v3/etcdmain, at etc/goose.py's pin) runs at package initialization and the
# model does not. Trusted: the proofs say nothing about this code, and nothing checks that leaving it out is
# unobservable. The columns, the classes and how each line is checked: etc/omitted-inits.py (`--check`).
# Accepted reasons: Goose cannot translate it (`goose`), it needs a large untranslated dependency (`large`), and, for the lines
# that name what the reason rests on, `model`, `importer`, `runtime` and `before-main` (coordinator-E, #102 8054344586); the last for
# today's programs only. `OTHER` marks a line with any other reason; `old` a package already left out of the deployment's
# earlier main (examples/etcd/dist/server). Being on this list is not an approval, of an `OTHER` line least of all.
# Coordinator-E approved the `temporary` lines and the two of github.com/spf13/cobra (#102, 8044798399).
# "Can call N lines": the lines of the functions of packages on this list that the initializer reaches by static calls
# (not through interfaces or stored function values), measured once at the pin, by hand, not checked by the script.
# class | kind | package | item | source | since | reason
"""
TEMPORARY = """
# Temporary: not accepted as omissions. Each is to be translated; the entry it names in notes/real-startup-plan.md, section
# "Temporary omissions", says what that needs.
"""


def tracked(why, tag=r"tracked: (T\d+)", section="Temporary omissions"):
    """Whether the reason ends in the number of an entry that the section of the plan has."""
    m = re.search(tag + "$", why)
    plan = open(PLAN).read().partition(section + "\n")[2].partition("\n## ")[0]
    return bool(m) and re.search(rf"^- \*\*{m[1]}\*\*", plan, re.M) is not None


def accepted(k, cl, why, have, importers):
    """What is wrong with a line of class `model`, `importer` or `before-main`, or None."""
    listed = {p for kind, p, _ in have if kind == "package"}
    if cl == "before-main":
        return None if tracked(why, r"before-main: (B\d+)", "Before a top-level theorem runs etcd's main") else \
            f"no `before-main: B<n>`, an entry of {PLAN}"
    if cl not in ("model", "importer"):
        return None
    m = re.search(cl + r": (\S+)$", why)
    if k[0] != "package" or not m:
        return f"a package's line whose reason ends in `{cl}: ...` expected"
    if cl == "importer":
        if have.get(("package", m[1], "*"), ("",) * 4)[2] != "large":
            return f"its importer {m[1]} is not on the list with class `large`"
        rest = importers.get(k[1], set()) - listed
    else:
        if not any(f.endswith(".go") for _, _, fs in os.walk(m[1]) for f in fs):
            return f"no Go code in {m[1]}"
        q = m[1].removeprefix("models/")
        q = MODELS.get(q, q)
        rest = {i for i in importers.get(k[1], set()) - listed if i != q and not i.startswith(q + "/")}
    return f"also imported by {', '.join(sorted(rest))}" if rest else None


def read_list():
    res = {}
    for n, l in enumerate(open(LIST) if os.path.exists(LIST) else [], 1):
        if l.strip() and not l.startswith("#"):
            c = [x.strip() for x in l.rstrip("\n").split(" | ", 6)]
            if len(c) != 7:
                sys.exit(f"{LIST}:{n}: seven columns expected")
            if (c[1], c[2], c[3]) in res:
                sys.exit(f"{LIST}:{n}: listed twice")
            res[c[1], c[2], c[3]] = (c[4], c[5], c[0], c[6])
    return res


def main():
    if sys.argv[1:] not in ([], ["--check"], ["--update"]):
        sys.exit(__doc__)
    (want, importers), have, bad = compute(), read_list(), []
    if sys.argv[1:] == ["--update"]:
        kinds = ["unaccounted", "names-only", "trusted", "skip", "package"]
        with open(LIST, "w") as f:
            f.write(HEADER)
            temp, head = lambda k: k in have and have[k][2] == "temporary", False
            for k in sorted(want, key=lambda k: (temp(k), kinds.index(k[0]), want[k][1] != "new", k[1])):
                cl, why = have[k][2:] if k in have else ("TODO", "TODO")
                if temp(k) and not head:
                    f.write(TEMPORARY)
                    head = True
                f.write(" | ".join([cl, *k, *want[k], why]) + "\n")
        have = read_list()
    for k in want.keys() - have.keys():
        bad.append(f"left out of the model and not listed: {' | '.join(k)}")
    for k in have.keys() - want.keys():
        bad.append(f"listed, but not left out of the model: {' | '.join(k)}")
    for k in want.keys() & have.keys():
        src, since, cl, why = have[k]
        if (src, since) != want[k]:
            bad.append(f"{' | '.join(k)}: listed as `{src} | {since}`, now `{' | '.join(want[k])}`")
        if cl not in CLASSES or why in ("", "TODO"):
            bad.append(f"{' | '.join(k)}: no class or reason")
        elif cl == "temporary" and not tracked(why):
            bad.append(f"{' | '.join(k)}: `temporary` without `tracked: T<n>`, an entry of {PLAN}")
        elif w := accepted(k, cl, why, have, importers):
            bad.append(f"{' | '.join(k)}: `{cl}`: {w}")
        elif k[0] == "package" and (cl == "empty") != (want[k][0] == "-"):
            bad.append(f"{' | '.join(k)}: `empty` is for the packages that run nothing, and only for them")
    print("\n".join(sorted(bad) + [f"omitted-inits: {len(want)} items, {len(bad)} problem(s)"]))
    sys.exit(1 if bad and sys.argv[1:] else 0)


if __name__ == "__main__":
    main()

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

  kind    `package`     a package of etcdmain's Go import closure (`go list -deps`, etc/goose.py's BUILD_TAGS and Go
                        toolchain, CGO_ENABLED=0, etcd at the pin) that is not in the import closure of the
                        translation's `PkgInfo` (`pkgImportedPkgs`): the model runs none of its initializer
          `skip`        a variable with an initializer that is a goose `[[skip]]`
          `trusted`     an `init` function or a variable's initializer replaced by a hand-written model
                        (`trusted`, `TrustedCode/`)
          `names-only`  a variable or `init` function whose initializer the translation leaves unspecified (an `opaque`)
          `unaccounted` a variable or `init` function found in none of these and not in the translation
          The last four are listed for the packages that the start-up work added: those in the model's closure of
          etcdmain and not in that of the deployment's earlier main (examples/etcd/dist/server). What the earlier
          main's packages leave out is recorded in their Code/**/*.toml and in etc/tcb-baseline.txt.
  source  file:line at the pin; for a package, of the first thing it runs, with their number (`_` not counted)
  since   `new`: the package is not in the Go closure of the earlier main; `old`: it is, and was left out there too

  class   `goose`  Goose or the framework does not translate or model it
          `large`  it needs a large untranslated dependency (the reason says how large)
          `empty`  nothing is left out: the package has no initialized variable (but `var _`) and no `init`
          `OTHER`  any other reason: not one of the two that were accepted for leaving code out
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
OLD_MAIN = "github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
CLASSES = ("goose", "large", "empty", "OTHER", "temporary")
PLAN = "notes/real-startup-plan.md"
# the main tree's translations, Perennial's, and `net`'s, which goose.py's `net=Net` puts in Net/ (the first that has a package)
CODE = ["Code", ".lake/packages/perennial/Perennial/Code", "Net/Code"]


def etcd_source():
    """etcd at the pin: goose.py's checkout if it is there, else a clone of our own."""
    proj = next(p for p in goose.PROJECTS if p.name == "etcd") if isinstance(goose.PROJECTS, list) \
        else goose.PROJECTS["etcd"]
    for d in (".lake/goose/etcd", ".lake/go-src/etcd"):
        r = subprocess.run(["git", "-C", d, "rev-parse", "HEAD"], capture_output=True, text=True)
        top = subprocess.run(["git", "-C", d, "rev-parse", "--show-toplevel"], capture_output=True, text=True)
        if r.stdout.strip() == proj.rev and os.path.realpath(top.stdout.strip()) == os.path.realpath(d):
            return d
    d = ".lake/go-src/etcd"
    os.makedirs(d, exist_ok=True)
    for c in (["init", "-q"], ["fetch", "-q", "--depth", "1", proj.repo, proj.rev], ["checkout", "-q", "--detach", proj.rev]):
        subprocess.run(["git", *c], cwd=d, check=True)
    return d


ENV = dict(os.environ, GOTOOLCHAIN=goose.GO_TOOLCHAIN, CGO_ENABLED="0", GOWORK="off", GOFLAGS="", GOOS="linux", GOARCH="amd64")


def go_deps(cwd, pkg):
    """import path -> `go list` entry, for the import closure of `pkg`."""
    r = subprocess.run(["go", "list", "-deps", "-tags", ",".join(goose.BUILD_TAGS),
                        "-json=ImportPath,Dir,GoFiles", pkg], cwd=cwd, env=ENV, capture_output=True, text=True)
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
    """(kind, package, item) -> (source, since)"""
    deps = go_deps(os.path.join(etcd_source(), "server"), MAIN)
    old = go_deps("examples", OLD_MAIN)
    imp = model_imports()
    model, old_model = closure(imp, lean_name(MAIN)), closure(imp, lean_name(OLD_MAIN))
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
    return res


HEADER = """\
# What etcd's `main` (go.etcd.io/etcd/server/v3/etcdmain, at etc/goose.py's pin) runs at package initialization and the
# model does not. Trusted: the proofs say nothing about this code, and nothing checks that leaving it out is
# unobservable. The columns, the classes and how each line is checked: etc/omitted-inits.py (`--check`).
# `OTHER` marks a line whose reason is neither of the two accepted ones ("Goose cannot translate it", "it pulls in a large
# untranslated dependency"); `old` a package already left out of the deployment's earlier main (examples/etcd/dist/server).
# Being on this list is not an approval, of an `OTHER` or an `old` line least of all: nobody has approved those.
# "Can call N lines": the lines of the functions of packages on this list that the initializer reaches by static calls
# (not through interfaces or stored function values), measured once at the pin, by hand, not checked by the script.
# class | kind | package | item | source | since | reason
"""
TEMPORARY = """
# Temporary: not accepted as omissions. Each is to be translated; the entry it names in notes/real-startup-plan.md, section
# "Temporary omissions", says what that needs.
"""


def tracked(why):
    """Whether the reason of a `temporary` line ends in the number of an entry that the plan has."""
    m = re.search(r"tracked: (T\d+)$", why)
    plan = open(PLAN).read().partition("Temporary omissions\n")[2].partition("\n## ")[0]
    return bool(m) and re.search(rf"^- \*\*{m[1]}\*\*", plan, re.M) is not None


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
    want, have, bad = compute(), read_list(), []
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
        elif k[0] == "package" and (cl == "empty") != (want[k][0] == "-"):
            bad.append(f"{' | '.join(k)}: `empty` is for the packages that run nothing, and only for them")
    print("\n".join(sorted(bad) + [f"omitted-inits: {len(want)} items, {len(bad)} problem(s)"]))
    sys.exit(1 if bad and sys.argv[1:] else 0)


if __name__ == "__main__":
    main()

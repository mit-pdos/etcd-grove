#!/usr/bin/env python3
"""Check that only the listed modules see inside a sealed module (the backend-auth-split stage's
Q6, 2026-11-02; in `etc/gates.sh` and CI).

A sealed definition (`@[no_expose]`) and a `private` law are visible to any module that imports
their file with `import all`; `etc/api-check.py` forbids that outside a package but not inside it.
Some sealed facts are part of the trust base: the backend's pending flags (`rbSide`, sealed in
`InvBackend.lean`; `rbSide_idle`, private to `TrackedLemmas.lean`) are cleared only by `Unlock`'s
proof, which the trusted readers of the tracked buckets rely on; `http.ServerServe_implOk` is true of Go only
of a listener nobody else accepts from, which `Proof/net/ListenerServe.lean`'s seal gives. So this script
is trusted, for those axioms. It pins who may see inside each such module. It cannot check that the
allowed importers export no law that gives the sealed facts away (a public theorem of `TrackedLemmas`,
`NewAlloc` or `Unlock`'s proof that clears a flag): that is left to the review of changes to those modules.

**Who sees inside M** (`Lean/Environment.lean`, `importModulesCore`): a module with `import all M`, or with
`import all` of a module that sees inside M (a chain; its last link alone does not name M); and a file that
is not a `module`, of everything it imports, directly or not. Imports are read by `etc/lean_header.py`, a
parser of Lean's header grammar. What it cannot parse is a violation, as is a symbolic link among the
sources, a sealed module with no file, and a library of `lakefile.toml` whose sources are not read.

The configuration (`etc/import-all.txt`), one directive per line, `#` comments:

    sealed MODULE         a module whose inside is restricted
    allow MODULE IMPORTER IMPORTER may see inside MODULE, by `import all` or by a chain
    nonmodule FILE        FILE (as a module name) may lack the `module` header; it may still not reach a
                          sealed module by any import, unless allowed

Every top-level directory with Lean sources is read, but those in SKIP (no library's sources), and
every library's `srcDir`.

`--check` (and no option) runs the self-test first; `--self-test` runs it alone.

usage: etc/import-all-check.py [CONFIG] [--check | --self-test]
"""
import os
import pathlib
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
from lean_header import HeaderError, parse  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
SKIP = {"etc", "examples", "issues", "models", "nonissues", "notes", "old", "third_party"}
PREFIX = 1 << 14


class ConfigError(Exception):
    pass


def read_config(text):
    sealed, allow, nonmodule = set(), set(), set()
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].split()
        if not line:
            continue
        if line[0] == "sealed" and len(line) == 2:
            sealed.add(line[1])
        elif line[0] == "allow" and len(line) == 3:
            allow.add((line[1], line[2]))
        elif line[0] == "nonmodule" and len(line) == 2:
            nonmodule.add(line[1])
        else:
            raise ConfigError(f"bad directive: {raw}")
    for m, _ in sorted(allow):
        if m not in sealed:
            raise ConfigError(f"`allow {m} ...`, which is not sealed")
    return sealed, allow, nonmodule


def path_to(start, edges, goals):
    """For each of `goals` reached from `start` along `edges`, a shortest path."""
    prev, todo, found = {start: None}, [start], {}
    for x in todo:
        for y in edges.get(x, ()):
            if y not in prev:
                prev[y] = x
                todo.append(y)
                if y in goals:
                    p = [y]
                    while prev[p[-1]] is not None:
                        p.append(prev[p[-1]])
                    found[y] = p[::-1]
    return found


def violations(headers, config):
    """`headers`: module name -> its `Header`, or the reason it has none."""
    sealed, allow, nonmodule = config
    bad = [f"{m}: sealed, but no such file" for m in sorted(sealed) if m not in headers]
    alls, plain = {}, {}
    for mod, h in headers.items():
        if isinstance(h, str):
            bad.append(f"{mod}: cannot read its header: {h}")
            continue
        names = [".".join(i.name) for i in h.imports]
        a = [n for n, i in zip(names, h.imports) if i.all]
        if a:
            alls[mod] = a
        plain[mod] = names
        if not h.module and mod not in nonmodule:
            bad.append(f"{mod}: not a `module` (it sees inside everything it imports)")
    for edges, mods in ((alls, alls), (plain, nonmodule)):
        for mod in mods:
            for m, p in path_to(mod, edges, sealed).items():
                if (m, mod) not in allow:
                    via = f" through {' -> '.join(p[1:-1])}" if len(p) > 2 else ""
                    what = "`import all" if edges is alls else "not a `module`, imports"
                    bad.append(f"{mod}: {what} {m}{'`' if edges is alls else ''}{via} (not allowed)")
    return sorted(set(bad))


def read_header(path):
    try:
        with open(path, "rb") as f:
            data = f.read(PREFIX)
            if len(data) == PREFIX:
                # a header that ends well inside the prefix is read right; else read the whole file
                try:
                    text = data.decode("utf-8", errors="ignore")
                    h = parse(text)
                    if h.end + 256 < len(text.replace("\r\n", "\n")):
                        return h
                except HeaderError:
                    pass
                data += f.read()
        return parse(data.decode("utf-8"))
    except HeaderError as e:
        return str(e)
    except UnicodeDecodeError:
        return "not UTF-8"


def read_tree(root):
    """(module name -> header, the violations of the reading itself)."""
    bad = []
    bases = {(root / d.name, root) for d in root.iterdir()
             if d.is_dir() and not d.name.startswith(".") and d.name not in SKIP}
    lake = tomllib.loads((root / "lakefile.toml").read_text())
    for lib in lake.get("lean_lib", []):
        src = root / lib.get("srcDir", ".")
        for g in lib.get("globs") or lib.get("roots") or [lib["name"]]:
            top = g.split(".")[0]
            bases.add((src / top, src))
            if src == root and (top in SKIP or top.startswith(".")):
                bad.append(f"lakefile.toml: library {lib['name']}'s {top}/ is in SKIP")
            if (src / f"{top}.lean").exists():
                bad.append(f"{src / top}.lean: a library's module outside every directory read")
    headers = {}
    for base, src in sorted(bases):
        if base.is_symlink():
            bad.append(f"{base}: a symbolic link")
        for d, subdirs, files in os.walk(base):
            for n in subdirs + files:
                if n.endswith(".lean") or n in subdirs:
                    p = os.path.join(d, n)
                    if os.path.islink(p):
                        bad.append(f"{p}: a symbolic link")
            parts = pathlib.Path(d).relative_to(src).parts
            for n in files:
                if n.endswith(".lean"):
                    mod = ".".join(parts + (n[:-5],))
                    if mod in headers:
                        bad.append(f"{mod}: two files")
                    headers[mod] = read_header(os.path.join(d, n))
    return headers, bad


# The self-test: a sealed module `S`, its allowed importer `A`, and one more file `T`, which must be a
# violation (with this text in the report) or none ("").
_ALL = "import all P.S"
CASES = [
    # (name, T's text, what the report must say of it)
    ("a plain import", "module\npublic import P.S\nopen X", ""),
    ("a plain import of the allowed importer", "module\npublic import P.A\n", ""),
    ("a direct `import all`", f"module\n{_ALL}\n", "`import all P.S` (not allowed)"),
    ("`import all` in a comment", f"/- {_ALL} -/\nmodule\n-- {_ALL}\nimport P.S\n/-! {_ALL} -/", ""),
    ("the chain through an allowed importer", "module\nimport all P.A\n", "`import all P.S` through P.A"),
    ("a chain of three", "module\nimport all P.B\n", "`import all P.S` through P.B -> P.A"),
    ("a chain with a plain link", "module\nimport all P.C\n", ""),
    ("a comment inside the import", "module\nimport /- x -/ all P.S\n", "`import all P.S`"),
    ("a nested comment, `all` and the name apart",
     "module\nimport /- a /- b -/ c --/ all -- y\n\n  P.S\n", "`import all P.S`"),
    ("a comment before the import", "module\n/- x -/ import all P.S\n", "`import all P.S`"),
    ("no space after a comment", "module/-x-/import/-x-/all/-x/-y-/-/P.S\n", "`import all P.S`"),
    ("a comment that starts with a slash", "module\n/-/-/ import all P.S\n-- -/ -/\n", "`import all P.S`"),
    ("a one-line header", "module public import P.C import all P.S\n", "`import all P.S`"),
    ("a one-line header after a comment", "/- d -/ module import P.C import all P.S", "`import all P.S`"),
    ("`meta import all`", "module\nmeta import all P.S\n", "`import all P.S`"),
    ("`public import all` (the compiler rejects it)", "module\npublic import all P.S\n", "`import all P.S`"),
    ("a «» name", "module\nimport all «P».S\n", "`import all P.S`"),
    ("a «» name, both parts", "module\nimport all «P».«S»\n", "`import all P.S`"),
    ("a «» name for a path", "module\nimport all «P/S»\n", "cannot read"),
    ("a «» name with a dot", "module\nimport all «P.S»\n", "cannot read"),
    ("CRLF lines", "module\r\nimport all P.S\r\n", "`import all P.S`"),
    ("no `module` header", "import P.S\n", "not a `module`"),
    ("`module` only in a comment", "/- module -/\n-- module\nimport P.C\n", "not a `module`"),
    ("`module` after a doc comment", "/-! d -/\nmodule\nimport P.S\n", "not a `module`"),
    ("an empty file", "", "not a `module`"),
    ("no `module`, `import all`", f"{_ALL}\n", "cannot read"),
    ("an unterminated comment", f"module\n/- /- -/\n{_ALL}\n", "cannot read"),
    ("a tab", f"module\n\t{_ALL}\n", "cannot read"),
    ("a lone carriage return", f"module\r{_ALL}\n", "cannot read"),
    ("an import without a name", "module\nimport all\n", "cannot read"),
    ("two names in one import", "module\nimport all P.C P.S\n", "cannot read"),
    ("`importall`", "module\nimportall P.S\n", "cannot read"),
    ("`import allP.S`", "module\nimport allP.S\n", "cannot read"),
    ("`modulex`", f"modulex\n{_ALL}\n", "cannot read"),
    ("a second `module`", f"module\nmodule\n{_ALL}\n", "cannot read"),
    ("a trailing dot", "module\nimport all P.S.\n", "cannot read"),
    ("a numeric part", "module\nimport all P.1\n", "cannot read"),
    ("commands with the modifiers", "module\nimport P.S\npublic section\npublic meta def x := 1\n", ""),
]


def self_test():
    failed = []

    def expect(name, extra, want, config="sealed P.S\nallow P.S P.A\nallow P.S P.B"):
        files = {"P.S": "module\n", "P.A": f"module\n{_ALL}\n", "P.B": "module\nimport all P.A\n",
                 "P.C": "module\nimport P.A\npublic import P.S\n", **extra}
        headers = {}
        for m, t in files.items():
            try:
                headers[m] = parse(t)
            except HeaderError as e:
                headers[m] = str(e)
        got = violations(headers, read_config(config))
        ok = got == [] if not want else len(got) == 1 and want in got[0]
        if not ok:
            failed.append(f"{name}: expected {want or 'no violation'!r}, got {got}")

    for name, text, want in CASES:
        expect(name, {"P.T": text}, want)
    base = "sealed P.S\nallow P.S P.A\n"
    expect("the chain in the tree, not allowed", {}, "P.B: `import all P.S` through P.A", base)
    expect("a chain, allowed", {"P.T": "module\nimport all P.A\n"}, "",
           base + "allow P.S P.B\nallow P.S P.T")
    expect("a listed file without `module`", {"P.T": "import P.D\n", "P.D": "module\n"}, "",
           base + "allow P.S P.B\nnonmodule P.T")
    expect("a listed file without `module` that reaches a sealed module", {"P.T": "import P.C\n"},
           "P.T: not a `module`, imports P.S", base + "allow P.S P.B\nnonmodule P.T")
    expect("a sealed module without a file", {}, "P.Z: sealed, but no such file",
           base + "allow P.S P.B\nsealed P.Z")
    for name, text in (("an unknown directive", "seal P.S"), ("a missing word", "allow P.S"),
                       ("an `allow` of an unsealed module", "allow P.S P.A")):
        try:
            read_config(text)
            failed.append(f"{name}: accepted")
        except ConfigError:
            pass
    return failed


def main() -> int:
    failed = self_test()
    for f in failed:
        print(f"self-test: {f}")
    if failed:
        print(f"import-all: FAILED (self-test: {len(failed)} case(s))")
        return 1
    if "--self-test" in sys.argv:
        print(f"import-all: self-test ok ({len(CASES) + 8} cases)")
        return 0
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    cfg = pathlib.Path(args[0]) if args else ROOT / "etc" / "import-all.txt"
    try:
        config = read_config(cfg.read_text())
    except ConfigError as e:
        print(f"{cfg}: {e}", file=sys.stderr)
        return 2
    headers, bad = read_tree(ROOT)
    bad += violations(headers, config)
    for b in bad:
        print(b)
    print(f"import-all: {'FAILED' if bad else 'ok'} (self-test ok; {len(headers)} files, "
          f"{len(config[0])} sealed module(s), {len(bad)} violation(s))")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Compare the hand-written wire trees with the protobuf messages' Go structs.

A `VTree` (Proof/google_golang_org/protobuf/proto/Store.lean) says which fields a message's store
writes: `.strct T.ty [(go!"F", type), ...] [subtree, ...]`. The trees are typed by hand, and nothing
in Lean compares them with the Go structs: a field with a wrong name, or a sub-tree of the wrong
message, is an axiom about a Go program that does not exist. This check compares every tree of the
main tree (Proof/, Spec/; not the parts) with the registered descriptors and the generated structs,
as models/pbdesc reads them by reflection (the dump of etc/gen-pbschema.py):

- each `.strct`'s annotations are the struct's fields: every one, with its Go name, its Go type, in
  the struct's order (without `state`, `sizeCache`, `unknownFields`; a decoded store may end with
  `unknownFields`, at its own type). A oneof is one interface field, which a tree annotates with
  the type it stores, a pointer to one of that oneof's wrappers;
- it has as many sub-trees as annotations, and each sub-tree that is not a leaf has its field's type
  (followed through the helper functions);
- a model's `tree := t` next to `ty := T.ty`, and a `ProtoWire` `<T.ty, _, t, _>`, have `t` a store
  of `T`.

It does NOT check a leaf's value: `.leaf #m.revision` under `go!"MemberId"` passes (the models' `Sat`
proofs relate the values), nor a leaf's Lean type.

It parses the Lean source (no build). What it cannot parse, it reports and FAILS on: a `.strct` it
did not reach, a helper it cannot resolve, a `tree :=` it cannot follow, a message without a dump.
Mismatches listed in etc/pbtree-known.txt do not fail (`-v` prints them, the summary counts them), which
does not say they are right (notes/axiom-review/wire-trees-trace.md is their trace). The list only
shrinks: a mismatch that is not listed fails, with `--update` too, and a listed one that is gone fails
until `--check --update` removes its line. The trees of Pb*Auth*.lean and the headers cannot be listed.

    etc/pbtree-check.py --check          check (exit 1 on an unlisted mismatch, a stale line of the list or
                                         something not parsed); also without the flag
    etc/pbtree-check.py --check --update ... and remove the list's stale lines; it never adds one
    etc/pbtree-check.py -v               ... and list every tree
    etc/pbtree-check.py --dump F         read a saved `gen-pbschema.py --print-dump`
    etc/pbtree-check.py --replace P=F    read F in place of the repository's file P (to test the
                                         check on a broken copy)
"""
import argparse
import importlib.util
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KNOWN = "etc/pbtree-known.txt"
STORE = "Proof/google_golang_org/protobuf/proto/Store.lean"
AUTH_DIR = "Proof/go_etcd_io/etcd/api/v3/etcdserverpb/"


def never_known(path):
    """The files whose trees must match: no exception may be listed for them."""
    b = os.path.basename(path)
    return (path.startswith(AUTH_DIR) and re.match(r"Pb(Auth|RespHeader)", b)) or \
        path.startswith("Proof/go_etcd_io/etcd/api/v3/authpb/")


class Unparsed(Exception):
    pass


# --- the Go side -----------------------------------------------------------------------------

def load_dump(path):
    if path:
        with open(path) as f:
            return json.load(f)
    spec = importlib.util.spec_from_file_location("gen_pbschema",
                                                  os.path.join(ROOT, "etc/gen-pbschema.py"))
    gen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gen)
    r = subprocess.run([sys.executable, os.path.join(ROOT, "etc/gen-pbschema.py"), "--print-dump"],
                       capture_output=True, text=True, cwd=ROOT)
    if r.returncode != 0:
        sys.exit("pbtree-check: gen-pbschema.py --print-dump failed:\n" + r.stderr)
    return json.loads(r.stdout)


def go_type(s):
    if s.startswith("*"):
        return ("ptr", go_type(s[1:]))
    if s.startswith("[]"):
        return ("slice", go_type(s[2:]))
    return ("name", {"uint8": "byte"}.get(s, s))


def show(t):
    if t is None:
        return "?"
    return {"ptr": "*", "slice": "[]", "name": "", "oneof": "a wrapper of "}[t[0]] + \
        (show(t[1]) if t[0] in ("ptr", "slice") else t[1])


def go_structs(dump):
    """(struct name -> [(field, type)], oneof (struct, field) -> {wrapper names})."""
    structs, oneofs = {}, {}

    def put(name, fields):
        if structs.get(name, fields) != fields:
            sys.exit(f"pbtree-check: two different Go structs are named {name}")
        structs[name] = fields

    for target in dump.values():
        for m in target["messages"]:
            if not m["go"]["name"] or m["map_entry"]:
                continue
            name = m["go"]["pkg_name"] + "." + m["go"]["name"]
            decls = {o["name"]: o for o in m["oneof_decls"] if not o["synthetic"]}
            fields, seen = [], set()
            for f in m["fields"]:
                if f["oneof"] and not f["synthetic_oneof"]:
                    d = decls[f["oneof"]]
                    w = f["go_wrapper"]["pkg_name"] + "." + f["go_wrapper"]["name"]
                    put(w, [(f["go_field"], go_type(f["go_type"]))])
                    oneofs.setdefault((name, d["go_field"]), set()).add(w)
                    if f["oneof"] not in seen:
                        seen.add(f["oneof"])
                        fields.append((d["go_field"], ("oneof", name + "." + d["go_field"])))
                else:
                    fields.append((f["go_field"], go_type(f["go_type"])))
            put(name, fields)
    return structs, oneofs


# --- reading Lean ----------------------------------------------------------------------------

def strip_comments(s):
    """The source with its comments blanked (positions and lines kept)."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        two = s[i:i + 2]
        if two == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth and two == "-/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if s[i] == "\n" else " ")
            i += 1
        elif two == "--":
            j = s.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1])
            i = j + 1
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


TOKEN = re.compile(r"""\s+|(?P<str>(?:go!)?"(?:[^"\\]|\\.)*")|(?P<op>:=|=>|::|<\||\|>|↦□|[()\[\]{}⟨⟩,|:#$∘])
    |(?P<id>\.?[^\W\d][\w'!?₀-₉]*(?:\.[\w'!?₀-₉]+)*)|(?P<num>\d+)|(?P<other>.)""", re.X)
OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}


class Tok:
    __slots__ = ("k", "v", "pos")

    def __init__(self, k, v, pos):
        self.k, self.v, self.pos = k, v, pos

    def __repr__(self):
        return self.v if self.k != "grp" else self.v[0] + " ".join(map(repr, self.v[1])) + OPEN[self.v[0]]


def tokens(text, base):
    """Token trees: a bracketed group is one token `("grp", (open, [tokens]))`."""
    stack, cur = [], []
    for m in TOKEN.finditer(text):
        k = m.lastgroup
        if k is None:
            continue
        v, pos = m.group(k), base + m.start()
        if v in OPEN:
            stack.append((v, pos, cur))
            cur = []
        elif v in OPEN.values():
            if not stack or OPEN[stack[-1][0]] != v:
                raise Unparsed("unbalanced brackets")
            o, p, up = stack.pop()
            up.append(Tok("grp", (o, cur), p))
            cur = up
        else:
            cur.append(Tok(k, v, pos))
    if stack:
        raise Unparsed("unbalanced brackets")
    return cur


def is_op(t, v):
    return t.k == "op" and t.v == v


def split(ts, sep):
    out, cur = [], []
    for t in ts:
        if is_op(t, sep):
            out.append(cur)
            cur = []
        else:
            cur.append(t)
    out.append(cur)
    return out


def index(ts, v):
    return next((i for i, t in enumerate(ts) if t.k != "grp" and t.v == v), None)


def grp(t, o):
    return t.v[1] if t.k == "grp" and t.v[0] == o else None


class Decl:
    pass


DECL = re.compile(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
                  r"(def|abbrev|theorem|lemma|axiom|instance|structure|opaque|example)\b\s*([^\s:({\[⟨]*)")


class File:
    def __init__(self, path, text):
        self.path = path
        self.src = strip_comments(text)
        self.decls = []
        self.imports = re.findall(r"^(?:public )?import (?:all )?(\S+)", self.src, re.M)
        ns, opens = [], []
        starts = [m.start() for m in re.finditer(r"^\S", self.src, re.M)] + [len(self.src)]
        for a, b in zip(starts, starts[1:]):
            chunk = self.src[a:b]
            m = re.match(r"namespace (\S+)", chunk)
            if m:
                ns.append(("ns", m.group(1)))
                continue
            m = re.match(r"(?:@\[[^\]]*\]\s*)*(?:public |noncomputable )*(?:section|mutual)\b", chunk)
            if m:
                ns.append(("sec", ""))
                continue
            if re.match(r"end\b", chunk):
                if ns:
                    ns.pop()
                continue
            m = re.match(r"open (?!.* in\s*$)(.*)", chunk)
            if m:
                opens += re.sub(r"\(.*?\)|\bscoped\b", " ", m.group(1)).split()
            m = DECL.match(chunk)
            if not m:
                continue
            d = Decl()
            d.file, d.kind, d.name, d.pos = self, m.group(1), m.group(2), a
            d.ns = ".".join(x for k, x in ns if k == "ns")
            d.full = (d.ns + "." if d.ns else "") + d.name
            d.body_at, d.text, d.opens = a + m.end(), chunk[m.end():], list(opens)
            d.end = b
            self.decls.append(d)

    def line(self, pos):
        return self.src.count("\n", 0, pos) + 1


def parse_decl(d):
    """Binders `[(name, type tokens)]`, result type tokens, body tokens (or None)."""
    ts = tokens(d.text, d.body_at)
    d.params, i = [], 0
    while i < len(ts) and ts[i].k == "grp":
        o, inner = ts[i].v
        if o == "(":
            c = index(inner, ":")
            if c is None:
                raise Unparsed("a binder without a type")
            d.params += [(t.v, inner[c + 1:]) for t in inner[:c]]
        i += 1
    if i >= len(ts) or not is_op(ts[i], ":"):
        raise Unparsed("no result type written")
    j = i + 1
    while j < len(ts) and not (ts[j].k == "op" and ts[j].v in (":=", "|")) and ts[j].v != "where":
        j += 1
    d.res = ts[i + 1:j]
    d.body = None if j >= len(ts) else (ts[j:] if is_op(ts[j], "|") else ts[j + 1:])
    # the result after the last arrow
    k = max((n for n, t in enumerate(d.res) if t.v == "→"), default=-1)
    last = [t.v for t in d.res[k + 1:] if t.k != "grp"]
    lastid = [v.split(".")[-1] for v in last if isinstance(v, str)]
    d.cls = {("VTree",): "tree", ("List", "VTree"): "trees", ("GoType",): "type",
             ("ProtoWire",): "wire"}.get(tuple(lastid))
    return d


# --- evaluating trees ------------------------------------------------------------------------
# A tree's shape: ("struct", T) | ("ptr", type) | ("slice", type) | ("null",) | ("leaf",);
# a type: ("name", s) | ("ptr", t) | ("slice", t) | ("var", binder). A term has a set of shapes (its cases).

BUILTIN_TYPES = {"go." + t: ("name", t) for t in
                 ("string", "bool", "int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32",
                  "uint64", "byte", "float32", "float64")}
BUILTIN_TYPES["go.uint8"] = ("name", "byte")
UF_TYPE = ("name", "protoimpl.UnknownFields")  # an alias of []byte in Go


class Checker:
    def __init__(self, files, structs, oneofs):
        self.files, self.structs, self.oneofs = files, structs, oneofs
        self.unparsed, self.mism = {}, {}
        self.visited, self.trees, self.notes = {}, {}, {"unknownFields": set(), "oneof": set()}
        self.defs, self.val = {}, {}
        self.generic_used = set()
        self.pairs, self.passed = 0, set()
        self.module = {f.path[:-5].replace("/", "."): f for f in files.values()}
        self.closures = {}

    # reports
    def bad(self, d, pos, msg):
        self.unparsed[(d.file.path, d.file.line(pos), d.full, msg)] = True

    def wrong(self, d, msg):
        self.mism[(getattr(d, "caller", d).file.path, d.name, msg)] = True

    # names
    def closure(self, f):
        if f.path not in self.closures:
            seen, todo = {f.path}, [f.path[:-5].replace("/", ".")]
            mods = set()
            while todo:
                for i in imports_of(todo.pop(), self.files):
                    if i not in mods:
                        mods.add(i)
                        todo.append(i)
            for m in mods:
                seen.add(m.replace(".", "/") + ".lean")
            self.closures[f.path] = seen
        return self.closures[f.path]

    def resolve(self, name, d, classes, at):
        name = re.sub(r"^_root_\.", "", name)
        c = [x for x in self.defs.get(name.split(".")[-1], [])
             if x.cls in classes and (x.full == name or x.full.endswith("." + name))]
        if len(c) > 1:
            cl = self.closure(d.file)
            c = [x for x in c if x.file.path in cl]
        if len(c) > 1:
            # Lean's order: the enclosing namespaces, innermost first, then the opened ones
            parts = d.ns.split(".") if d.ns else []
            for n in range(len(parts), -1, -1):
                full = ".".join(parts[:n] + [name])
                e = [x for x in c if x.full == full]
                if e:
                    c = e
                    break
            else:
                e = [x for x in c for o in d.opens for n in range(len(parts), -1, -1)
                     if x.full == ".".join(parts[:n] + [o, name])]
                c = e or c
        if len({id(x) for x in c}) != 1:
            raise Unparsed(f"cannot resolve `{name}` ({len(c)} candidates)")
        return c[0]

    # types
    def type(self, ts, d, env):
        if len(ts) == 1 and grp(ts[0], "(") is not None:
            return self.type(grp(ts[0], "("), d, env)
        if not ts or ts[0].k != "id":
            raise Unparsed(f"not a type: {ts}")
        h, args = ts[0].v, ts[1:]
        if h in env:
            v = env[h]
            if v[0] != "type" or args:
                raise Unparsed(f"`{h}` is not a type")
            return v[1]
        if h in BUILTIN_TYPES and not args:
            return BUILTIN_TYPES[h]
        m = re.fullmatch(r"(?:go\.(?:GoType\.)?|\.)(PointerType|SliceType)", h)
        if m:
            return ("ptr" if m.group(1) == "PointerType" else "slice", self.type(args, d, env))
        m = re.fullmatch(r"(?:[\w.]+\.)?(\w+)\.(\w+)\.ty", h)
        if m and not args:
            return ("name", m.group(1) + "." + m.group(2))
        raise Unparsed(f"not a type: {ts}")

    def types(self, ts, d, env):
        """A type annotation's cases (a helper such as `unionTy c.target` has several)."""
        if ts and ts[0].k == "id" and ts[0].v not in env and ts[0].v.split(".")[-1] in self.defs \
                and not ts[0].v.endswith(".ty"):
            f = self.resolve(ts[0].v, d, ("type",), ts[0].pos)
            return set().union(*(self.types(b, f, {}) for b in self.arms(f.body)))
        return {self.type(ts, d, env)}

    def arms(self, ts):
        if ts and is_op(ts[0], "|"):
            return [self.arm(a) for a in split(ts[1:], "|")]
        return [ts]

    def arm(self, a):
        i = index(a, "=>")
        if i is None:
            raise Unparsed("a case without `=>`")
        return a[i + 1:]

    def string(self, t, env):
        if t.k == "str" and t.v.startswith('go!"'):
            return t.v[4:-1]
        if t.k == "id" and t.v in env and env[t.v][0] == "str":
            return env[t.v][1]
        raise Unparsed(f"not a field name: {t}")

    # terms: control flow shared by trees and lists of trees
    def term(self, ts, d, env, leafcase):
        while len(ts) == 1 and grp(ts[0], "(") is not None:
            ts = grp(ts[0], "(")
        if not ts:
            raise Unparsed("an empty term")
        if is_op(ts[0], "|"):
            return set().union(*(self.term(a, d, env, leafcase) for a in self.arms(ts)))
        if ts[0].v == "match":
            i = index(ts, "with")
            if i is None or any(t.v == "match" for t in ts[i:] if t.k != "grp"):
                raise Unparsed("a `match` this check does not read")
            return self.term(ts[i + 1:], d, env, leafcase)
        if ts[0].v in ("fun", "λ"):
            i = index(ts, "=>")
            if i is None:
                raise Unparsed("a `fun` this check does not read")
            env = {k: v for k, v in env.items() if k not in {t.v for t in ts[1:i] if t.k == "id"}}
            return self.term(ts[i + 1:], d, env, leafcase)
        if ts[0].v == "if":
            i, j = index(ts, "then"), index(ts, "else")
            if i is None or j is None:
                raise Unparsed("an `if` this check does not read")
            return self.term(ts[i + 1:j], d, env, leafcase) | self.term(ts[j + 1:], d, env, leafcase)
        return leafcase(ts, d, env)

    def tree(self, ts, d, env):
        return self.term(ts, d, env, self.tree1)

    def tree1(self, ts, d, env):
        h, args = ts[0], ts[1:]
        if h.k != "id":
            raise Unparsed(f"not a tree: {ts}")
        name = re.sub(r"^(?:\w+\.)*VTree\.", ".", h.v)
        if name == ".leaf":
            t = args
            while len(t) == 1 and grp(t[0], "(") is not None:
                t = grp(t[0], "(")
            if not t:
                raise Unparsed("a `.leaf` without a value")
            words = re.sub(r"[()\s#]", "", repr(t)).strip("[]").replace(",", "")
            return {("null",)} if words == "null:Loc" else {("leaf",)}
        if name == ".ptr":
            if len(args) != 2:
                raise Unparsed(f"`.ptr` with {len(args)} arguments")
            ty = self.type(args[:1], d, env)
            for s in self.tree(args[1:], d, env):
                self.fits(d, f"`.ptr {show(ty)}`", {ty}, s)
            return {("ptr", ty)}
        if name in (".slice", "sliceTree", "bytesTree", "cellTree"):
            if len(args) != 2:
                raise Unparsed(f"`{h.v}` with {len(args)} arguments")
            ty = self.type(args[:1], d, env)
            if name in (".slice", "sliceTree"):
                for s in self.list(args[1:], d, env):
                    self.fits(d, f"an element of `{h.v} {show(ty)}`", {ty}, s)
            return {("ptr" if name == "cellTree" else "slice", ty)}
        if name == ".strct":
            return self.strct(h.pos, args, d, env)
        return self.call(ts, d, env, "tree")

    def call(self, ts, d, env, cls):
        h, args = ts[0], ts[1:]
        if h.v in env:
            if env[h.v][0] != cls:
                raise Unparsed(f"`{h.v}` is not a {cls}")
            return env[h.v][1]
        if h.v.startswith("."):
            raise Unparsed(f"not a tree: {ts}")
        f = self.resolve(h.v, d, (cls,), h.pos)
        if not f.generic:
            return self.val[id(f)]
        # a helper parametrized by types, field names or trees: read it at this call's arguments
        args = [a for a in args if not (grp(a, "(") is not None and index(grp(a, "("), ":=") is not None)]
        e = {}
        for (p, ty), a in zip(f.params, args):
            k = param_kind(ty)
            if k == "type":
                e[p] = ("type", self.type([a], d, env))
            elif k == "str":
                e[p] = ("str", self.string(a, env))
            elif k in ("tree", "trees"):
                e[p] = (k, self.tree([a], d, env) if k == "tree" else self.list([a], d, env))
        for p, ty in f.params:
            if param_kind(ty) and p not in e:
                raise Unparsed(f"`{h.v}` without its argument `{p}`")
        self.generic_used.add(id(f))
        d2 = Decl()
        d2.__dict__.update(f.__dict__)
        d2.caller = getattr(d, "caller", d)
        d2.name = d2.caller.name + " via " + f.name
        return (self.tree if cls == "tree" else self.list)(f.body, d2, e)

    def list(self, ts, d, env):
        return self.term(ts, d, env, self.list1)

    def list1(self, ts, d, env):
        i = index(ts, "::")
        if i is not None:
            return self.tree(ts[:i], d, env) | self.list(ts[i + 1:], d, env)
        inner = grp(ts[0], "[") if len(ts) == 1 else None
        if inner is not None:
            return set().union(*(self.tree(x, d, env) for x in split(inner, ",") if x)) if inner else set()
        if ts[0].k == "id" and (ts[0].v.endswith(".map") or ts[0].v == ".map") and len(ts) >= 2:
            f = ts[2:] if ts[0].v == "List.map" and len(ts) == 3 else ts[1:]
            f = ts[1:2] if ts[0].v == "List.map" else f
            return self.tree(f, d, env)
        if len(ts) >= 3 and ts[0].k == "grp" and ts[1].v == ".map":
            return self.tree(ts[2:], d, env)
        if ts[0].k == "id":
            return self.call(ts, d, env, "trees")
        raise Unparsed(f"not a list of trees: {ts}")

    def fits(self, d, what, tys, shape):
        """A sub-tree's shape against the types its place allows."""
        k = shape[0]
        if k == "leaf":
            return
        tys = {("slice", ("name", "byte")) if t == UF_TYPE else t for t in tys}
        ok = any((k == "null" and t[0] == "ptr") or (k in ("ptr", "slice") and t == shape)
                 or (k == "struct" and t == ("name", shape[1])) or "var" in (t[0], t[-1][0])
                 for t in tys)
        if not ok:
            got = {"null": "nil", "struct": shape[-1]}.get(k) or show(shape)
            self.wrong(d, f"{what}: the sub-tree is a {got}, not a {' or '.join(sorted(map(show, tys)))}")

    def strct(self, pos, args, d, env):
        self.visited.setdefault(d.file.path, set()).add(pos)
        if len(args) != 3:
            raise Unparsed(f"`.strct` with {len(args)} arguments")
        ty = self.type(args[:1], d, env)
        fs, subs = grp(args[1], "["), grp(args[2], "[")
        if fs is None or subs is None:
            raise Unparsed("`.strct` whose fields or sub-trees are not a list `[...]`")
        ann = []
        for x in split(fs, ",") if fs else []:
            pr = split(grp(x[0], "("), ",") if len(x) == 1 and grp(x[0], "(") else []
            if len(pr) != 2 or len(pr[0]) != 1:
                raise Unparsed(f"an annotation that is not `(name, type)`: {x}")
            ann.append((self.string(pr[0][0], env), self.types(pr[1], d, env)))
        shapes = [self.tree(x, d, env) for x in split(subs, ",")] if subs else []
        if ty[0] == "var":
            return {("struct", ty)}
        if ty[0] != "name" or ty[1] not in self.structs:
            raise Unparsed(f"no descriptor dump of the message {show(ty)}")
        T = ty[1]
        origin = getattr(d, "caller", d)
        self.trees[(origin.file.path, d.name, T, origin.file.line(origin.pos))] = True
        if len(ann) != len(shapes):
            self.wrong(d, f"{T}: {len(ann)} fields annotated, {len(shapes)} sub-trees")
        for (n, tys), ss in zip(ann, shapes):
            for s in ss:
                self.fits(d, f"{T}.{n}", tys, s)
        if ann and ann[-1][0] == "unknownFields" and ann[-1][1] == {UF_TYPE}:
            self.notes["unknownFields"].add((origin.file.path, d.name))
            ann = ann[:-1]
        self.compare(d, T, ann, self.structs[T])
        return {("struct", T)}

    def compare(self, d, T, ann, want):
        names, wnames = [n for n, _ in ann], [n for n, _ in want]
        wty = dict(want)
        dup = sorted({n for n in names if names.count(n) > 1})
        if dup:
            self.wrong(d, f"{T}: field {', '.join(dup)} given twice")
        extra = [n for n in names if n not in wty]
        if extra:
            self.wrong(d, f"{T}: no such field: {', '.join(extra)}")
        missing = [n for n in wnames if n not in names]
        if missing:
            self.wrong(d, f"{T}: fields left out: {', '.join(missing)}")
        common = [n for n in names if n in wty]
        if not dup and common != [n for n in wnames if n in names]:
            self.wrong(d, f"{T}: order {', '.join(common)}, in Go {', '.join(n for n in wnames if n in names)}")
        for n, tys in ann:
            for t in sorted(tys) if n in wty else []:
                w = wty[n]
                if w[0] == "oneof":
                    ok = t[0] == "ptr" and t[1][0] in ("name", "var") and \
                        (t[1][0] == "var" or t[1][1] in self.oneofs[(T, n)])
                    self.notes["oneof"].add((d.file.path, d.name))
                else:
                    ok = t == w
                if not ok:
                    self.wrong(d, f"{T}: field {n} has type {show(t)}, in Go {show(w)}")

    # the whole run
    def run(self):
        todo = []
        for f in self.files.values():
            for d in f.decls:
                d.cls, d.generic, d.err = None, False, None
                if d.kind not in ("def", "abbrev", "opaque"):
                    continue
                if not re.search(r"VTree|GoType|ProtoWire|\.strct\b", d.text):
                    continue
                try:
                    parse_decl(d)
                except Unparsed as e:
                    if re.search(r"VTree|\.strct\b", d.text.split(":=")[0] + (".strct" if ".strct" in d.text else "")):
                        self.bad(d, d.pos, str(e))
                    d.cls = None
                    continue
                if d.cls is None:
                    continue
                if f.path == STORE:
                    d.cls = None
                    continue
                d.generic = any(param_kind(t) not in (None, "str") for _, t in d.params) and d.cls != "type"
                self.defs.setdefault(d.name.split(".")[-1], []).append(d)
                self.val[id(d)] = set()
                if d.cls != "type":
                    todo.append(d)
        plain = [d for d in todo if d.cls in ("tree", "trees")]
        for _ in range(60):
            before = {k: set(v) for k, v in self.val.items()}
            self.unparsed_pass, self.mism = {}, {}
            errs = {}
            for d in plain:
                if d.generic or d.body is None:
                    if d.body is None:
                        errs[(d, d.pos, "a tree without a body")] = 1
                    continue
                try:
                    r = (self.tree if d.cls == "tree" else self.list)(d.body, d, {})
                    self.val[id(d)] = self.val[id(d)] | r
                except Unparsed as e:
                    errs[(d, d.pos, str(e))] = 1
            if before == self.val:
                break
        else:
            sys.exit("pbtree-check: no fixed point")
        for d, pos, msg in errs:
            self.bad(d, pos, msg)
        for d in plain:
            if d.cls == "tree" and not d.generic and not self.val[id(d)] and not any(e[0] is d for e in errs):
                self.bad(d, d.pos, "no shape found")
        self.models()
        self.wires([d for d in todo if d.cls == "wire"])
        for d in plain:
            if d.generic and id(d) not in self.generic_used:
                self.bad(d, d.pos, "a parametrized tree that no tree this check reads calls")
        # nothing skipped: every `.strct` of the sources was read
        for f in self.files.values():
            if f.path == STORE:
                continue
            for m in re.finditer(r"(?<![\w])(?:VTree)?\.strct\b(?!\w)", f.src):
                p = m.start()
                if p in self.visited.get(f.path, ()):
                    continue
                d = next((x for x in f.decls if x.pos <= p < x.end), None)
                if d is None:
                    d = Decl()
                    d.file, d.full = f, "(no declaration)"
                if not any(k[0] == f.path and k[2] == d.full for k in self.unparsed):
                    self.bad(d, p, "a `.strct` this check did not read")

    def pair(self, d, pos, ty, tree):
        self.pairs += 1
        for s in tree:
            if s != ("struct", ty[1]):
                self.wrong(d, f"the model's type is {show(ty)}, its tree a store of {s[-1] if s[0] == 'struct' else s[0]}")

    @staticmethod
    def projection(ty, tree):
        """`X.ty` with `X.tree` (`X` may be a path, `I.data`): another model's own pair."""
        return len(ty) == len(tree) == 1 and ty[0].k == tree[0].k == "id" and \
            re.fullmatch(r"\w+(\.\w+)*\.ty", ty[0].v) and tree[0].v == ty[0].v[:-3] + ".tree"

    def models(self):
        """`tree := t` beside `ty := T.ty` in one structure instance."""
        for f in self.files.values():
            for m in re.finditer(r"(?<![\w.])tree :=", f.src):
                d = next((x for x in f.decls if x.pos <= m.start() < x.end), None)
                if f.src[f.src.rfind("\n", 0, m.start()) + 1:m.start()].strip() and d is not None:
                    self.bad(d, m.start(), "a `tree :=` that does not start its line")
            for m in re.finditer(r"^([ \t]+)tree :=\s", f.src, re.M):
                d = next((x for x in f.decls if x.pos <= m.start() < x.end), None)
                if d is None:
                    continue
                ind = m.group(1)
                field = re.compile(r"^" + ind + r"(?=\S)", re.M)
                nxt = field.search(f.src, m.end())
                end = min(nxt.start() if nxt else d.end, d.end)
                tys = list(re.finditer(r"^" + ind + r"ty := (.*)$", f.src[d.pos:d.end], re.M))
                try:
                    if len(tys) != 1:
                        raise Unparsed(f"`tree :=` beside {len(tys)} `ty :=`")
                    a = d.pos + tys[0].start(1)
                    tyt, tree = tokens(tys[0].group(1), a), tokens(f.src[m.end():end], m.end())
                    if self.projection(tyt, tree):
                        self.passed.add(d.full)
                        continue
                    self.pair(d, m.start(), self.type(tyt, d, {}), self.tree(tree, d, {}))
                except Unparsed as e:
                    self.bad(d, m.start(), "`tree :=`: " + str(e))

    def wires(self, ds):
        """`ProtoWire`s: `<T.ty, model, tree, _>`; a parametrized one is read at each of its uses."""
        gen = {}
        for d in ds:
            if d.generic:
                gen[d.name] = d
            else:
                self.wire(d, d.body, d, {})
        if not gen:
            return
        pat = re.compile(r"(?<![\w.])(?:[\w.]+\.)?(" + "|".join(map(re.escape, gen)) + r")\b")
        for f in self.files.values():
            for m in pat.finditer(f.src):
                d = next((x for x in f.decls if x.pos <= m.start() < x.end), None)
                if d is None or d is gen[m.group(1)] or d.kind in ("theorem", "lemma"):
                    continue
                g = gen[m.group(1)]
                rest = re.match(r"\s*(?:\(\w+ := \w+\)\s*)*([\w.]+)", f.src[m.end():])
                try:
                    if len(g.params) != 1 or not rest:
                        raise Unparsed(f"a use of `{g.name}` this check does not read")
                    ty = self.type(tokens(rest.group(1), m.end()), d, {})
                    self.wire(d, g.body, g, {g.params[0][0]: ("type", ty)})
                except Unparsed as e:
                    self.bad(d, m.start(), str(e))

    def wire(self, at, body, d, env):
        try:
            if not any(t.k == "grp" and (t.v[0] == "⟨" or t.v[0] == "{") for t in body):
                self.passed.add(at.full)  # another model's or wire's: checked where that one is built
                return
            inner = grp(body[0], "⟨") if body and len(body) == 1 else None
            parts = split(inner, ",") if inner is not None else []
            if len(parts) not in (4, 5):  # the fifth, if given: the model's encodings (`ProtoWire.enc`)
                raise Unparsed(f"a `ProtoWire` that is not `<ty, M, tree, _>` or `<ty, M, tree, _, enc>`: {body}")
            if self.projection(parts[0], parts[2]):
                self.passed.add(at.full)
                return
            self.pair(at, at.pos, self.type(parts[0], d, env), self.tree(parts[2], d, env))
        except Unparsed as e:
            self.bad(at, at.pos, "`ProtoWire`: " + str(e))


def param_kind(ts):
    k = max((n for n, t in enumerate(ts) if t.v == "→"), default=-1)
    v = [t.v.split(".")[-1] if t.k == "id" else t.v for t in ts[k + 1:]]
    if k >= 0 and v != ["VTree"]:
        return None
    return {("GoType",): "type", ("GoString",): "str", ("VTree",): "tree", ("List", "VTree"): "trees"}.get(tuple(v))


_imports = {}


def imports_of(mod, files):
    if mod not in _imports:
        p = mod.replace(".", "/") + ".lean"
        if p in files:
            _imports[mod] = files[p].imports
        else:
            try:
                with open(os.path.join(ROOT, p)) as f:
                    head = f.read(20000)
                _imports[mod] = re.findall(r"^(?:public )?import (?:all )?(\S+)", head, re.M)
            except OSError:
                _imports[mod] = []
    return _imports[mod]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="the default")
    ap.add_argument("--update", action="store_true", help="with --check: remove the list's stale lines")
    ap.add_argument("--dump")
    ap.add_argument("--replace", action="append", default=[], metavar="PATH=FILE")
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    if a.update and (not a.check or a.replace):
        ap.error("--update goes with --check, and not with --replace")
    rep = dict(r.split("=", 1) for r in a.replace)
    r = subprocess.run(["git", "grep", "--untracked", "-lE", r"VTree|\.strct\b|^\s+tree := |ProtoWire|: go\.GoType :=|→ go\.GoType",
                        "--", "Proof/*.lean", "Spec/*.lean"], capture_output=True, text=True, cwd=ROOT)
    paths = r.stdout.split()
    if not paths:
        sys.exit("pbtree-check: no tree found")
    for p in rep:
        if p not in paths:
            sys.exit(f"pbtree-check: --replace: {p} is not one of the files read")
    files = {}
    for p in paths:
        with open(rep.get(p) or os.path.join(ROOT, p)) as f:
            files[p] = File(p, f.read())
    ck = Checker(files, *go_structs(load_dump(a.dump)))
    ck.run()

    known, reason = {}, None
    kp = os.path.join(ROOT, KNOWN)
    for ln in open(kp).read().splitlines() if os.path.exists(kp) else []:
        if ln.startswith("#") or not ln.strip():
            continue
        path, name, msg = ln.split(" | ")
        known[(path, name, msg)] = False
    fail = False
    for k in known:
        if never_known(k[0]):
            print(f"pbtree: {KNOWN} may not list a tree of {k[0]}")
            fail = True
    nk = 0
    for k in sorted(ck.mism):
        if k in known and not never_known(k[0]):
            known[k] = True
            nk += 1
            if a.verbose:
                print("listed mismatch: " + " | ".join(k))
        else:
            print("pbtree MISMATCH: " + " | ".join(k))
            fail = True
    gone = {" | ".join(k) for k, used in known.items() if not used and not never_known(k[0])}
    if a.update and gone and not ck.unparsed:
        lines = open(kp).read().splitlines(keepends=True)
        with open(kp, "w") as f:
            f.writelines(ln for ln in lines if ln.rstrip("\n") not in gone)
        for g in sorted(gone):
            print("pbtree: removed from " + KNOWN + ": " + g)
    else:
        for g in sorted(gone):
            print("pbtree: listed in " + KNOWN + " but gone (--check --update removes it): " + g)
            fail = True
    for p, line, name, msg in sorted(ck.unparsed):
        print(f"pbtree NOT PARSED: {p}:{line}: {name}: {msg}")
        fail = True
    if a.verbose:
        for p, n, t, line in sorted(ck.trees):
            print(f"tree: {p}:{line}: {n}: {t}")
    auth = [t for t in ck.trees if t[0].startswith(AUTH_DIR) and os.path.basename(t[0]).startswith("PbAuth")]
    nstr = sum(len(v) for v in ck.visited.values())
    print(f"pbtree: {'FAILED' if fail else 'ok'}: {len(ck.trees)} struct trees checked ({nstr} `.strct`, "
          f"{len({t[2] for t in ck.trees})} Go structs, {len(auth)} in PbAuth*.lean), {ck.pairs} models' types "
          f"({len(ck.passed)} models built from another's); "
          f"{len(ck.mism)} mismatches ({nk} listed in {KNOWN}), {len(ck.unparsed)} not parsed")
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())

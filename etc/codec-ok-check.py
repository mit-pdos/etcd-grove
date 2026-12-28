#!/usr/bin/env python3
"""A message model grpc may use as "protobuf's codec" (`CodecOk`) is of a type pbgen generates (coordinator-E, #102 8148345357).

`grpcReqOk`, `grpcRepOk`, `streamReqOk` and `streamRepOk` accept a model proved to be protobuf's codec over the `PbModel*`
methods of its Go type. That those methods behave as protobuf-go's reflection does is trusted of the generated ones
(`models/protobuf/pbgen.py`, models/README.md) and of nothing else: a Go type may have hand-written `PbModel*` methods
that disagree with its `ProtoReflect`. Lean cannot tell the two apart, so this reads the sources:

  - `CodecOk` is proved only by the constructors `<...>Ok.of_exact` and `.of_send` (`InvGrpcCodec.lean`), applied to a named
    instance `C` and its owned predicates: a declaration stating one of the four, or `.CodecOk`, does not use the second
    disjunct itself (`.inr`, `Or.inr`), but in the files of ALLOWED;
  - `C` has a theorem `C_ty : (C ...).data.ty = <package>.<T>.ty` (`rfl`), and `<package>.<T>` is one of etc/goose.py's
    `pbmodel_roots`: `etc/goose.py --check` (etc/gates.sh) regenerates its methods with pbgen and translates them;
  - no goose configuration trusts a `PbModel*` method, no TrustedCode defines one, and the translation of `<T>` has
    `PbModelSize`, `PbModelAppend` and `PbModelUnmarshal`.

That no Go file but pbgen's output defines a `PbModel*` method is checked in etc/gates.sh ("the same-package methods'
prefix"). Exits 1 on a violation, listing each. `--selftest` checks that each way of breaking it is caught.
"""
import importlib.util
import os
import re
import subprocess
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OK = r"(?:grpcReqOk|grpcRepOk|streamReqOk|streamRepOk)"
# the class's own files: its constructors, and theorems about every model in it
ALLOWED = {
    "Proof/google_golang_org/grpc/InvGrpcBase.lean", "Proof/google_golang_org/grpc/InvGrpcStream.lean",
    "Proof/google_golang_org/grpc/InvGrpcCodec.lean", "Proof/google_golang_org/grpc/CodecOkBytes.lean",
}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped) )*"
                  r"(theorem|lemma|def|abbrev|instance|example|axiom|opaque)\b", re.M)
USE = re.compile(r"(?<![\w.])((?:\w+\.)*|\.)of_(?:exact|send)\b([^\n]*(?:\n[^\n]*)?)")


def strip(s):
    """Lean text without its comments (nested block comments included), line breaks kept."""
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and s.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if s[i] == "\n" else "")
            i += 1
        elif s.startswith("--", i):
            i = s.find("\n", i) if "\n" in s[i:] else len(s)
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def decls(text):
    ms = list(DECL.finditer(text))
    for a, b in zip(ms, ms[1:] + [None]):
        yield text.count("\n", 0, a.start()) + 1, text[a.start():b.start() if b else len(text)]


def conclusion(d):
    """What a declaration states: the text after its first `:` outside brackets, up to `:=`."""
    depth, at = 0, None
    for i, c in enumerate(d):
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == ":" and depth == 0:
            if d.startswith(":=", i):
                return d[at:i] if at else ""
            at = at or i
    return d[at:] if at else ""


def scan(files):
    """`(violations, {instance: where})` of the files `{path: text}`: how `CodecOk` is proved, and at which instances."""
    bad, used = [], {}
    for path, text in sorted(files.items()):
        if path in ALLOWED or not re.search(OK + r"|\.CodecOk\b", text):
            continue
        for line, d in decls(strip(text)):
            if not re.search(OK + r"\b|\.CodecOk\b", d):
                continue
            where = f"{path}:{line}"
            inr = r"\s*(?:by\s+)?(?:exact|refine|apply)?\s*\(?(?:Or)?\.(?:inr|intro_right)\b"
            if (re.search(OK + r"\b|\.CodecOk\b", conclusion(d)) and re.search(r"(?:(?<![\w])|\bOr)\.inr\b|\bOr\.intro_right\b", d)
                    or re.search(r"(?:" + OK + r"\b|\.CodecOk\b)[^:]*:=" + inr, d)
                    or re.search(r"_exactOk", d) and not USE.search(d)):
                bad.append(f"{where}: uses the class's second disjunct itself: use `.of_exact` or `.of_send`")
            for m in USE.finditer(d):
                a = re.match(r"\s+(\w+)\s+(\w+)\b", m.group(2))
                if not a or not a.group(1).endswith("C") or a.group(2) != a.group(1)[:-1] + "O":
                    bad.append(f"{where}: the instance is not named (`.of_exact pbXC pbXO ...`)")
                else:
                    used.setdefault(a.group(1), where)
    return bad, used


def types(files, names):
    """{instance: {its Go types, as `C_ty` states them}}"""
    out = {}
    for path, text in files.items():
        for m in re.finditer(r"theorem (\w+C)_ty\b[^:]*:\s*\((\w+C)\b[^)]*(?:\([^)]*\))?[^=]*?\)?\.data\.ty\s*=\s*"
                             r"([\w.]+)\.ty\s*:=\s*rfl", strip(text)) if "C_ty" in text else ():
            if m.group(1) == m.group(2) and m.group(1) in names:
                out.setdefault(m.group(1), set()).add(m.group(3))
    return out


def check(files, roots, code, extra):
    """The violations. `roots`: pbgen's Go types (`<last element>.<T>`); `code`: `{(package, T): translated methods}`;
    `extra`: the goose configurations and TrustedCode, `{path: text}`."""
    bad, used = scan(files)
    tys = types(files, used)
    for c, where in sorted(used.items()):
        t = tys.get(c, set())
        if len(t) != 1:
            bad.append(f"{where}: {c}: expected one theorem {c}_ty : ... = <package>.<T>.ty := rfl, found {sorted(t)}")
            continue
        t = next(iter(t))
        key = ".".join(t.split(".")[-2:])
        if key not in roots:
            bad.append(f"{where}: {c}: {t} is not generated by pbgen (etc/goose.py, pbmodel_roots)")
            continue
        miss = {"PbModelSize", "PbModelAppend", "PbModelUnmarshal"} - code(key)
        if miss:
            bad.append(f"{where}: {c}: the translation of {t} has no {', '.join(sorted(miss))}")
    for path, text in sorted(extra.items()):
        if path.endswith(".toml"):
            if any("PbModel" in x for x in tomllib.loads(text).get("trusted", [])):
                bad.append(f"{path}: a trusted PbModel* method")
        elif re.search(r"\bPbModel\w*\.impl\b|PbModel\w*ⁱᵐᵖˡ", strip(text)):
            bad.append(f"{path}: a hand-written PbModel* body")
    return bad, used


def load():
    names = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "*.lean", "*.toml", ":!old/"], cwd=ROOT,
                           capture_output=True, text=True, check=True).stdout.split("\n")
    files, extra, codes = {}, {}, {}
    for p in names:
        if not p or not os.path.isfile(os.path.join(ROOT, p)):
            continue
        part = p.split("/")
        kind = next((k for k in ("Code", "TrustedCode") if k in part[:2]), None)
        if kind == "Code" and p.endswith(".lean"):
            # a large translation is split: <package>/chunk<n>.lean
            codes.setdefault(part[-2] if re.fullmatch(r"chunk\d+\.lean", part[-1]) else part[-1][:-5], []).append(p)
            continue
        if not (kind and (p.endswith(".toml") or kind == "TrustedCode")) and not p.endswith(".lean"):
            continue
        with open(os.path.join(ROOT, p), encoding="utf-8") as f:
            text = f.read()
        if kind:
            if "PbModel" in text:
                extra[p] = text
        elif re.search(OK + r"|\.CodecOk\b|C_ty\b", text):
            files[p] = text
    spec = importlib.util.spec_from_file_location("goose_cfg", os.path.join(ROOT, "etc", "goose.py"))
    g = importlib.util.module_from_spec(spec)
    sys.path.insert(0, os.path.join(ROOT, "etc"))
    spec.loader.exec_module(g)
    roots = {}
    for p in g.PROJECTS:
        for r in p.pbmodel_roots or ():
            path, t = r.rsplit(".", 1)
            roots[f"{path.rsplit('/', 1)[-1]}.{t}"] = r

    def code(key):
        pkg, t = key.rsplit(".", 1)
        out = set()
        for p in codes.get(pkg, ()):
            with open(os.path.join(ROOT, p), encoding="utf-8") as f:
                out |= set(re.findall(rf"\b{t}\.(PbModel\w+?)(?:ⁱᵐᵖˡ|\.impl)\b", f.read()))
        return out
    return files, set(roots), code, extra


def selftest():
    ok = ("theorem a_ok : grpcReqOk (aT (GF := GF)) :=\n  .of_exact pbAC pbAO h1 h2 h3\n    h4\n"
          "@[simp] theorem pbAC_ty : (pbAC (GF := GF)).data.ty = p.A.ty := rfl\n")
    allm = {"PbModelSize", "PbModelAppend", "PbModelUnmarshal"}
    run = lambda t, roots=("p.A",), ms=allm, extra=None: check({"X.lean": t}, set(roots), lambda k: ms, extra or {})[0]
    assert not run(ok), run(ok)
    sabotages = {
        "a type pbgen does not generate": run(ok, roots=()),
        "the disjunct by hand": run("theorem a_ok : grpcRepOk aT :=\n  .inr ⟨_, h⟩\n"),
        "the disjunct by its name": run("theorem a_ok : streamRepOk aT := Or.inr h\n"),
        "CodecOk inline": run("theorem a_ok : aT.CodecOk → grpcReqOk aT := by\n  intro h; exact .inr h\n"),
        "in a step of another proof": run("theorem t : P := by\n  have h : grpcReqOk aT := .inr h\n  exact f h\n"),
        "an exactness fact used elsewhere": run("theorem t (h : grpcReqOk bT) : P := f pbAC_exactOk_linked\n"),
        "an unnamed instance": run(ok.replace("pbAC pbAO", "{ pbAC with data := d } pbAO")),
        "another type's owned predicates": run(ok.replace("pbAC pbAO", "pbAC pbBO")),
        "no type theorem": run(ok.split("@[simp]")[0]),
        "a type theorem in a comment": run(ok.replace("@[simp]", "/- @[simp]").rstrip() + " -/\n"),
        "another instance's type": run(ok.replace("theorem pbAC_ty : (pbAC", "theorem pbAC_ty : (pbBC")),
        "no generated methods": run(ok, ms=set()),
        "a trusted method": run(ok, extra={"Code/p.toml": 'trusted = [\n  "A.PbModelAppend", # x\n]\n'}),
        "a hand-written body": run(ok, extra={"TrustedCode/p.lean": "def A.PbModelAppend.impl : val := x\n"}),
    }
    for what, bad in sabotages.items():
        assert bad, f"not caught: {what}"
    print(f"codec-ok-check: selftest ok ({len(sabotages)} sabotages caught)")


def main():
    if "--selftest" in sys.argv[1:]:
        return selftest()
    bad, used = check(*load())
    print("\n".join(bad) or f"codec-ok-check: ok ({len(used)} instances, all generated by pbgen)")
    sys.exit(1 if bad else 0)


main()

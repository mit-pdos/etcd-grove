#!/usr/bin/env python3
"""No statement says what `(*http.response).ReadFrom` does, by itself or through a function that calls it; nor what
`EnableFullDuplex` and the read-deadline methods of `*http.response` do.

An axiom on net/http's `(*Server).Serve` is claimed of any listener that meets `lisServe` (`Proof/net/ListenerOk.lean`). Three
things a handler could do are outside what that contract covers:

* `(*response).ReadFrom` can send a body without its header (`connOptOk`'s limit; `examples/stdlib/servelis/readfrom_test.go`);
* in full-duplex mode the connection is read on after a failed read of a body's trailer (the contract's header);
* `(*response).SetReadDeadline` sets the connection's read deadline, which the contract leaves to the server alone.

The axiom is sound because no proof can run those methods. This check fails when that may have changed:

1. a table entry (`MethodUnfold`, `FuncUnfold`) of one of the methods, of a function of net/http that copies to its response
   writer (`ServeContent`, `ServeFile`, `ServeFileFS`, `FileServer`, `FileServerFS`), of `NewResponseController`, or of a method of
   `httputil.ReverseProxy`;
2. an `axiom` that names one of those methods (`methods (ptr response.ty) "ReadFrom"`), one of those functions, `io.Copy`,
   `io.CopyN`, `io.CopyBuffer`, or `(*bufio.Reader).WriteTo`, which `io.Copy` calls: the proved specs of the copies exclude a destination
   with a `ReadFrom`, or are of a named one (`io.Discard`, a file), and an axiom need not;
3. an `axiom` that names a definition which names one of them, at any depth, but for the definitions of `ALLOW`.

If it fails: revisit the contract, then change this check. It reads the text of this repository's tracked `.lean` files (comments
blanked, without `old/`), not Perennial's. A definition is known by its declared name, so one reached only through a notation, a
macro or a field of a structure is not seen. `Net/`'s own net/http is not exempt. The self-tests run first, every time.

usage: etc/response-readfrom-check.py [--self-test]
"""
import importlib.util, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('log_new_check', ROOT / 'etc/log-new-check.py')
lnc = importlib.util.module_from_spec(spec); spec.loader.exec_module(lnc)

METHODS = r'go!"(?:ReadFrom|EnableFullDuplex|SetReadDeadline|SetDeadline)"'
FUNCS = r'(?:ServeContent|ServeFile|ServeFileFS|FileServer|FileServerFS|serveContent|serveFile|NewResponseController)'
ENTRY = [
    (re.compile(r'MethodUnfold\b(?:(?!\n\s*\n|:=).)*?\bresponse\.ty\)*\s+' + METHODS, re.S), 'an entry of a method of *http.response'),
    (re.compile(r'FuncUnfold\s+(?:[\w.]+\.)?' + FUNCS + r'(?!\w)'), 'an entry of a net/http function that reaches one'),
    (re.compile(r'MethodUnfold\b(?:(?!\n\s*\n|:=).)*?\bReverseProxy\.ty', re.S), "an entry of a method of httputil's ReverseProxy"),
]
NAMED = [
    (re.compile(r'\bio\.Copy(?:N|Buffer)?(?!\w)'), 'io.Copy'),
    (re.compile(r'\bresponse\.ty\b.*?' + METHODS, re.S), 'a method of *http.response'),
    (re.compile(r'\bhttp\.' + FUNCS + r'(?!\w)'), 'a net/http function that copies to its response writer'),
    (re.compile(r'\bReverseProxy\.'), "httputil's ReverseProxy"),
    (re.compile(r'\bbufio\.Reader\.ty\b.*?go!"WriteTo"|\bbufio\.Reader\.WriteTo\b', re.S), '(*bufio.Reader).WriteTo'),
]
RAW = re.compile(r'\bio\.Copy|\bresponse\.ty\b|\b' + FUNCS + r'\b|\bReverseProxy\b|\bbufio\.Reader\b[^\n]*(?:\n[^\n]*)?WriteTo')
# definitions that name one of them and are harmless, each with why
ALLOW = {
    'body.Close.impl': "net/http's (*body).Close, translated: it copies the rest of a request's body to io.Discard, no response writer",
}
# a declaration: its attributes and modifiers, then its keyword; it ends at the next declaration or command
MODS = r'(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*'
KEYS = r'(?:axiom|theorem|lemma|def|abbrev|instance|opaque|structure|inductive|class|example)'
CMDS = r'(?:end|namespace|section|variable|open|set_option|attribute|macro|macro_rules|syntax|elab|notation|infix\w*|deriving|import|include|omit|run_cmd|#\w+)'
DECL = re.compile(r'^' + MODS + r'(' + KEYS + r')\b[ \t\n]*([^\s:({\[⦃]*)', re.M)
STOP = re.compile(r'^(?:' + MODS + KEYS + r'\b|(?:public |local |scoped )?' + CMDS + r'\b)', re.M)


def decls(code: str):
    """(position, keyword, name, text) of each axiom, def and abbrev."""
    for m in DECL.finditer(code):
        if m[1] in ('axiom', 'def', 'abbrev', 'opaque'):
            e = STOP.search(code, m.end())
            yield m.start(), m[1], m[2], code[m.start():e.start() if e else len(code)]


def scan(srcs: dict) -> list:
    """The findings in the files `srcs` (name: text). Comments are blanked only in the files read: those whose raw text has one
    of the names, then those with the name of a definition that reaches one."""
    errs, axioms, defs, bad, done = [], [], [], {}, set()
    line = lambda code, i: code.count('\n', 0, i) + 1
    words = lambda t: set(re.findall(r"[\w.'!?]+", t))
    has = lambda ws, n: n in ws or any(w.endswith('.' + n) for w in ws)

    def read(f):
        done.add(f)
        code = lnc.strip_comments(srcs[f])
        for rx, why in ENTRY:
            for m in rx.finditer(code):
                errs.append(f'{f}:{line(code, m.start())}: {why}')
        for i, kw, name, text in decls(code):
            why = next((w for rx, w in NAMED if rx.search(text)), None)
            if kw == 'axiom':
                axioms.append((f, line(code, i), name, words(text), why))
            elif kw != 'opaque' and name and name not in ALLOW:
                defs.append((name, words(text), why))

    for f, src in srcs.items():
        if RAW.search(src):
            read(f)
    while True:
        new = {}
        for name, ws, why in defs:
            if name not in bad and name not in new:
                via = None if why else next((n for n in bad if has(ws, n)), None)
                if why or via:
                    new[name] = why or f'{via} ({bad[via]})'
        if not new:
            break
        bad.update(new)
        for f, src in srcs.items():
            if f not in done and any(n in src for n in new):
                read(f)
    for f, l, n, ws, why in axioms:
        b = None if why else next((d for d in bad if has(ws, d)), None)
        if why:
            errs.append(f'{f}:{l}: the axiom {n} names {why}')
        elif b:
            errs.append(f'{f}:{l}: the axiom {n} names the definition {b}, which names {bad[b]}')
    return errs


RT = 'go.GoType.PointerType http.response.ty'
CAUGHT = {
    'entry': f'instance : MethodUnfold ({RT}) go!"ReadFrom" x := ⟨⟩\n',
    'entry over two lines': f'instance : MethodUnfold\n    ({RT}) go!"ReadFrom" x := ⟨⟩\n',
    'entry of EnableFullDuplex': f'  a : MethodUnfold ({RT}) go!"EnableFullDuplex" x\n',
    'entry of ServeContent': 'instance : FuncUnfold http.ServeContent [] x := ⟨⟩\n',
    'axiom io.Copy': 'axiom a : P (@! io.Copy)\n',
    'axiom io.Copy.spec': 'axiom a : io.Copy.spec\n',
    'axiom io.Copy.impl': 'axiom a :\n  P io.Copy.impl\n',
    'axiom through a def': 'def foo.post := P (@! io.Copy)\n\naxiom a : Q foo.post\n',
    'axiom through two defs': 'abbrev g.spec : Prop := P (@! io.Copy)\nnoncomputable def h := x.g.spec\naxiom a : Q h\n',
    'public axiom': 'public axiom a : P (@! io.Copy)\n',
    'noncomputable public axiom': '@[simp] public noncomputable axiom a :\n  P (@! io.Copy)\n',
    'attribute on its own line': '@[simp]\naxiom a : P (@! io.Copy)\n',
    'statement at column 0': 'axiom a :\nP (@! io.Copy)\n',
    'name on the next line': 'axiom\n  a : P (@! io.Copy)\n',
    'axiom on the method': f'axiom a :\n  P (methods ({RT})\n    go!"ReadFrom" #x)\n',
    'axiom on SetReadDeadline': f'axiom a : P (methods ({RT}) go!"SetReadDeadline" #x)\n',
    'axiom ServeContent': 'axiom a : P (@! http.ServeContent)\n',
    'axiom bufio WriteTo': 'axiom a : P (methods (go.GoType.PointerType bufio.Reader.ty) go!"WriteTo" #x)\n',
}
PASSED = {
    'comment': '/- axiom a : io.Copy -/\n-- axiom b : io.Copy\naxiom c : P\n',
    'theorem': 'theorem a : P (@! io.Copy) := by\n  simp\n\naxiom c : P\n',
    'the axiom before': 'axiom c :\nP\n\ntheorem a : P (@! io.Copy) := by simp\n',
    'another ReadFrom': 'instance : MethodUnfold (go.GoType.PointerType net.TCPConn.ty) go!"ReadFrom" x := ⟨⟩\n',
    'another method': f'axiom a : P (methods ({RT}) go!"Write" #x)\n',
    'a longer name': 'axiom a : P io.CopyAll\n',
    'a def nobody names': 'def foo := P (@! io.Copy)\naxiom a : P foobar\n',
}


def self_test() -> list:
    return [f'self-test: not caught: {n}' for n, s in CAUGHT.items() if not scan({'T.lean': s})] + \
           [f'self-test: wrongly caught: {n}: {scan({"T.lean": s})}' for n, s in PASSED.items() if scan({'T.lean': s})]


def main() -> int:
    errs = self_test()
    n = 0
    if '--self-test' not in sys.argv[1:]:
        files = subprocess.run(['git', 'ls-files', '*.lean'], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
        n = len(files)
        errs += scan({f: (ROOT / f).read_text(errors='replace') for f in files if not f.startswith('old/') and (ROOT / f).exists()})
    for e in errs:
        print(f'response-readfrom-check: {e}')
    print(f'response-readfrom-check: {"FAILED (%d)" % len(errs) if errs else "ok"} ({n} files, {len(CAUGHT) + len(PASSED)} self-tests)')
    return 1 if errs else 0


if __name__ == '__main__':
    sys.exit(main())

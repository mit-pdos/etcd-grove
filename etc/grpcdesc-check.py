#!/usr/bin/env python3
"""No axiom speaks of grpc's `SetTrailer` or of a resolver's `ReportError` without stating what it excludes
(#102 8038321531).

`handlerDescs` (`Proof/google_golang_org/grpc/InvGrpcBase.lean`) lists the error descriptions that only a
handler's run gives: a client that reads one of them concludes what the handler did. Two grpc entry points would
let a program show a client such a description without that run, so an axiom that specifies one must exclude it:

- `SetTrailer` (`grpc.SetTrailer`, the method of `ServerStream` and `ServerTransportStream`): the trailer
  `grpc-status-details-bin` replaces the status the client decodes, its message included;
- a resolver `ClientConn`'s `ReportError`: the resolver's error is what the calls of the connection fail with, so
  its description must not be one of `handlerDescs`.

The check (sources only, `git ls-files` without `old/`; comments skipped) fails on every axiom of this repository
whose statement mentions either name, directly or through the definitions it is written in (followed by name, so
two definitions of one name count as one), unless `etc/grpcdesc-allow.txt` has a line for it:

    <axiom> | <SetTrailer or ReportError> | <how the statement makes the exclusion>

where the last field names what is excluded (`grpc-status-details-bin`, or `handlerDescs`). A line that matches no
axiom fails too. A proved spec needs no line: its proof is the argument (`--list` shows those that mention a name).
Not seen: the translated code (`Code/`, `GeneratedProof/`), so an axiom about a function whose Go body calls
`SetTrailer` is not flagged; an unnamed instance; Perennial's axioms.

usage: etc/grpcdesc-check.py [--check]   (default; --list also prints what mentions the names;
                                          --selftest runs the check on made-up axioms)
"""
import importlib.util, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOW = ROOT / 'etc' / 'grpcdesc-allow.txt'
_sp = importlib.util.spec_from_file_location('ufwrite_check', ROOT / 'etc' / 'ufwrite-check.py')
_uf = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(_uf)

# the name, and what a statement about it must exclude
EXCLUDES = {'SetTrailer': 'grpc-status-details-bin', 'ReportError': 'handlerDescs'}
WHY = {
    'SetTrailer': 'a `grpc-status-details-bin` trailer replaces the status the client decodes, so the axiom must '
                  'exclude that key: otherwise a program can show a client a description of `handlerDescs` that no '
                  'handler\'s run gave',
    'ReportError': 'the calls of the connection fail with the resolver\'s error, so the axiom must exclude the '
                   'descriptions in `handlerDescs`: otherwise a client reads one that no handler\'s run gave',
}
TOKEN = {w: re.compile(r'(?<![A-Za-z0-9])%s(?![A-Za-z0-9])' % w) for w in EXCLUDES}
IDENT = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")
AXIOM = re.compile(r'^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|unsafe|scoped|local)\s+)*axiom\s', re.M)
DEFS = ('def', 'abbrev', 'opaque', 'structure', 'class', 'instance')
# last components too common to stand for a definition on their own
GENERIC = {'spec', 'law', 'impl', 'implOk', 'wp_proof', 'Ok', 'ok'}


def refers(ident, name):
    """Can `ident` be a reference to the declaration written `name` (either may be qualified further)?"""
    a, b = ident.split('.'), name.split('.')
    k = min(len(a), len(b))
    return a[-k:] == b[-k:] and (k > 1 or a[-1] not in GENERIC or a == b)


def scan(sources):
    """`sources`: (path, text). The axioms that mention a name of `EXCLUDES`, as {(path, axiom, name): line}, the
    definitions that do, and the errors of the scan itself."""
    sources = [(p, t.replace('«', '').replace('»', '')) for p, t in sources
               if not re.match(r'^(?:[A-Z]\w*/)?(?:Code|GeneratedProof)/', p)]
    parsed, errors = {}, []

    def decls(i):
        if i not in parsed:
            p, t = sources[i]
            t = _uf.strip_comments(t)
            ds = _uf.decls(t)
            n, m = len(AXIOM.findall(t)), sum(d[0] == 'axiom' for d in ds)
            if n != m:
                errors.append(f'{p}: {n} axioms, but the scan parsed {m} (an axiom that is not at column 0?)')
            parsed[i] = [(k, x, b, ln, set(IDENT.findall(b))) for k, x, b, ln in ds]
        return parsed[i]

    for i, (_, t) in enumerate(sources):
        if AXIOM.search(t):
            decls(i)
    axioms, defs = {}, {}
    for w, tok in TOKEN.items():
        seen, names = set(), []

        def add(i, d):
            kind, x, _, ln, _ = d
            if (i, ln) in seen or kind not in DEFS + ('axiom',):
                return []
            seen.add((i, ln))
            (axioms if kind == 'axiom' else defs)[(sources[i][0], x, w)] = ln
            return [x] if kind != 'axiom' and x != '-' else []

        for i, (_, t) in enumerate(sources):
            if tok.search(t):
                for d in decls(i):
                    if tok.search(d[2]):
                        names += add(i, d)
        done = set()
        while names:                       # what mentions a definition that mentions the name
            x = names.pop()
            if x in done:
                continue
            done.add(x)
            last = x.split('.')[-1]
            pre = '.'.join(x.split('.')[-2:]) if last in GENERIC else last
            for i, (_, t) in enumerate(sources):
                if pre in t:
                    for d in decls(i):
                        if any(refers(y, x) for y in d[4]):
                            names += add(i, d)
    return axioms, defs, errors


def allow_of(text):
    """The allow list: {(axiom, name): reason}, and its malformed lines."""
    out, bad = {}, []
    for n, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        f = [x.strip() for x in line.split('|', 2)]
        if len(f) != 3 or f[1] not in EXCLUDES:
            bad.append(f'etc/grpcdesc-allow.txt:{n}: not `<axiom> | SetTrailer or ReportError | <the exclusion>`')
        elif EXCLUDES[f[1]] not in f[2]:
            bad.append(f'etc/grpcdesc-allow.txt:{n}: {f[0]}: the reason must say how the statement excludes '
                       f'`{EXCLUDES[f[1]]}`')
        else:
            out[(f[0], f[1])] = f[2]
    return out, bad


def check(sources, allow_text):
    axioms, defs, errors = scan(sources)
    allow, bad = allow_of(allow_text)
    errors += bad
    for (p, x, w), ln in sorted(axioms.items()):
        if (x, w) not in allow:
            errors.append(f'{p}:{ln}: axiom {x} mentions `{w}`: {WHY[w]} (`handlerDescs`, '
                          f'Proof/google_golang_org/grpc/InvGrpcBase.lean). State the exclusion, then record it in '
                          f'etc/grpcdesc-allow.txt')
    used = {(x, w) for _, x, w in axioms}
    errors += [f'etc/grpcdesc-allow.txt: {x} | {w}: no such axiom mentions it; remove the line'
               for x, w in sorted(allow.keys() - used)]
    return axioms, defs, errors


def selftest():
    ax = 'axiom grpc.SetTrailer.implOk : grpc.SetTrailer.spec'
    spec = 'abbrev grpc.SetTrailer.spec : Prop :=\n  ∀ md, {{ True }} f #md {{ RET #(); True }}\n'
    ok = 'grpc.SetTrailer.implOk | SetTrailer | md has no `grpc-status-details-bin` key\n'
    method = ('axiom resolver.cc_ok : ∀ (cc err : Loc),\n  {{ True }}\n    (App (Val (cc @!! t @!! go!"ReportError")) '
              '(Val #err))\n  {{ RET #(); True }}\n')
    P, S = 'Proof/g/SetTrailer.lean', 'Spec/g/SetTrailer.lean'
    cases = [   # name, sources, allow list, the errors' distinguishing texts (none: passes)
        ('an axiom about grpc.SetTrailer', [(P, ax), (S, spec)], '', ['axiom grpc.SetTrailer.implOk mentions `SetTrailer`']),
        ('the same, allowed', [(P, ax), (S, spec)], ok, []),
        ('an allow line that does not name the trailer', [(P, ax), (S, spec)],
         'grpc.SetTrailer.implOk | SetTrailer | reviewed\n', ['must say how', 'axiom grpc.SetTrailer.implOk']),
        ('an axiom about the method ReportError', [('Proof/r.lean', method)], '',
         ['axiom resolver.cc_ok mentions `ReportError`']),
        ('a ReportError line does not allow SetTrailer', [(P, ax), (S, spec)],
         'grpc.SetTrailer.implOk | ReportError | d ∉ handlerDescs\n', ['mentions `SetTrailer`', 'remove the line']),
        ('through two definitions',
         [('Proof/a.lean', 'def streamOk (s : Loc) : iProp :=\n  wp (s @!! go!"SetTrailer")\n'),
          ('Proof/b.lean', 'def srvOk (s : Loc) : iProp :=\n  EtcdGrove.streamOk s\n'),
          ('Proof/c.lean', '@[simp] axiom serve.implOk : ∀ s, srvOk s ⊢ wp serve\n')], '',
         ['axiom serve.implOk mentions `SetTrailer`']),
        ('ReportError given to a resolver by its ClientConn\'s predicate',
         [('Proof/a.lean', 'def grpcResolverCCOk (cc : GoInterface) : iProp :=\n  ∀ err, {{ True }} (cc @!! '
                           'go!"ReportError") #err {{ RET #(); True }}\n'),
          ('Proof/b.lean', 'def grpcResolverAt (b : Loc) : iProp :=\n  ∀ cc, {{ grpcResolverCCOk cc }} build b cc\n'),
          ('Proof/c.lean', 'axiom grpc.NewClient.implOk : ∀ b, grpcResolverAt b ⊢ wp dial\n')], '',
         ['axiom grpc.NewClient.implOk mentions `ReportError`']),
        ('a `.spec` with another prefix is another definition',
         [(S, spec), ('Proof/d.lean', 'axiom grpc.Peer.implOk : grpc.Peer.spec\n')], '', []),
        ('a comment, a theorem and the translated code',
         [('Proof/e.lean', '/-- unlike `SetTrailer` -/\naxiom a.implOk : a.spec -- ReportError\n'),
          ('Proof/f.lean', 'theorem grpc.ReportError.wp_proof : grpc.ReportError.spec := by\n  simp\n'),
          ('Code/g.lean', 'axiom SetTrailer.ty : Type\n')], '', []),
        ('a stale line', [], ok, ['remove the line']),
        ('an indented axiom', [('Proof/h.lean', 'namespace X\n  axiom h : True\n')], '', ['the scan parsed 0']),
    ]
    fails = 0
    for name, src, allow, want in cases:
        errs = check(src, allow)[2]
        good = len(errs) == len(want) and all(any(w in e for e in errs) for w in want)
        fails += not good
        print(('ok    ' if good else 'FAIL  ') + name + ('' if good else f': {errs}'))
    print(f'grpcdesc: selftest: {len(cases)} cases, {fails} failures')
    return 1 if fails else 0


def main():
    if '--selftest' in sys.argv[1:]:
        return selftest()
    files = subprocess.run(['git', 'ls-files', '-z', '*.lean'], cwd=ROOT, capture_output=True, text=True,
                           check=True).stdout.split('\0')
    sources = [(p, (ROOT / p).read_text()) for p in files if p and not p.startswith('old/') and (ROOT / p).exists()]
    axioms, defs, errors = check(sources, ALLOW.read_text())
    if '--list' in sys.argv[1:]:
        for kind, xs in (('axiom', axioms), ('definition', defs)):
            for (p, x, w), ln in sorted(xs.items()):
                print(f'{kind} {x} mentions {w} ({p}:{ln})')
    for e in errors:
        print(e)
    print(f'grpcdesc: {"FAILED" if errors else "ok"} ({len(axioms)} axioms mention SetTrailer or ReportError)')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main())

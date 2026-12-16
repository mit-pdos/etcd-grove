#!/usr/bin/env python3
"""Every `UseCachedSize` caller is a known one (#37 S3, design (B): `PbCacheFresh.lean`'s global argument).

The size-cache freshness witness (`pbCacheFresh`, introduced by `proto.SizePbFresh`, consumed by
`proto.MarshalAppendCachedPb`/`proto.MarshalCachedPb`) is sound only if every `UseCachedSize` size or
marshal the trust base runs reads only levels refreshed after freezing (its root's witness, or an
uncached `Size` of the same root just before, or a type with no message field). Its header lists
them; this check keeps the list complete: a new caller fails until it is reviewed against the
argument and added to `etc/cachedsize-allow.txt` (and to the header's list).

Scanned (sources only, `git ls-files`; seconds):
- `code`: translated code, `Code/**.lean` of the main tree and of every part (`<Part>/Code/`), but for
  protobuf-go's own translation (`.../Code/google_golang_org/protobuf/**`, the library the argument is
  about): every non-comment line naming the option (`go!"UseCachedSize"`) or the flag
  (`MarshalUseCachedSize`);
- `model`: the trusted Go models, `models/**.go` but tests and protobuf-go's model
  (`models/protobuf-go/**`): every non-comment line naming `UseCachedSize`;
- `spec`: specs and proofs, `Spec/**.lean`, `Proof/**.lean` and the parts' (`<Part>/{Spec,Proof}/`), but
  for the witness's own files (`PbCacheFresh.lean`): every non-comment line naming `cachedSizeOpts`
  (the options `{UseCachedSize: true}`) or the field (`UseCachedSize'`, `go!"UseCachedSize"`).
Since #37 S3c-generic (review F3, /shared/tmp/zeldovich-proving-3/pb37/review-pbreg/review.md) also a direct
use of the generated methods `PbModelSize`/`PbModelAppend` (whose `cached = true` reads the caches) in each
kind: the generated bodies, their method sets and the specs and proofs of them are listed; a new call
outside them fails until reviewed.
Each match is keyed by its kind, file (a split translation's package module) and enclosing declaration (Lean `def`/`abbrev`/`theorem`/...,
Go `func`), with a count; the allow list has one `KIND FILE DECL COUNT` line per key.

usage: etc/cachedsize-check.py [--check]   (default: --check; --list prints the current keys)
"""
import collections, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOW = ROOT / 'etc' / 'cachedsize-allow.txt'

LEAN_DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*'
                       r'(?:def|abbrev|theorem|lemma|axiom|instance|opaque|structure|class)\s+([^\s:(\[{]+)')
GO_DECL = re.compile(r'^func\s+(?:\([^)]*\)\s*)?([A-Za-z_][A-Za-z0-9_]*)')
CODE_PAT = re.compile(r'go!"UseCachedSize"|MarshalUseCachedSize|go!"PbModel(?:Size|Append)"')
MODEL_PAT = re.compile(r'\bUseCachedSize\b|\bPbModel(?:Size|Append)\b')
SPEC_PAT = re.compile(r'\bcachedSizeOpts\b|UseCachedSize\'|go!"UseCachedSize"|go!"PbModel(?:Size|Append)"')


def files():
    out = subprocess.run(['git', 'ls-files'], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    return [p for p in out.splitlines() if not p.startswith('old/')]


def kind_of(p):
    parts = p.split('/')
    if p.endswith('.lean'):
        # the main tree's roots, or a part's (`<Part>/Code/...`)
        for i in (0, 1):
            if len(parts) > i + 1 and parts[i] in ('Code', 'Spec', 'Proof') and (i == 0 or parts[0][:1].isupper()):
                root = parts[i]
                rest = '/'.join(parts[i + 1:])
                if root == 'Code':
                    return None if rest.startswith('google_golang_org/protobuf/') else 'code'
                return None if parts[-1] == 'PbCacheFresh.lean' else 'spec'
        return None
    if p.endswith('.go') and p.startswith('models/') and not p.endswith('_test.go') \
            and not p.startswith('models/protobuf-go/'):
        return 'model'
    return None


def lean_lines(text):
    """(line, enclosing declaration) of the non-comment lines."""
    decl, depth = '-', 0
    for line in text.splitlines():
        s = line
        if depth:
            # inside a block comment: drop up to its end
            while depth and s:
                o, c = s.find('/-'), s.find('-/')
                if c < 0 and o < 0:
                    s = ''
                elif o >= 0 and (c < 0 or o < c):
                    depth += 1; s = s[o + 2:]
                else:
                    depth -= 1; s = s[c + 2:]
            if depth:
                continue
        code = ''
        while s:
            o = s.find('/-')
            k = s.find('--')
            if k >= 0 and (o < 0 or k < o):
                code += s[:k]; s = ''
            elif o >= 0:
                code += s[:o]; s = s[o + 2:]; depth = 1
                while depth and s:
                    o2, c2 = s.find('/-'), s.find('-/')
                    if c2 < 0 and o2 < 0:
                        s = ''
                    elif o2 >= 0 and (c2 < 0 or o2 < c2):
                        depth += 1; s = s[o2 + 2:]
                    else:
                        depth -= 1; s = s[c2 + 2:]
            else:
                code += s; s = ''
        m = LEAN_DECL.match(code)
        if m:
            decl = m.group(1)
        yield code, decl


def go_lines(text):
    decl, block = '-', False
    for line in text.splitlines():
        s = line
        if block:
            e = s.find('*/')
            if e < 0:
                continue
            s, block = s[e + 2:], False
        b = s.find('/*')
        if b >= 0 and s.find('*/', b) < 0:
            s, block = s[:b], True
        c = s.find('//')
        if c >= 0:
            s = s[:c]
        m = GO_DECL.match(s)
        if m:
            decl = m.group(1)
        yield s, decl


def scan():
    keys = collections.Counter()
    for p in files():
        k = kind_of(p)
        if not k:
            continue
        try:
            text = (ROOT / p).read_text()
        except (OSError, UnicodeDecodeError):
            continue
        pat = {'code': CODE_PAT, 'model': MODEL_PAT, 'spec': SPEC_PAT}[k]
        if not pat.search(text):
            continue
        for code, decl in (go_lines(text) if k == 'model' else lean_lines(text)):
            n = len(pat.findall(code))
            if n:
                keys[(k, pkg_file(k, p), decl)] += n
    return keys


def pkg_file(k, p):
    """The key's file: for translated code, the package's module (`<pkg>.lean`) even when Goose split
    the translation into `<pkg>/chunk<k>.lean`, so that a change of how a package is split moves no key."""
    return re.sub(r'/chunk\d+\.lean$', '.lean', p) if k == 'code' else p


def allowed():
    out = {}
    for line in ALLOW.read_text().splitlines():
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        k, p, d, n = line.split()
        out[(k, p, d)] = int(n)
    return out


def main(argv):
    keys = scan()
    if '--list' in argv:
        for (k, p, d), n in sorted(keys.items()):
            print(f'{k} {p} {d} {n}')
        return 0
    allow = allowed()
    bad = [(key, n) for key, n in sorted(keys.items()) if n > allow.get(key, 0)]
    stale = [key for key in sorted(allow) if key not in keys]
    for (k, p, d), n in bad:
        print(f'cachedsize: new UseCachedSize use: {k} {p} {d} ({n}, allowed {allow.get((k, p, d), 0)}): '
              'review it against PbCacheFresh.lean\'s global argument, then add it to etc/cachedsize-allow.txt')
    for k, p, d in stale:
        print(f'cachedsize: allowed but gone (remove from etc/cachedsize-allow.txt): {k} {p} {d}')
    if bad or stale:
        print('cachedsize: FAILED')
        return 1
    print(f'cachedsize: ok, {len(keys)} known UseCachedSize uses (etc/cachedsize-allow.txt)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))

#!/usr/bin/env python3
"""Drop the start auth state `st₀` (always `srvAuthSt0`) from the auth-on stack.

Phase 1 (collect): every declaration (def/abbrev/theorem/lemma/instance/structure) under the given
roots whose header has the binder `(st₀ : auth.AuthState)` or `{st₀ : auth.AuthState}`; for an
explicit binder, its index among the declaration's explicit arguments.
Phase 2 (rewrite):
  - in such a declaration, the binder is deleted and every other token `st₀` in it (header and
    body, up to the next declaration) becomes `srvAuthSt0`;
  - everywhere, an application `N a1 … ak …` of such a declaration N (explicit index k) loses its
    k-th explicit argument (named arguments `(x := v)` skipped); `@N …` is reported, not changed.
    A dropped argument that is not `st₀`/`srvAuthSt0`/`(auth.bump auth.bootState)`/`_` is reported.
usage: drop_st0.py ROOT... [--dry]  (run from the repository's top)
"""
import os, re, sys

KW = r'(?:def|abbrev|theorem|lemma|instance|structure|inductive|opaque|axiom)'
DECL_RE = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*' + KW + r'\b\s*([^\s(\[{⦃:]*)', re.M)
IDCH = re.compile(r"[A-Za-z0-9_'.!?₀-₉ₐ-ₜᵢ-ᵪⱼα-ωΑ-Ωϑ-ϕἀ-῾℀-⅏𝒜-𝖟]")
OPEN = {'(': ')', '[': ']', '{': '}', '⟨': '⟩', '⦃': '⦄'}
STOPWORDS = {'with', 'at', 'in', 'using', 'from', 'fun', 'then', 'else', 'do', 'if', 'by', 'match',
             'generalizing', 'only', 'as', 'λ', 'calc', 'show', 'have', 'let', 'where', 'deriving', 'to'}
OK_ARGS = {'st₀', 'srvAuthSt0', '(auth.bump auth.bootState)', '_', '(srvAuthSt0)'}

def is_idch(c):
    return bool(IDCH.match(c))

def strip_comments_mask(s):
    """A mask: True where s[i] is inside a comment or string (so it is skipped)."""
    m = [False] * len(s); i = 0; n = len(s)
    while i < n:
        if s.startswith('/-', i):
            d = 1; j = i + 2
            while j < n and d:
                if s.startswith('/-', j): d += 1; j += 2
                elif s.startswith('-/', j): d -= 1; j += 2
                else: j += 1
            for k in range(i, j): m[k] = True
            i = j
        elif s.startswith('--', i):
            j = s.find('\n', i);  j = n if j < 0 else j
            for k in range(i, j): m[k] = True
            i = j
        elif s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            for k in range(i, min(j + 1, n)): m[k] = True
            i = j + 1
        else:
            i += 1
    return m

def match_close(s, i, mask):
    """s[i] an opener; index just past its matching closer."""
    stack = [OPEN[s[i]]]; j = i + 1
    while j < len(s) and stack:
        c = s[j]
        if not mask[j]:
            if c in OPEN: stack.append(OPEN[c])
            elif c == stack[-1]: stack.pop()
        j += 1
    return j

def header_end(s, start, mask):
    """From the declaration's name, the binders: list of (open, close, text) groups at depth 0
    before the signature's ':' (or ':=', '|', 'where')."""
    groups = []; j = start
    while j < len(s):
        c = s[j]
        if mask[j]: j += 1; continue
        if c in '([{⦃':
            k = match_close(s, j, mask); groups.append((j, k, s[j:k])); j = k; continue
        if c == ':' or s.startswith('where', j) or c == '|':
            return groups, j
        j += 1
    return groups, j

def explicit_count(g):
    t = g[1:-1]
    if ':' not in t: return 1  # (x) untyped
    names = t.split(':', 1)[0].split()
    return len(names)

def collect(files):
    decls = {}  # name -> ('exp', k) | ('imp', None)
    for f in files:
        s = open(f, encoding='utf-8').read(); mask = strip_comments_mask(s)
        for mt in DECL_RE.finditer(s):
            if mask[mt.start()]: continue
            name = mt.group(1)
            groups, _ = header_end(s, mt.end(), mask)
            k = 0
            for (a, b, g) in groups:
                gi = re.sub(r'\s+', ' ', g)
                if gi in ('(st₀ : auth.AuthState)',):
                    if name: decls[name] = ('exp', k)
                    break
                if gi == '{st₀ : auth.AuthState}':
                    if name: decls[name] = ('imp', None)
                    break
                if g[0] == '(' : k += explicit_count(g)
    return decls

def line_indent(s, p):
    b = s.rfind('\n', 0, p) + 1; e = b
    while e < len(s) and s[e] == ' ': e += 1
    return e - b

def parse_args(s, j, mask, maxn):
    """Explicit arguments after position j: list of (start, end, text, named). A newline is crossed
    only onto a line indented more than the application's line."""
    out = []; n = len(s); ind = line_indent(s, j)
    while len(out) < maxn + 1:
        k = j
        while k < n and s[k] in ' \t\n':
            if s[k] == '\n':
                e = k + 1
                while e < n and s[e] == ' ': e += 1
                if e - k - 1 <= ind: return out
            k += 1
        if k >= n or mask[k]: break
        c = s[k]
        if c in '([{⟨⦃':
            e = match_close(s, k, mask); txt = s[k:e]
            named = bool(re.match(r'\(\s*[^\s():]+\s*:=', txt))
            if c == '⦃': break
            if c == '[' : break   # a list after an application: stop
            while e < n and s[e] == '.' and e + 1 < n and is_idch(s[e + 1]):  # a projection
                e += 1
                while e < n and is_idch(s[e]) and s[e] != '.': e += 1
            txt = s[k:e]
            out.append((j, e, txt, named)); j = e; continue
        if is_idch(c) or c in '#%':
            e = k
            while e < n and (is_idch(s[e]) or (s[e] in '#%' and e == k)): e += 1
            txt = s[k:e]
            if txt in STOPWORDS: break
            out.append((j, e, txt, False)); j = e; continue
        break
    return out

def rewrite(f, decls, report, dry):
    s = open(f, encoding='utf-8').read(); orig = s
    # 1. call sites (right to left so offsets stay valid)
    mask = strip_comments_mask(s)
    names = sorted(decls, key=len, reverse=True)
    pat = re.compile(r'(?<![A-Za-z0-9_\'.!?₀-₉ₐ-ₜα-ω@])(@?)(' + '|'.join(re.escape(x) for x in names) + r')(?![A-Za-z0-9_\'!?₀-₉ₐ-ₜα-ω])')
    edits = []
    for mt in pat.finditer(s):
        if mask[mt.start()]: continue
        nm = mt.group(2); kind, idx = decls[nm]
        if kind != 'exp': continue
        # skip the declaration's own name in its header
        pre = s[max(0, mt.start() - 40):mt.start()]
        if re.search(KW + r'\s+$', pre): continue
        if mt.group(1) == '@':
            report.append(f'{f}:{s.count(chr(10),0,mt.start())+1}: @{nm}: not changed'); continue
        args = parse_args(s, mt.end(), mask, idx + 1)
        pos = [a for a in args if not a[3]]
        if len(pos) <= idx: continue  # partial application
        a = pos[idx]
        if a[2] not in OK_ARGS:
            report.append(f'{f}:{s.count(chr(10),0,mt.start())+1}: {nm} arg {idx}: {a[2]!r}: not changed'); continue
        edits.append((a[0], a[1], ''))
    # 2. binders and st₀ tokens inside the declarations that had them
    for mt in DECL_RE.finditer(s):
        if mask[mt.start()]: continue
        nm = mt.group(1)
        if nm not in decls: continue
        groups, _ = header_end(s, mt.end(), mask)
        for (a, b, g) in groups:
            if re.sub(r'\s+', ' ', g) in ('(st₀ : auth.AuthState)', '{st₀ : auth.AuthState}'):
                a0 = a
                while a0 > 0 and s[a0 - 1] in ' \t': a0 -= 1
                if s[a0 - 1] == '\n':  # binder alone on its line start: keep the indentation
                    a0 = a; b2 = b
                    while b2 < len(s) and s[b2] == ' ': b2 += 1
                    edits.append((a0, b2, ''))
                else:
                    edits.append((a0, b, ''))
                break
        nx = DECL_RE.search(s, mt.end())
        end = nx.start() if nx else len(s)
        for tm in re.finditer(r'(?<![A-Za-z0-9_\'.])st₀(?![A-Za-z0-9_\'!?₀-₉])', s[mt.start():end]):
            p = mt.start() + tm.start()
            if mask[p]: continue
            if any(e[0] <= p < e[1] for e in edits): continue
            edits.append((p, p + len('st₀'), 'srvAuthSt0'))
    edits.sort(key=lambda e: e[0], reverse=True)
    last = None
    for (a, b, r) in edits:
        if last is not None and b > last: continue  # overlapping
        s = s[:a] + r + s[b:]; last = a
    if s != orig and not dry:
        open(f, 'w', encoding='utf-8').write(s)
    return s != orig

def main():
    roots = [a for a in sys.argv[1:] if not a.startswith('--')]; dry = '--dry' in sys.argv
    files = []
    for r in roots:
        for dp, dn, fn in os.walk(r):
            files += [os.path.join(dp, x) for x in fn if x.endswith('.lean')]
    decls = collect(files)
    print(f'{len(decls)} declarations with st₀', file=sys.stderr)
    for k, v in sorted(decls.items()): print(f'  {k} {v}', file=sys.stderr)
    report = []; ch = 0
    for f in files:
        if 'st₀' in open(f, encoding='utf-8').read() or any(n in open(f, encoding='utf-8').read() for n in decls):
            ch += rewrite(f, decls, report, dry)
    print(f'{ch} files changed', file=sys.stderr)
    for r in report: print(r)

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""No spec writes a protobuf message's `unknownFields` without owning the whole struct (#84; F1 of
`notes/axiom-review/marshalirr-walk.md`).

`proto.MarshalIRR`'s precondition (`Spec/google_golang_org/protobuf/proto/MarshalIRR.lean`) leaves the
`unknownFields` of most of a request's messages unowned; its argument is that every message it reaches
has an owned (read-only) exported cell, so no spec that writes a message *whole* can run on one
concurrently. That argument fails for a spec that writes `unknownFields` alone (real protobuf-go's
`proto.Merge` with a `src` holding only unknown fields does: the walk's F1). This check keeps it true
of the repository's specs.

Why the writers' specs suffice: only protobuf code names the unexported field, so a verified program
writes an `unknownFields` cell only by calling a protobuf function that does; a proved spec of any
other function reaches such a write only through its callees' specs. So the specs to check are those
of the writers (and any axiom, which nothing proves).

What it matches (sources only, `git ls-files`, without `old/`; comments skipped; seconds):

1. **writers** (from `Code/**.lean` of the main tree and every part): the translated functions whose
   body stores to the field (`GoStore … (StructFieldRef T.ty go!"unknownFields")`: the generated
   `PbModelDecodeField`/`PbModelMergeFrom`, raftpb's `Clone*`), and, to a fixpoint, the generated
   methods (`T.PbModel*`) and protobuf-go's functions and methods (`Code/google_golang_org/protobuf/**`:
   `proto.Unmarshal`, `Merge`, `Clone`, `UnmarshalOptions.Unmarshal`, ...) that call a writer. A
   generated method is matched by its name at any receiver (it is called through an interface); a
   protobuf-go method by its type and name; a function by its package and name.
2. **`spec`**: every Hoare triple `{{ pre }} call {{ post }}` (in any statement under `Spec/`/`Proof/` and
   the parts' `<Part>/{Spec,Proof}/`; a theorem's statement only, never a proof body) whose call is a
   writer's. Its precondition, expanded through the definitions it applies (parameters replaced by the
   arguments, 4 deep, a part's definitions before the main tree's), must
   - own a whole struct of the call's receiver or of an argument (`whole`): a points-to of a location,
     not a field path (`l ↦ v`, `l ↦{dq} v`, `typedPointsto l v dq`, `l ↦ (zero_val T)`), or its
     `unknownFields` cell together with every other field of the struct (from the translation's
     `T.fieldsUnsealed`, but protobuf-go's hidden `state` and `sizeCache`, which it writes atomically,
     F2) on the same location at the same permission;
   - or hold no writable `unknownFields` cell and nothing the check cannot see (`ro`): the call then
     writes only the unknown fields of memory it allocates (`Clone` of a frozen message).
   Otherwise (`need`): a writable `unknownFields` cell without the rest of its struct, or ownership the
   check cannot see (an `opaque` predicate, a predicate projected from a variable, `I.data.roC`,
   `O.anyC`): the statement must be allowed, with its reason, in `etc/ufwrite-allow.txt`.
3. **`cell`**: in a triple of any other call, and in an axiom without a triple, a writable `unknownFields`
   cell (`l.[T, go!"unknownFields"] ↦…`, `structFieldRef T go!"unknownFields" l ↦…`, `typedPointsto
   (structFieldRef T go!"unknownFields" l) v dq`, at `↦`, `#1` or a fraction variable; `↦□`,
   `DFrac.discard` and a literal fraction below 1 are read-only) must come with the rest of its struct,
   as in 2 (an axiom could state a write of it alone).
4. **`inst`**: every instance of the generic predicates the generic specs take as the destination
   (`blank l := …` of a `PbModelC`, `anyC := …` of a `PbOwned`, `dst := …` of a `PbMergeC`, the merge
   destination of `proto.Merge`'s generic spec) must be a whole struct: so the generic
   specs' allow entries rest on a checked fact.

`SENTINELS` are real specs the check must keep seeing with a given verdict (the walk's F1 named them:
the model's merge and decoding take the whole struct), so that a change to the matching that loses
them fails instead of passing silently.

A spec outside these forms (a field-generic `l.[T, f] ↦` instantiated at `unknownFields`, a writer of
protobuf's reached through `reflect`) is not seen: the forms are the ones the repository uses today;
a new one is a reason to extend the check.

usage: etc/ufwrite-check.py [--check]   (default; --list prints every match and its verdict;
                                         --selftest runs the check on synthetic sources)
"""
import collections, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOW = ROOT / 'etc' / 'ufwrite-allow.txt'

LEAN_DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*'
                       r'(def|abbrev|theorem|lemma|axiom|instance|opaque|structure|class|example)\b\s*([^\s:(\[{]*)')
# a line at column 0 that ends the declaration before it
DECL_END = re.compile(r'^(?:end|section|namespace|open|variable|universe|set_option|mutual|#|attribute|'
                      r'local|scoped|omit|include|noncomputable section|public section|@\[expose\])\b')

# the field cells: (location, type, field, permission)
CELL_PATH = re.compile(r'([^\s(\[{⌜]+)\.\[\s*([^,\]]+?)\s*,\s*go!"(\w+)"\s*\]\s*↦(□|\{[^}]*\})?')
CELL_SFR = re.compile(r'structFieldRef\s+(\S+)\s+go!"(\w+)"\s+([^\s)]+)\s*↦(□|\{[^}]*\})?')
CELL_TPT = re.compile(r'typedPointsto\s+\(structFieldRef\s+(\S+)\s+go!"(\w+)"\s+([^\s)]+)\)\s+(\S+)\s+'
                      r'(\([^()]*\)|[^\s)]+)')
# a whole-struct points-to: a location (an identifier, not a field path, not a slice `↦*`), not read-only `↦□`
WHOLE = re.compile(r"(?:^|[\s(∗⌜])([A-Za-z_«»$][\w.'«»$]*)\s*↦(?!\*|□)(\{[^}]*\})?\s")
WHOLE_TPT = re.compile(r"typedPointsto\s+(?:\(GF\s*:=\s*GF\)\s+)?([A-Za-z_«»$][\w.'«»$]*)\s")


def perm_kind(tok):
    """'full', 'param' (a fraction that can be 1) or 'ro'."""
    if tok is None or tok == '':
        return 'full'
    t = tok.strip()
    if t == '□':
        return 'ro'
    if t.startswith('{') and t.endswith('}'):
        t = t[1:-1].strip()
    t = t.strip('() ')
    if re.fullmatch(r'#?\s*1|DfracOwn\s+1|DFrac\.own\s+1', t):
        return 'full'
    if re.search(r'DfracDiscarded|DFrac\.discard|\bdiscard\b', t):
        return 'ro'
    m = re.search(r'(\d+)\s*/\s*(\d+)', t)
    if m and int(m.group(1)) < int(m.group(2)):
        return 'ro'
    return 'param'


_TOK = re.compile(r'/-|-/|--|"|\n')


def strip_comments(src):
    """Blank out Lean comments (nested block comments included), keeping line numbers."""
    out, i, depth, n = [], 0, 0, len(src)
    line_comment = False
    instr = False
    for m in _TOK.finditer(src):
        j, t = m.start(), m.group(0)
        if j < i:
            continue
        if instr:
            if t == '"' and src[j - 1] != '\\' or t == '\n':
                instr = False
            if not depth and not line_comment:
                out.append(src[i:m.end()]); i = m.end()
            continue
        if line_comment:
            if t == '\n':
                out.append(re.sub(r'[^\n]', ' ', src[i:j]) + '\n'); i = j + 1; line_comment = False
            continue
        if depth:
            if t == '/-':
                depth += 1
            elif t == '-/':
                depth -= 1
            if t == '\n' or depth == 0 or t in ('/-', '-/'):
                seg = src[i:m.end()]
                out.append(re.sub(r'[^\n]', ' ', seg)); i = m.end()
            continue
        if t == '/-':
            out.append(src[i:j] + '  '); i = m.end(); depth = 1
        elif t == '--':
            out.append(src[i:j]); i = j; line_comment = True
        elif t == '"':
            out.append(src[i:m.end()]); i = m.end(); instr = True
        elif t == '-/':
            pass
    rest = src[i:]
    out.append(re.sub(r'[^\n]', ' ', rest) if depth or line_comment else rest)
    return ''.join(out)


def decls(text):
    """(kind, name, statement text, line) of every declaration of a comment-stripped Lean file: a
    definition's whole text, a theorem's or instance's statement (up to its `:=` or `where`)."""
    cur = None
    out = []

    def close():
        if cur:
            kind, name, lines, ln = cur
            body = '\n'.join(lines)
            if kind in ('theorem', 'lemma', 'instance', 'example'):
                cut = [i for i in (body.find(':='), _where(body)) if i >= 0]
                if cut:
                    body = body[:min(cut)]
            out.append((kind, name, body, ln))

    for i, line in enumerate(text.splitlines(), 1):
        m = LEAN_DECL.match(line)
        if m:
            close()
            cur = (m.group(1), m.group(2) or '-', [line], i)
            continue
        if line[:1] not in ('', ' ', '\t') and (DECL_END.match(line) or not cur):
            close(); cur = None
            continue
        if cur:
            cur[2].append(line)
    close()
    return out


def _where(body):
    m = re.search(r'\swhere\s*$|\swhere\n', body)
    return m.start() if m else -1


# ---------------------------------------------------------------------------------------------- code

CODE_DEF = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(?:private )?def (\S+)')
CODE_STORE = re.compile(r'GoStore[^)]*\)\)\) \(Pair \(App \(Val \(GoInstruction \(StructFieldRef (\S+) go!"unknownFields"')
CODE_METH = re.compile(r'MethodResolve\b[^"\n]*?go!"(\w+)"|@!!\s*go!"(\w+)"')
CODE_FUNC = re.compile(r'FuncResolve\s+([\w.«»]+)')


def is_code(p):
    return re.match(r'^(?:[A-Z][A-Za-z0-9]*/)?Code/.*\.lean$', p) is not None


def is_spec(p):
    return re.match(r'^(?:[A-Z][A-Za-z0-9]*/)?(?:Spec|Proof)/.*\.lean$', p) is not None


def tree_of(p):
    """The tree of a file: '' for the main tree, else its part (`RaftNoAx`, `SpecPlan`, ...)."""
    first = p.split('/', 1)[0]
    return '' if first in ('Code', 'Spec', 'Proof', 'TrustedCode', 'GeneratedProof') else first


def code_pkg(p):
    """The Go package's last path component of a translation file (`…/raftpb.lean`, `…/etcdserverpb/chunk0.lean`)."""
    parts = p[:-5].split('/')
    return parts[-2] if re.fullmatch(r'chunk\d+', parts[-1]) else parts[-1]


def code_scan(sources):
    """The writers of `unknownFields` among the translated functions: (methods by name, the generated
    `PbModel*` ones; functions by (package, name)), and the field lists of the structs that have one."""
    bodies = {}                 # (file, def) -> text
    fields = {}                 # type name (last component) -> fields
    direct = set()
    for p, text in sources:
        if not is_code(p):
            continue
        cur, buf = None, []
        lines = text.splitlines()
        for idx, line in enumerate(lines):
            m = CODE_DEF.match(line)
            if m:
                if cur:
                    bodies[(p, cur)] = '\n'.join(buf)
                cur, buf = m.group(1), []
                fm = re.match(r'(\S+)\.fieldsUnsealed$', cur)
                if fm:
                    fs = set()
                    for l2 in lines[idx + 1:]:
                        if not l2.strip():
                            break
                        fs.update(re.findall(r'FieldDecl go!"(\w+)"', l2))
                    if 'unknownFields' in fs:
                        t = fm.group(1).split('.')[-1]
                        # by package and name (`etcdserverpb.Member`), and by name alone (the union)
                        fields[(code_pkg(p), t)] = fields.get((code_pkg(p), t), set()) | fs
                        fields[t] = fields.get(t, set()) | fs
                continue
            if cur:
                buf.append(line)
                if CODE_STORE.search(line):
                    direct.add((p, cur))
        if cur:
            bodies[(p, cur)] = '\n'.join(buf)

    def name_of(key):
        """('meth', M) for a generated method `T.PbModelM.impl` (called through an interface: any receiver),
        ('lib', (T, M)) for another method, ('func', (pkg, F)) for a function `F.impl`."""
        p, d = key
        d = d[:-5] if d.endswith('.impl') else d
        comps = d.split('.')
        if len(comps) < 2:
            return 'func', (code_pkg(p), comps[-1])
        return ('meth', comps[-1]) if comps[-1].startswith('PbModel') else ('lib', (comps[-2], comps[-1]))

    def calls(key, meth, libm, funcs):
        p, _ = key
        body = bodies[key]
        for m in CODE_METH.finditer(body):
            name = m.group(1) or m.group(2)
            if name in meth or any(name == lm and lt in body[max(0, m.start() - 120):m.end()] for lt, lm in libm):
                return True
        for f in CODE_FUNC.findall(body):
            comps = f.split('.')
            pk = comps[-2] if len(comps) >= 2 else code_pkg(p)
            if (pk, comps[-1]) in funcs:
                return True
        return False

    writers = set(direct)
    meth, libm, funcs = set(), set(), set()
    while True:
        for key in writers:
            k, n = name_of(key)
            {'meth': meth, 'lib': libm, 'func': funcs}[k].add(n)
        new = set()
        for key in bodies:
            p, d = key
            if key in writers or not d.endswith('.impl'):
                continue
            # only protobuf code calls a writer for its unknown fields: the generated methods and protobuf-go
            if not (re.match(r'[\w«»]+\.PbModel\w+\.impl$', d) or '/google_golang_org/protobuf/' in p):
                continue
            if calls(key, meth, libm, funcs):
                new.add(key)
        if not new:
            break
        writers |= new
    return writers, meth, libm, funcs, fields


# ---------------------------------------------------------------------------------------------- specs

# protobuf-go's hidden cells written atomically, to a value fixed by the content (`MarshalIRR.lean`, F2): not
# part of what "the whole struct" means here
HIDDEN = {'state', 'sizeCache'}


def cells_of(text):
    """The field cells a text asserts: (location, type, field, permission token)."""
    cells = []
    for m in CELL_PATH.finditer(text):
        cells.append((m.group(1), m.group(2), m.group(3), m.group(4)))
    for m in CELL_SFR.finditer(text):
        cells.append((m.group(3), m.group(1), m.group(2), m.group(4)))
    for m in CELL_TPT.finditer(text):
        cells.append((m.group(3), m.group(1), m.group(2), m.group(5)))
    return [(l.strip('()'), t.strip('()'), f, (k or '').replace(' ', '')) for (l, t, f, k) in cells]


def blank_cells(text):
    """`text` with its field cells blanked out (a `structFieldRef T f l ↦ v`'s `l ↦` is no whole struct)."""
    for pat in (CELL_TPT, CELL_SFR, CELL_PATH):
        text = pat.sub(lambda m: ' ' * len(m.group(0)), text)
    return text


def uf_cells(own, ctx, fields):
    """The writable `unknownFields` cells of `own` (a text's own cells), each with its verdict against `ctx`
    (the cells of the text and of the definitions it applies): ('whole', detail) when `ctx` asserts every
    field of the struct but the hidden `state`/`sizeCache` on the same location at the same permission,
    else ('need', detail)."""
    out = []
    for loc, ty, f, k in own:
        if f != 'unknownFields' or perm_kind(k) == 'ro':
            continue
        comps = ty.split('.')
        want = fields.get((comps[-2], comps[-1])) if len(comps) >= 2 else None
        want = want if want is not None else fields.get(comps[-1])
        have = {f2 for (l2, t2, f2, k2) in ctx if l2 == loc and t2 == ty and k2 == k}
        if want is not None and (want - HIDDEN) <= have:
            out.append(('whole', f'{loc}.[{ty}] ↦{k}: with every other field ({len(want - HIDDEN) - 1})'))
        else:
            out.append(('need', f'{loc}.[{ty}] ↦{k}: ' + (f'not with {", ".join(sorted(want - HIDDEN - have))}'
                                                         if want is not None else 'fields of the type unknown')))
    return out


BINDERS = re.compile(r'\(([^():]+?)\s*:[^()]*(?:\([^()]*\)[^()]*)*\)|\{[^{}]*\}|\[[^\[\]]*\]|⦃[^⦄]*⦄')


def def_params(body):
    """The explicit parameters of a definition, in order (`(l : Loc) (dq : DFrac) (s2 s3 : GoSlice)`)."""
    head = body.split(':=', 1)[0]
    m = re.match(r'^[^\n]*?(?:def|abbrev)\s+\S+', head)
    head = head[m.end():] if m else head
    out = []
    i = 0
    while True:
        head = head.lstrip()
        m = BINDERS.match(head)
        if not m:
            break
        if m.group(1):
            out += m.group(1).split()
        head = head[m.end():]
    return out


def app_args(text, start):
    """The explicit arguments of an application whose head ends at `start`: identifiers, literals and
    parenthesized groups, skipping named arguments `(x := y)`."""
    args, i, n = [], start, len(text)
    while i < n:
        while i < n and text[i] in ' \t':
            i += 1
        if i >= n:
            break
        c = text[i]
        if c == '(':
            depth, j = 0, i
            while j < n:
                if text[j] == '(':
                    depth += 1
                elif text[j] == ')':
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            g = text[i:j + 1]
            if not re.match(r'\(\s*\w+\s*:=', g):
                args.append(g)
            i = j + 1
            continue
        m = re.match(r"[\w.'«»#$]+", text[i:])
        if not m or m.group(0) in ('with', 'then', 'else', 'fun', 'in'):
            break
        args.append(m.group(0))
        i += m.end()
    return args


def spec_scan(sources, meth, libm, funcs, fields):
    """Every match: (kind, file, decl, verdict, detail)."""
    stmts = []                  # (file, kind, name, body, line)
    defs = collections.defaultdict(dict)   # tree -> name -> (params, body); an `opaque`'s body None
    for p, text in sources:
        if not is_spec(p) or ('unknownFields' not in text and '@!' not in text and 'def ' not in text
                              and 'opaque ' not in text):
            continue
        for kind, name, body, ln in decls(strip_comments(text)):
            stmts.append((p, kind, name, body, ln))
            if kind in ('def', 'abbrev') or kind == 'opaque' and 'IProp' in body.split(':=', 1)[0]:
                d = (def_params(body), body.split(':=', 1)[-1] if kind != 'opaque' else '')
                for key in [name] + ([name.split('.')[-1]] if name.count('.') == 1 else []):
                    defs[tree_of(p)].setdefault(key, d)

    def lookup(tree, key):
        """A definition as the tree's modules see it: its own, else the main tree's (a part imports it;
        `SpecPlan/` imports no proof)."""
        for t in ((tree,) if tree in ('', 'SpecPlan') else (tree, '')):
            if key in defs[t]:
                return defs[t][key]
        return None

    def expand(text, depth=4, seen=(), tree=''):
        """`text` and the bodies of the definitions it applies, parameters replaced by the arguments,
        `depth` deep: (path, text) pairs."""
        out = [('', text)]
        if depth == 0:
            return out
        for m in re.finditer(r"(?<![\w.'])([A-Za-z_][\w.']*)", text):
            ident = m.group(1)
            comps = ident.split('.')
            key = ident if lookup(tree, ident) else (comps[-1] if len(comps) == 2 and comps[0][:1].isupper()
                                                     and lookup(tree, comps[-1]) else None)
            if not key or key in seen or len(key) < 3:
                continue
            params, body = lookup(tree, key)
            args = app_args(text, m.end())
            sub = dict(zip(params, args))
            if sub:
                body = re.sub(r"(?<![\w.'])(" + '|'.join(re.escape(x) for x in sub) + r")(?![\w'])",
                              lambda mm: sub[mm.group(1)].strip('()') if re.fullmatch(r'\([\w.]+\)', sub[mm.group(1)])
                              else sub[mm.group(1)], body)
            out += [((key + ': ' + n) if n else key, t) for n, t in expand(body, depth - 1, seen + (key,), tree)]
        return out

    def ctx_cells(parts):
        return [c for _, t in parts for c in cells_of(t)]

    def pre_verdict(pre, targets, tree, binders, preds=frozenset()):
        """Of a writer's precondition, expanded through the definitions it applies: 'whole' (it owns a whole
        struct of the call's receiver or arguments: a points-to, or every field but the hidden ones), 'ro'
        (no writable `unknownFields` in it: the call can write only the unknown fields of memory it
        allocates), or 'need' (a writable `unknownFields` without its struct, or ownership the check cannot
        see: an `opaque` predicate, or a predicate of a variable, `I.data.roC`, `P.hsIn`)."""
        parts = expand(pre, tree=tree)
        ctx = ctx_cells(parts)
        for n, t in parts:
            for m in list(WHOLE.finditer(blank_cells(t))) + list(WHOLE_TPT.finditer(blank_cells(t))):
                # a whole struct of the call's receiver or of one of its arguments
                if not targets or m.group(1).strip('«»') in targets:
                    return 'whole', (n + ': ' if n else '') + m.group(0).strip()
        ufs = [(v, (n + ': ' if n else '') + d) for n, t in parts for v, d in uf_cells(cells_of(t), ctx, fields)]
        bad = [d for v, d in ufs if v == 'need']
        if bad:
            return 'need', 'a writable unknownFields without its struct: ' + bad[0]
        if ufs:
            return 'whole', ufs[0][1]
        hidden = set()
        for n, t in parts:
            for m in re.finditer(r"(?<![\w.'])([A-Za-z_][\w']*)\.([\w.']+)", t):
                if m.group(1) in binders:
                    hidden.add(m.group(0))
            for ident in re.findall(r"(?<![\w.'])([A-Za-z_][\w.']*)", t):
                if ident in preds:
                    hidden.add(ident + ' (a predicate variable)')
                d = lookup(tree, ident)
                if d is not None and d[1] == '':
                    hidden.add(ident + ' (opaque)')
        if hidden:
            return 'need', 'ownership the check cannot see: ' + ', '.join(sorted(hidden))
        return 'ro', 'no writable unknownFields in the pre (' + \
            ('its struct cells read-only or exported only' if ctx else 'no struct cell') + ')'

    results = []
    for p, kind, name, body, ln in stmts:
        opens = [m.start() for m in re.finditer(r'\{\{', body)]
        if opens:
            # 2. every Hoare triple `{{ pre }} call {{ post }}`
            for i, o in enumerate(opens):
                c = body.find('}}', o)
                if c < 0:
                    break
                if i % 2 == 1 and body.rfind('}}', 0, o) > opens[i - 1]:
                    pass
                pre = body[o + 2:c]
                nxt = opens[i + 1] if i + 1 < len(opens) else len(body)
                call = body[c + 2:nxt]
                if not re.search(r'@!|\(App |\(Val ', call):
                    continue            # a post, not a pre
                end = body.find('}}', nxt) if nxt < len(body) else -1
                post = body[nxt + 2:end] if end > 0 else ''
                calls = set()
                for m in re.finditer(r'@!!\s*go!"(\w+)"', call):
                    if m.group(1) in meth:
                        calls.add(m.group(1))
                    for lt, lm in libm:
                        if m.group(1) == lm and lt in call[max(0, m.start() - 120):m.start()]:
                            calls.add(f'{lt}.{lm}')
                for f in re.findall(r'@!\s*\(?([\w.«»]+)', call):
                    comps = f.split('.')
                    if len(comps) >= 2 and (comps[-2], comps[-1]) in funcs:
                        calls.add(f)
                if calls:
                    # the call's receiver and arguments: every identifier of the call but the callee's path
                    # and the method and type names
                    bare = re.sub(r'go!"\w+"|@!\s*\(?[\w.«»]+|[\w.]+\.ty\b|go\.GoType\.\w+', ' ', call)
                    targets = {x.strip('«»') for x in re.findall(r"[\w«»$']+", bare)}
                    # the variables whose projections are predicates: of a type over the ghost functors
                    # (`I : PbTypeC GF`, `P : WalPbIn GF`) or over such a variable (`O : PbOwned I`)
                    # and the predicate variables (`HsO : Loc → HardStateM → IProp GF`)
                    binders, preds = set(), set()
                    for names, ty in re.findall(r"[(⦃{]\s*((?:[\w']+\s+)*[\w']+)\s*:(?!=)\s*([^()⦄}]*)", body):
                        if re.search(r'\bGF\b', ty) or set(re.findall(r"[\w']+", ty)) & binders:
                            binders |= set(names.split())
                        if re.search(r'\bIProp\b', ty):
                            preds |= set(names.split())
                    v, ev = pre_verdict(pre, targets, tree_of(p), binders, preds)
                    results.append(('spec', p, name, v, f'{", ".join(sorted(calls))}; {ev}'))
                else:
                    # a triple of another call that holds a writable unknownFields without its struct
                    # could state a write of it (an axiom could; a proof could not, but the check reads text)
                    for part in (pre, post):
                        own = cells_of(part)
                        if not any(f == 'unknownFields' and perm_kind(k) != 'ro' for (_, _, f, k) in own):
                            continue
                        ctx = ctx_cells(expand(part, tree=tree_of(p)))
                        for v, d in uf_cells(own, ctx, fields):
                            results.append(('cell', p, name, v, d))
        # 4. the instances of the generic predicates a writer's spec takes (`PbType.blank`, `PbOwned.anyC`,
        # `PbMergeC.dst`, #101 item 7): each a whole struct, so that the generic specs over them (allowed by
        # name) own the whole struct
        for m in re.finditer(r'^\s+(blank|anyC|dst)\b[^:\n]*:=\s*(.+)$', body, re.M):
            if m.group(1) == 'dst' and 'PbMergeC' not in body:
                continue  # a `dst` field of another structure
            parts = expand(m.group(2), tree=tree_of(p))
            w = next((x.group(0).strip() for _, t in parts for x in
                      list(WHOLE.finditer(blank_cells(t))) + list(WHOLE_TPT.finditer(blank_cells(t)))), None)
            results.append(('inst', p, name, 'whole' if w else 'need',
                            f'{m.group(1)} := {m.group(2).strip()[:60]}: ' + (w or 'no whole-struct points-to')))
        if not opens and kind == 'axiom':
            # 3. an axiom without a triple (an entailment): its writable unknownFields cells
            own = cells_of(body)
            if not any(f == 'unknownFields' and perm_kind(k) != 'ro' for (_, _, f, k) in own):
                continue
            ctx = ctx_cells(expand(body, tree=tree_of(p)))
            for v, d in uf_cells(own, ctx, fields):
                results.append(('cell', p, name, v, d))
    return results


# ---------------------------------------------------------------------------------------------- main

def git_sources():
    out = subprocess.run(['git', 'ls-files', '*.lean'], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    for p in out.splitlines():
        if p.startswith('old/') or not (is_code(p) or is_spec(p)):
            continue
        try:
            yield p, (ROOT / p).read_text()
        except (OSError, UnicodeDecodeError):
            continue


def allowed(path=ALLOW):
    out = {}
    for line in pathlib.Path(path).read_text().splitlines():
        line = line.split('#', 1)[0].strip()
        if not line:
            continue
        k, p, d, n = line.split()
        out[(k, p, d)] = int(n)
    return out


_EPB = 'Spec/go_etcd_io/etcd/api/v3/etcdserverpb/'
SENTINELS = [
    # the walk's F1: the model's merge and decoding of a request's messages take the whole struct
    ('spec', _EPB + 'RangeRequest__PbModelMergeFrom.lean', 'RangeRequest.PbModelMergeFrom.spec', 'whole'),
    ('spec', _EPB + 'RangeRequest__PbModelDecodeField.lean', 'RangeRequest.PbModelDecodeField.spec', 'whole'),
    ('spec', _EPB + 'InternalRaftRequest__PbModelMergeFrom.lean', 'InternalRaftRequest.PbModelMergeFrom.spec', 'whole'),
    ('spec', _EPB + 'InternalRaftRequest__PbModelDecodeField.lean', 'InternalRaftRequest.PbModelDecodeField.spec',
     'whole'),
    # a clone reads a frozen message and writes the one it allocates
    ('spec', 'Spec/go_etcd_io/etcd/api/v3/authpb/Permission__PbModelClone.lean', 'Permission.PbModelClone.spec', 'ro'),
    # proto.Unmarshal into an owned message: generic, allowed, its instances checked
    ('spec', 'Spec/google_golang_org/protobuf/proto/UnmarshalPbReuse.lean', 'proto.UnmarshalPbReuse.spec', 'need'),
    ('inst', 'Proof/go_etcd_io/etcd/api/v3/authpb/PbPermission.lean', 'pbPermO', 'whole'),
    ('inst', 'Proof/go_etcd_io/etcd/api/v3/authpb/PbPermission.lean', 'pbPermM', 'whole'),
]


def check(sources, allow, verbose=False, out=print, sentinels=()):
    sources = list(sources)
    writers, meth, libm, funcs, fields = code_scan(sources)
    res = spec_scan(sources, meth, libm, funcs, fields)
    need = collections.Counter((k, p, d) for (k, p, d, v, _) in res if v == 'need')
    lost = [x for x in sentinels if not any(r[:4] == x for r in res)]
    for k, p, d, v in lost:
        out(f'ufwrite: no longer sees {k} {p} {d} as {v} (SENTINELS): the matching lost a spec it must check')
    if verbose:
        out(f'writers: {len(writers)} translated functions; generated methods {sorted(meth)}; protobuf-go methods '
            f'{sorted(".".join(m) for m in libm)}; functions {sorted(".".join(f) for f in funcs)}')
        for k, p, d, v, det in sorted(res):
            out(f'{k} {v} {p} {d}: {det}')
    bad = [(key, n) for key, n in sorted(need.items()) if n > allow.get(key, 0)]
    stale = [key for key in sorted(allow) if key not in need]
    for (k, p, d), n in bad:
        what = [det for (k2, p2, d2, v, det) in res if (k2, p2, d2) == (k, p, d) and v == 'need']
        out(f'ufwrite: {k} {p} {d} ({n}, allowed {allow.get((k, p, d), 0)}): can write unknownFields without '
            f'owning the whole struct: {"; ".join(what)}. Own the whole struct in its pre, or review it against '
            'MarshalIRR.lean\'s F1 and add it to etc/ufwrite-allow.txt with the reason')
    for k, p, d in stale:
        out(f'ufwrite: allowed but gone (remove from etc/ufwrite-allow.txt): {k} {p} {d}')
    nspec = sum(1 for r in res if r[0] == 'spec')
    ncell = sum(1 for r in res if r[0] == 'cell')
    if bad or stale or lost:
        out('ufwrite: FAILED')
        return 1, res
    by = collections.Counter((k, v) for (k, _, _, v, _) in res)
    out(f'ufwrite: ok, {len(writers)} translated writers of unknownFields; {nspec} writer triples '
        f'({by["spec", "whole"]} whole struct, {by["spec", "ro"]} nothing writable, {by["spec", "need"]} allowed), '
        f'{ncell} writable cells in other triples or axioms ({by["cell", "whole"]} with their struct), '
        f'{by["inst", "whole"]} instances whole; {len(sentinels)} sentinels seen (etc/ufwrite-allow.txt)')
    return 0, res


SELF_CODE = '''
noncomputable def M.fieldsUnsealed [GooseExts] [GoGlobalContext] : List go.field_decl :=
  [(go.field_decl.FieldDecl go!"state" X.ty),
(go.field_decl.FieldDecl go!"Key" (go.GoType.SliceType go.byte)),
(go.field_decl.FieldDecl go!"unknownFields" U.ty),
(go.field_decl.FieldDecl go!"sizeCache" S.ty)]

noncomputable def M.PbModelMergeFrom.impl [GooseExts] [GoGlobalContext] : val :=
  (App (Val (GoInstruction (GoStore U.ty))) (Pair (App (Val (GoInstruction (StructFieldRef M.ty go!"unknownFields"))) (Var "m")) (Var "$r0")))

noncomputable def M.PbModelMerge.impl [GooseExts] [GoGlobalContext] : val :=
  (App (Val (Var "m" @!! go!"PbModelMergeFrom")) (Var "src"))
'''
SELF_PB = '''
noncomputable def Merge.impl [GooseExts] [GoGlobalContext] : val :=
  (App (Val (Var "dst" @!! go!"PbModelMerge")) (Var "src"))
'''
SELF_DEFS = '''
def mWhole (l : Loc) : IProp GF := iprop(∃ v : pkg.M, l ↦ v ∗ v.unknownFields' ↦* [])
def mFields (l : Loc) (dq : DFrac) : IProp GF :=
  iprop(∃ a b c d, l.[pkg.M, go!"state"] ↦{dq} a ∗ l.[pkg.M, go!"Key"] ↦{dq} b ∗
    l.[pkg.M, go!"unknownFields"] ↦{dq} c ∗ l.[pkg.M, go!"sizeCache"] ↦{dq} d)
def mUfRo (l : Loc) : IProp GF := iprop(∃ us, l.[pkg.M, go!"unknownFields"] ↦□ us)
'''
SELF_CASES = [
    # (name, spec text, the verdicts wanted: set of (kind, verdict))
    ('a writer whose pre owns the whole struct, through a predicate', '''
abbrev M.PbModelMergeFrom.spec : Prop :=
  ∀ l src, {{ mWhole l }} (App (Val (l @!! go!"PbModelMergeFrom")) (Val #src)) {{ RET #(); mWhole l }}
''', {('spec', 'whole')}),
    ('a caller of the writer (found by the fixpoint), its pre a points-to written there', '''
abbrev M.PbModelMerge.spec : Prop :=
  ∀ l src v, {{ l ↦ v }} (App (Val (l @!! go!"PbModelMerge")) (Val #src)) {{ RET #(); ∃ v', l ↦ v' }}
''', {('spec', 'whole')}),
    ('a writer whose pre owns every field at one fraction, through a predicate applied to its arguments', '''
abbrev M.PbModelMergeFrom.spec : Prop :=
  ∀ m src dq, {{ mFields (GF := GF) m dq }} (App (Val (m @!! go!"PbModelMergeFrom")) (Val #src)) {{ RET #(); True }}
''', {('spec', 'whole')}),
    ('a writer whose pre is read-only (writes only what it allocates)', '''
abbrev M.PbModelClone.spec : Prop :=
  ∀ l, {{ mUfRo l ∗ l.[pkg.M, go!"Key"] ↦□ k }} (App (Val (l @!! go!"PbModelMerge")) (Val #())) {{ RET #(); True }}
''', {('spec', 'ro')}),
    ('VIOLATION: proto.Merge with the unknown fields alone', '''
axiom proto.MergeUf.spec : ∀ dst src us, {{ dst.[pkg.M, go!"unknownFields"] ↦ us ∗ src.[pkg.M, go!"Key"] ↦□ k }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Merge)) (Val #dst)) (Val #src))
  {{ RET #(); ∃ us', dst.[pkg.M, go!"unknownFields"] ↦ us' }}
''', {('spec', 'need')}),
    ('VIOLATION: a writer whose pre has the unknown fields alone, through a predicate', '''
def mUfOnly (p : Loc) : IProp GF := iprop(∃ us, structFieldRef pkg.M go!"unknownFields" p ↦ us)
abbrev M.PbModelMergeFrom.spec : Prop :=
  ∀ l src, {{ mUfOnly l ∗ mFields l DFrac.discard }} (App (Val (l @!! go!"PbModelMergeFrom")) (Val #src)) {{ RET #(); True }}
''', {('spec', 'need')}),
    ('VIOLATION: a typedPointsto of the unknown fields at a fraction variable, the rest read-only', '''
abbrev M.PbModelDecodeField.spec : Prop :=
  ∀ l v dq, {{ typedPointsto (structFieldRef pkg.M go!"unknownFields" l) v.unknownFields' dq ∗ l.[pkg.M, go!"Key"] ↦□ k }}
    (App (Val (l @!! go!"PbModelMergeFrom")) (Val #src)) {{ RET #(); True }}
''', {('spec', 'need')}),
    ('VIOLATION: an axiom of another function that can change the unknown fields alone', '''
axiom other.F.spec : ∀ l us, {{ l.[pkg.M, go!"unknownFields"] ↦ us }} (App (Val (@! other.F)) (Val #l))
  {{ RET #(); ∃ us', l.[pkg.M, go!"unknownFields"] ↦ us' }}
''', {('cell', 'need')}),
    ('a triple of another function holding every field: whole', '''
abbrev other.G.spec : Prop := ∀ l dq, {{ mFields l dq }} (App (Val (@! other.G)) (Val #l)) {{ RET #(); mFields l dq }}
theorem mFields_split (l : Loc) (dq : DFrac) : mFields l dq ⊢ mFields l dq := by
  iintro H; l.[pkg.M, go!"unknownFields"] ↦ us
''', set()),
    ('an instance whose blank owns the whole struct', '''
def pbMM : PbModelC GF where
  blank l := iprop(l ↦ (zero_val pkg.M))
''', {('inst', 'whole')}),
    ('a merge instance whose dst owns the whole struct', '''
def pbMMerge : PbMergeC pbMC where
  dst l c := iprop(∃ v, l ↦ v)
''', {('inst', 'whole')}),
    ('VIOLATION: a merge instance whose dst owns the unknown fields alone', '''
def pbMMerge : PbMergeC pbMC where
  dst := mUfRo
''', {('inst', 'need')}),
    ('VIOLATION: an instance whose anyC owns the unknown fields alone', '''
def pbMO : PbOwned pbMC where
  anyC := mUfRo
''', {('inst', 'need')}),
    ('a comment and a proof body are not statements', '''
/-- {{ l.[pkg.M, go!"unknownFields"] ↦ us }} (App (Val (@! google_golang_org.protobuf.proto.Merge)) l) -/
theorem foo (l : Loc) : True := by
  have : {{ l.[pkg.M, go!"unknownFields"] ↦ us }} (App (Val (@! google_golang_org.protobuf.proto.Merge)) (Val #l)) {{ True }} := sorry
-- l.[pkg.M, go!"unknownFields"] ↦ us
''', set()),
]


def selftest():
    failed = 0
    srcs0 = [('Code/pkg.lean', SELF_CODE), ('Code/google_golang_org/protobuf/proto.lean', SELF_PB)]
    # the defs file alone: its fields predicate is whole, the read-only one is not counted
    for name, text, want in [('the shared definitions', '', set())] + SELF_CASES:
        srcs = srcs0 + [('Proof/pkg/Defs.lean', SELF_DEFS), ('Spec/pkg/X.lean', text)]
        st, res = check(srcs, {}, out=lambda s: None)
        got = {(k, v) for (k, p, d, v, _) in res if p == 'Spec/pkg/X.lean'}
        defs_ok = all(v == 'whole' for (k, p, d, v, _) in res if p == 'Proof/pkg/Defs.lean')
        ok = got == want and defs_ok and (st == 1) == any(v == 'need' for (_, v) in want)
        failed += not ok
        print(f"ufwrite selftest: {'ok  ' if ok else 'FAIL'} {name}" + ('' if ok else f': got {sorted(got)}, want {sorted(want)}, defs whole {defs_ok}, status {st}'))
    # the allow list admits a listed violation, and refuses one above its count
    srcs = srcs0 + [('Proof/pkg/Defs.lean', SELF_DEFS), ('Spec/pkg/X.lean', SELF_CASES[4][1])]
    st, _ = check(srcs, {('spec', 'Spec/pkg/X.lean', 'proto.MergeUf.spec'): 1}, out=lambda s: None)
    ok = st == 0
    failed += not ok
    print(f"ufwrite selftest: {'ok  ' if ok else 'FAIL'} an allowed entry passes")
    st, _ = check(srcs, {('spec', 'Spec/pkg/X.lean', 'proto.MergeUf.spec'): 1, ('spec', 'Spec/pkg/X.lean', 'gone'): 1},
                  out=lambda s: None)
    ok = st == 1
    failed += not ok
    print(f"ufwrite selftest: {'ok  ' if ok else 'FAIL'} a stale entry fails")
    st, _ = check(srcs, {('spec', 'Spec/pkg/X.lean', 'proto.MergeUf.spec'): 1}, out=lambda s: None,
                  sentinels=[('spec', 'Spec/pkg/Y.lean', 'M.PbModelMergeFrom.spec', 'whole')])
    ok = st == 1
    failed += not ok
    print(f"ufwrite selftest: {'ok  ' if ok else 'FAIL'} a lost sentinel fails")
    n = len(SELF_CASES) + 4
    print(f"ufwrite selftest: {'ok' if not failed else 'FAILED'} ({n - failed}/{n} cases)")
    return 1 if failed else 0


def main(argv):
    if '--selftest' in argv:
        return selftest()
    st, _ = check(git_sources(), allowed(), verbose='--list' in argv, sentinels=SENTINELS)
    return st


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))

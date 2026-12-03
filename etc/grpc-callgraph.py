#!/usr/bin/env python3
"""Static call graph over the GooseLang translation (Lean `Code/`), to find, from an entry function,
the reachable callees that have no FuncUnfold/MethodUnfold (names-only: `functions f` unconstrained),
the stuck() call sites reached, and the interface (dynamic) calls.

usage: etc/grpc-callgraph.py ROOT ENTRY... [--stop NAME...]
ENTRY: 'pkg.F' or 'pkg.T.M' / 'pkg.*T.M' in Lean namespace form (google_golang_org.grpc.NewClient)
Environment: CHA=1 adds every grpc method of an interface call's name (class-hierarchy expansion);
SHOWREACH=1 lists the reachable functions; PATHTO=F,... prints a call chain to each.

`--axiomatized` (with `--check`: exit 1 if any) also lists the axiomatized types (goose's `opaque
T.underlying`, `sorry -- axiomatized type` in GeneratedProof) that the reachable functions' bodies name,
directly or through the fields of the struct types they name (G0's gate, `notes/grpc-model-proof-plan.md`
§8). Static and over-approximate (a type named on an unreached branch counts).

Written for the inventory of grpc's core axioms against the translated model
(`notes/axiom-review/grpc-g0-inventory.md`, 2026-12-02). The gate's command (without CHA, whose
expansion adds the compression paths' gzip types: stuck-excluded) is in that plan's §8.
"""
import os, re, sys, json, glob, collections

ROOT = sys.argv[1]
args = sys.argv[2:]
AXCHECK = '--axiomatized' in args
CHECK = '--check' in args
args = [a for a in args if a not in ('--axiomatized', '--check')]
stops = set()
if '--stop' in args:
    i = args.index('--stop'); stops = set(args[i+1:]); args = args[:i]
entries = args

files = []
for base in [ROOT, os.path.join(ROOT, '.lake/packages/perennial/Perennial')]:
    for sub in ['Code', 'TrustedCode', 'Net/Code', 'Net/TrustedCode']:
        files += glob.glob(os.path.join(base, sub, '**/*.lean'), recursive=True)

impl_body = {}      # qualified impl name (ns.X.impl) -> body text
func_unfold = set()   # qualified function name
meth_unfold = {}      # (qualified type, ptr?, method) -> impl qualified
iface_types = set()
func_unfold_impl = {}

def qual(ns, name):
    if name.startswith('_root_.Perennial.'):
        return name[len('_root_.Perennial.'):]
    if name.startswith('_root_.'):
        return name[len('_root_.'):]
    return ns + '.' + name

typ_re = r'(\(go\.GoType\.PointerType [\w\.]+\.ty\)|[\w\.]+\.ty)'
def parse_type(ns, t):
    ptr = t.startswith('(go.GoType.PointerType')
    if ptr:
        t = t[len('(go.GoType.PointerType '):-1]
    t = t[:-3]  # strip .ty
    return (qual(ns, t), ptr)

for f in files:
    try:
        lines = open(f).read().split('\n')
    except Exception:
        continue
    nsstack = []
    cur = None; buf = []
    def flush():
        global cur, buf
        if cur:
            impl_body[cur] = '\n'.join(buf)
        cur = None; buf = []
    for ln in lines:
        m = re.match(r'^namespace (\S+)', ln)
        if m:
            flush(); nsstack.append(m.group(1)); continue
        m = re.match(r'^end (\S+)', ln)
        if m and nsstack and nsstack[-1] == m.group(1):
            flush(); nsstack.pop(); continue
        ns = '.'.join(nsstack[1:]) if nsstack and nsstack[0] == 'Perennial' else '.'.join(nsstack)
        m = re.match(r'^(?:noncomputable )?def ([\w\.«»]+)\.impl\b', ln)
        if m:
            flush(); cur = qual(ns, m.group(1)); buf = [ln]; continue
        if re.match(r'^(noncomputable |@\[|def |class |instance |theorem |abbrev |structure |attribute )', ln):
            flush()
        if cur is not None:
            buf.append(ln)
        m = re.search(r'FuncUnfold ([\w\.«»]+) \[[^\]]*\] ([\w\.«»]+)', ln)
        if m:
            func_unfold.add(qual(ns, m.group(1)))
        m = re.search(r'MethodUnfold ' + typ_re + r' go!"(\w+)" ([\w\.«»]+)', ln)
        if m:
            t, p = parse_type(ns, m.group(1))
            meth_unfold[(t, p, m.group(2))] = re.sub(r'\.impl$','',qual(ns, m.group(3)))
        m = re.match(r'^@\[reducible\] noncomputable def ([\w\.]+)\.underlying .*', ln)
        if m:
            pend = qual(ns, m.group(1))
            iface_pending = pend
        else:
            iface_pending = None
        if 'InterfaceType' in ln and ln.strip().startswith('(go.GoType.InterfaceType'):
            pass
    flush()

under_alias={}; ty_alias={}
# interface detection: second pass with simple regex over files
for f in files:
    try:
        txt = open(f).read()
    except Exception:
        continue
    nsm = re.findall(r'^namespace (\S+)', txt, re.M)
    ns = [n for n in nsm if n not in ('Perennial', 'pkg_id')]
    ns = ns[0] if ns else ''
    for m in re.finditer(r'def ([\w\.]+)\.underlying [^\n]*\n\s*\(go\.GoType\.InterfaceType', txt):
        iface_types.add(qual(ns, m.group(1)))
    for m in re.finditer(r'def ([\w\.]+)\.underlying [^\n]*\n\s*([\w\.]+)\.underlying\s*\n', txt):
        under_alias[qual(ns, m.group(1))] = qual(ns, m.group(2))
    for m in re.finditer(r'def ([\w\.]+)\.ty [^\n]*\n\s*([\w\.]+)\.ty\s*\n', txt):
        ty_alias[qual(ns, m.group(1))] = qual(ns, m.group(2))

for _ in range(5):
    for a,b in list(under_alias.items()):
        if b in iface_types: iface_types.add(a)
# method impls by (type, method) for CHA
meths_by_name = collections.defaultdict(list)
for (t, p, mname), impl in meth_unfold.items():
    meths_by_name[mname].append((t, p, impl))

def ns_of_impl(name):
    # impl name like google_golang_org.grpc.ClientConn.Invoke -> namespace guess: longest prefix
    return name

cha_prefix = 'google_golang_org.grpc'

def callees(implname):
    body = impl_body.get(implname, '')
    # namespace = implname minus function (and type) parts; use the package namespace known from impl
    out = []
    pkgns = implname.rsplit('.', 1)[0]
    # if a method, strip type too: we detect by checking qual names exist
    for m in re.finditer(r'FuncResolve ([\w\.«»]+) \[', body):
        n = m.group(1)
        if n.startswith('go.') or n.startswith('_root_.Perennial.go.'):
            continue
        out.append(('F', n))
    for m in re.finditer(r'MethodResolve ' + typ_re + r' go!"(\w+)"', body):
        out.append(('M', m.group(1), m.group(2)))
    return out

pkgs = set()
for k in impl_body:
    pkgs.add(k.rsplit('.', 1)[0])

def resolve_ns(implname, n):
    if n.startswith('_root_.'):
        return qual('', n)
    # try namespaces: strip components of implname
    parts = implname.split('.')
    for i in range(len(parts) - 1, 0, -1):
        cand = '.'.join(parts[:i]) + '.' + n
        if cand in impl_body or cand in func_unfold:
            return cand
    return '.'.join(parts[:-1]) + '.' + n  # best guess

seen = set(); work = list(entries); parent = {}
names_only = collections.defaultdict(set)
dyn = collections.defaultdict(set)
stuck_sites = collections.defaultdict(int)
edges = collections.defaultdict(set)
while work:
    e = work.pop()
    if e in seen or e in stops:
        continue
    seen.add(e)
    if e not in impl_body:
        names_only[e].add('(entry)')
        continue
    for c in callees(e):
        if c[0] == 'F':
            q = resolve_ns(e, c[1])
            if q.endswith('.stuck'):
                stuck_sites[e] += 1
                continue
            edges[e].add(q)
            if q in func_unfold and q in impl_body:
                parent.setdefault(q, e); work.append(q)
            elif q in impl_body:
                parent.setdefault(q, e); work.append(q)
            else:
                names_only[q].add(e)
        else:
            parts = e.split('.')
            t = None
            for i in range(len(parts) - 1, 0, -1):
                tp = c[1]
                ptr = tp.startswith('(go.GoType.PointerType')
                tt = tp[len('(go.GoType.PointerType '):-1] if ptr else tp
                tt = tt[:-3]
                cand = qual('.'.join(parts[:i]), tt) if not tt.startswith('_root_') else qual('', tt)
                while cand in ty_alias: cand = ty_alias[cand]
                if any(k[0] == cand for k in meth_unfold) or cand in iface_types:
                    t = (cand, ptr); break
            if t is None:
                tt = c[1]
                names_only['?type ' + tt + '.' + c[2]].add(e)
                continue
            if t[0] in iface_types:
                dyn[t[0] + '.' + c[2]].add(e)
                # CHA within grpc packages
                for (ct, cp, impl) in meths_by_name[c[2]]:
                    if os.environ.get('CHA') and ct.startswith(cha_prefix):
                        edges[e].add(impl); parent.setdefault(impl, e)
                        work.append(impl)
                continue
            impl = meth_unfold.get((t[0], t[1], c[2])) or meth_unfold.get((t[0], False, c[2]))
            if impl is None:
                names_only[('*' if t[1] else '') + t[0] + '.' + c[2]].add(e)
            else:
                edges[e].add(impl); parent.setdefault(impl, e)
                work.append(impl)

def short(s):
    return s.replace('google_golang_org.grpc', 'grpc')

print('# entries:', entries)
print('# reachable impls:', len(seen))
print('## stuck() call sites reached (function: count)')
for k, v in sorted(stuck_sites.items()):
    print('  ', short(k), v)
print('## names-only callees (no unfold) <- callers')
for k, v in sorted(names_only.items()):
    print('  ', short(k), '<-', ', '.join(sorted(short(x) for x in v))[:300])
print('## interface calls (dynamic) <- callers')
for k, v in sorted(dyn.items()):
    print('  ', short(k), '<-', ', '.join(sorted(short(x) for x in v))[:200])
if os.environ.get('SHOWREACH'):
    print('## reachable')
    for s in sorted(seen):
        print('  ', short(s))

for t in os.environ.get('PATHTO','').split(','):
    if not t: continue
    chain=[t]
    while chain[-1] in parent and len(chain)<60: chain.append(parent[chain[-1]])
    print('## path to', short(t), ':', ' <- '.join(short(c) for c in chain))


if AXCHECK:
    # axiomatized types and struct field types, by qualified name
    axioms = set(); fields = {}
    for f in files:
        try:
            txt = open(f).read()
        except Exception:
            continue
        nsm = [n for n in re.findall(r'^namespace (\S+)', txt, re.M) if n not in ('Perennial', 'pkg_id')]
        ns = nsm[0] if nsm else ''
        for m in re.finditer(r'^opaque ([\w\.«»]+)\.underlying\b', txt, re.M):
            axioms.add(qual(ns, m.group(1)))
        for m in re.finditer(r'def ([\w\.«»]+)\.fieldsUnsealed [^\n]*\n((?:[ \t]+[^\n]*\n)+)', txt):
            fields[qual(ns, m.group(1))] = (ns, m.group(2))
    tyref = re.compile(r'((?:_root_\.Perennial\.)?[\w«»]+(?:\.[\w«»]+)*)\.ty\b')
    def resolve_ty(ctx_ns, n):
        if n.startswith('_root_.'):
            return qual('', n)
        parts = ctx_ns.split('.')
        for i in range(len(parts), 0, -1):
            cand = '.'.join(parts[:i]) + '.' + n
            if cand in axioms or cand in fields or cand in ty_alias:
                return cand
        return n
    named = {}   # type -> where it was first named
    work = []
    for e in seen:
        ctx_ns = e.rsplit('.', 1)[0]
        for m in tyref.finditer(impl_body.get(e, '')):
            t = resolve_ty(ctx_ns, m.group(1))
            while t in ty_alias: t = ty_alias[t]
            if t not in named:
                named[t] = e; work.append(t)
    while work:
        t = work.pop()
        if t not in fields:
            continue
        ns, body = fields[t]
        for m in tyref.finditer(body):
            u = resolve_ty(ns, m.group(1))
            while u in ty_alias: u = ty_alias[u]
            if u not in named:
                named[u] = 'field of ' + t; work.append(u)
    bad = sorted(t for t in named if t in axioms)
    print('## axiomatized types named on the path (type <- first use):', len(bad))
    for t in bad:
        print('  ', short(t), '<-', short(named[t]))
    if CHECK and bad:
        sys.exit(1)

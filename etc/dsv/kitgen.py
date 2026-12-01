#!/usr/bin/env python3
"""kitgen: a dsverify kit's generated plumbing, from the `KITGEN` section of its kit file
`etc/dsv/<kit>.py` (notes/dsv-kitgen.md; etc/dsv/README.md, "Adding a kit").

Usage:
  etc/dsv/kitgen.py [KIT ...]              write the generated files (default: every kit with KITGEN)
  etc/dsv/kitgen.py --check [KIT ...]      write nothing; exit 1 if a generated file differs
  etc/dsv/kitgen.py --audit KIT            print what a reader of the kit's statement must check
  etc/dsv/kitgen.py --scaffold KIT         write the hand-written files' starting points, if absent
  etc/dsv/kitgen.py --list [KIT ...]       print the generated files
  etc/dsv/kitgen.py --export-challenge DIR KIT   the kit as a challenge for a proving run (none of
                                           its proofs; --no-skill, --skill-from REV, --code-changes),
                                           the lab's files in DIR.lab; then the leak check. Its
                                           statement is the KitLibs variant, with the agent's empty
                                           KitLibs.lean, a KitLibsLinked.lean stub and kitlibs-check's
                                           conf (notes/dsv-kitlibs-check.md)
  etc/dsv/kitgen.py --leak-check DIR KIT   the leak check of an exported tree
  --no-codecs                              do not run the codec generators (they run Go)

Generated, committed, and checked by `--check` in etc/gates.sh (each file carries a header naming
this script and the kit file):
  Go    examples/.../<kitpkg>/cmd/<n>/main.go    every machine's command
        examples/.../<kitpkg>/kit_gen.go         the constants and addresses (`go_consts`)
        the codecs, by their generators (models/net/rpc/rpcgen.py, models/json/jsongen.py,
        models/protobuf/pbgen.py; `--check` is passed through)
  Lean  Dsverify/Spec/<pkg>/TopLevelRobustness.lean   the statement (`statement`)
        Dsverify/Proof/<pkg>/TopLevelDefs.lean        boot, system, addresses (`defs`)
        Dsverify/Proof/<pkg>/TopLevelRobustness.lean  the statement's proof (`proof`)
        Dsverify/Proof/<pkg>/Mains.lean               every command's `wp_main` (`mains`)
        Dsverify/Proof/<pkg>/BootTable.lean, BootCmdsLinked.lean   a first-run boot (`boot`)

This script is untrusted: a reader audits the files it writes (`--audit`), never the script. It is
not a kit file (etc/goose.py's `dsv_kits` skips it).
"""
import argparse
import importlib.util
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DSV = os.path.join(ROOT, 'etc', 'dsv')
ME = 'etc/dsv/kitgen.py'

CODEC_GEN = {'rpc': 'models/net/rpc/rpcgen.py', 'json': 'models/json/jsongen.py',
             'pb': 'models/protobuf/pbgen.py'}


# ---------------------------------------------------------------------------------------------
# The kits and their machines

def load_kits():
    """The kit files `etc/dsv/*.py` with a `KITGEN` section, by name (as goose.dsv_kits loads
    them: name order, files starting with `_`, this script, the experiment scripts' proxy.py and the
    run-analysis scripts skipped)."""
    out = {}
    for f in sorted(os.listdir(DSV)):
        if not f.endswith('.py') or f.startswith('_') or f in ('kitgen.py', 'proxy.py', 'tokens.py',
                                                                'backtrack.py', 'parallel.py', 'compare.py'):
            continue
        spec = importlib.util.spec_from_file_location('kitgen_kit_' + f[:-3], os.path.join(DSV, f))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        if hasattr(m, 'KITGEN'):
            out[f[:-3]] = m.KITGEN
    return out


class Machine:
    """One machine of the deployment: its command `n`, Go id `id` (None for the driver, command `orch`),
    index `i` in `system`, index `k` within its role, and its role's configuration."""

    def __init__(self, role, ident, i, k, pkg):
        self.role, self.id, self.i, self.k, self.pkg = role, ident, i, k, pkg
        self.n = role['cmd']
        self.n = sub(role['cmd'], self) if '{' in role['cmd'] else role['cmd']


def machines(kg):
    out, i = [], 0
    for role in kg.get('roles', []):
        for k, ident in enumerate(role.get('ids', [None])):
            out.append(Machine(role, ident, i, k, kg['lean_pkg']))
            i += 1
    return out


_TOK = re.compile(r'\{(n|id|i|k|pkg|name|title)\}')


def sub(t, m=None, kg=None):
    """Template `t` at machine `m`: a function of the machine, or a string whose `{n}`, `{id}`,
    `{i}`, `{k}`, `{pkg}` (and `{name}`, `{title}` of the kit) are replaced; nothing else of the
    text is touched (Lean's braces stay)."""
    if callable(t):
        return t(m)
    vals = {}
    if m is not None:
        vals = dict(n=m.n, id=str(m.id), i=str(m.i), k=str(m.k), pkg=m.pkg)
    if kg is not None:
        vals.update(pkg=kg['lean_pkg'], name=kg['name'], title=kg.get('title', kg['name']))
    return _TOK.sub(lambda mt: vals.get(mt.group(1), mt.group(0)), t)


def role_get(m, key, default=''):
    v = m.role.get(key, default)
    return sub(v, m)


def lean_header(kit):
    return f'-- Generated by {ME} from etc/dsv/{kit}.py; do not edit.\n'


def go_header(kit):
    """A generated Go file's header line, which goes LAST: goose's translation records Go source
    positions (`/-- go: main.go:6:6 -/`), so a first line would change the translation of every
    retrofitted command."""
    return f'\n// Code generated by {ME} from etc/dsv/{kit}.py; DO NOT EDIT.\n'


def pkg_path(kg):
    return kg['lean_pkg'].replace('.', '/')


def lines(xs):
    """A list of lines (or one string) as text ending in a newline, or ''."""
    if not xs:
        return ''
    if isinstance(xs, str):
        return xs if xs.endswith('\n') else xs + '\n'
    return ''.join(x + '\n' for x in xs)


def doc(text):
    return f'/-\n{text.rstrip()}\n-/\n'


# ---------------------------------------------------------------------------------------------
# Go

GO_MAIN = '''// Command {n} is {doc} (package {gopkg}).
package main

import "{imp}"

func main() {{
\t{gopkg}.{call}
}}
'''


def go_mains(kit, kg):
    out = {}
    d = os.path.join(kg['go_module_dir'], kg['go_pkg_dir'], 'cmd')
    for m in machines(kg):
        txt = GO_MAIN.format(n=m.n, doc=role_get(m, 'go_doc'), gopkg=kg['go_pkg'],
                             imp=kg['go_import'], call=role_get(m, 'go_call'))
        out[os.path.join(d, m.n, 'main.go')] = txt + go_header(kit)
    return out


def go_consts(kit, kg):
    """`kit_gen.go`: the kit's constants and address functions (`go_consts`)."""
    gc = kg.get('go_consts')
    if not gc:
        return {}
    o = [f'package {kg["go_pkg"]}\n']
    consts = gc.get('consts', [])
    if consts:
        o.append('\n// The kit\'s configuration (etc/dsv/%s.py).\nconst (\n' % kit)
        w = max(len(c[0]) for c in consts)
        for name, typ, val, cdoc in consts:
            if cdoc:
                o.append(f'\t// {cdoc}\n')
            o.append(f'\t{name.ljust(w)} {typ} = {val}\n')
        o.append(')\n')
    for fn, spec in gc.get('addrs', {}).items():
        if isinstance(spec, dict):
            addrs = [f'{spec.get("host", "127.0.0.1")}:{spec["base"] + j}' for j in range(spec['count'])]
            fdoc = spec.get('doc', f'{fn} is the kit\'s addresses.')
        else:
            fdoc, addrs = spec
        o.append(f'\n// {fdoc}\nfunc {fn}() []string {{\n\treturn []string{{\n')
        o.extend(f'\t\t"{a}",\n' for a in addrs)
        o.append('\t}\n}\n')
    o.append(go_header(kit))
    return {os.path.join(kg['go_module_dir'], kg['go_pkg_dir'], 'kit_gen.go'): ''.join(o)}


def run_codecs(kg, check):
    """Call the codec generators (never re-implemented here); returns the failures."""
    bad = []
    for kind, toml, outdir, pkg, *extra in kg.get('codecs', []):
        flags = list(extra[0]) if extra else []
        cmd = [sys.executable, os.path.join(ROOT, CODEC_GEN[kind]), toml, outdir, '--pkg', pkg] + flags
        if check:
            cmd.append('--check')
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
        if r.returncode != 0:
            bad.append(f'{CODEC_GEN[kind]} {toml}: exit {r.returncode}\n{r.stdout}{r.stderr}')
    return bad


# ---------------------------------------------------------------------------------------------
# Lean: the statement

INSTANCES = 'attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet\n'

HEAP_AT = '''abbrev heapAt [lctx : GoLocalContext] (G : GooseGlobalGS HasLC.hasLC remoteGF)
    (L : GooseLocalGS remoteGF) : HeapGS HasLC.hasLC remoteGF :=
  ⟨G, { L with goose_go_local_context := lctx }⟩
'''


def heap_at(text):
    return f'/-- {text.strip()} -/\n' + HEAP_AT


def premises(st):
    """The statement's premises: [(binder name, text, [classes])]. An entry `(name, cls)` is a
    heap premise `(∀ G L, letI := heapAt G L; cls remoteGF) →`; `(name, dict(raw=..., classes=[]))`
    is copied (its lines indented as written)."""
    out = []
    for name, p in st.get('premises', []):
        if isinstance(p, str):
            out.append((name, f'    (∀ G L, letI := heapAt G L; {p} remoteGF) →\n', [p]))
        else:
            out.append((name, lines(p['raw']), p.get('classes', [])))
    return out


def spec_file(kit, kg):
    """The statement, from KITGEN `statement` (notes/dsv-kitgen.md, "The statement's keys"): `theorem`,
    `doc`, `addrs`, `steps`; `imports` (after the two defaults, `TopLevelDefs` then `Bounds`) or
    `import_list` (the whole import list, in its order); `open` (the outer open line); `opens` (the
    lines inside the kit's namespace); `instances` (the `attribute [local instance]` block, as lines);
    `heap_at` (`'spec'`: declared here, `heap_at_doc` its docstring; `'defs'`: the statement's
    definitions declare it; absent: none); `premises`; `binders` (the lines from
    `[go.BasicIntoValInj]` to the `σ` binders, as written, in place of the generated ones: its
    premises' text then is in it); `threads` (a term for `Robust`'s thread bound, in place of the
    bound variable `threads`)."""
    st, pkg = kg['statement'], kg['lean_pkg']
    ms = machines(kg)
    o = [lean_header(kit), doc(st['doc']), 'module\n\n']
    if 'import_list' in st:
        if st.get('imports'):
            sys.exit(f'kitgen: {kit}: statement has both `import_list` and `imports`')
        o.append(lines(st['import_list']))
    else:
        o.append(f'public import Dsverify.Proof.{pkg}.TopLevelDefs\n')
        o.append('public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Bounds\n')  # remoteStepBound (fix 5a)
        o.append(lines(st.get('imports')))
    o.append('\n@[expose] public section\n\nnoncomputable section\n\n'
             'set_option linter.iris.style.nameCheck false\n\nnamespace Perennial\n\n'
             + st.get('open', 'open Iris Iris.BI Net') + '\n\n')
    o.append(f'namespace {pkg}\n\n')
    if st.get('opens'):
        o.append(lines(st['opens']) + '\n')
    o.append(lines(st.get('instances', INSTANCES)) + '\n')
    if st.get('heap_at') == 'spec':
        o.append(heap_at(st['heap_at_doc']) + '\n')
    o.append(f'/-- See the file header. -/\ndef {st["theorem"]}.spec : Prop :=\n')
    o.append('  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]\n')
    for m in ms:
        o.append(f'    [{m.n}_sem : cmd.{m.n}.Assumptions]\n')
    ps = premises(st)
    thr = st.get('threads')
    sigma = '(σ : Nat → state) (g : GlobalState)' + ('' if thr else ' (threads : Nat)')
    if 'binders' in st:
        bt = lines(st['binders'])
        missing = [n for n, pt, _ in ps if pt not in bt]
        if missing:
            sys.exit(f'kitgen: {kit}: statement premises not in its `binders`: {", ".join(missing)}')
        if ('(threads : Nat)' in bt) != (not thr):
            sys.exit(f'kitgen: {kit}: statement `binders` must bind `(threads : Nat)` exactly when `threads` is unset')
        o.append(bt)
    elif ps:
        o.append('    [go.BasicIntoValInj],\n')
        o.extend(pt for _, pt, _ in ps)
        o.append(f'    ∀ {sigma},\n')
    else:
        o.append('    [go.BasicIntoValInj]\n')
        o.append(f'    {sigma},\n')
    o.append(f'    DistDeploy {st["addrs"]} (system σ) g →\n')
    o.append(f'    Robustness.Robust [] (system σ) g {thr or "threads"} {st["steps"]}\n\n')
    o.append(f'end {pkg}\nend Perennial\n')
    return ''.join(o)


# ---------------------------------------------------------------------------------------------
# Lean: TopLevelDefs

BOOT_DEF = '''/-- The boot program of a command: run its package's initializer `init`, then call its `main`. -/
def boot [GoGlobalContext] (init : val) (main : GoString) : Expr :=
  Seq (App (Val init) (Val #()))
    (App (App (Val (GoInstruction (FuncResolve main []))) (Val #())) (Val #()))
'''


def defs_file(kit, kg):
    d, pkg = kg['defs'], kg['lean_pkg']
    ms = machines(kg)
    o = [lean_header(kit), doc(d['doc']), 'module\n\n',
         'public import GooseLang.Ext.Net.Adequacy\npublic import GooseLang.Ext.Net.Deploy\n']
    o.extend(f'public import Dsverify.Proof.{pkg}.cmd.{m.n}.Base\n' for m in ms)
    o.append(lines(d.get('imports')))
    o.append('\n@[expose] public section\n\nnoncomputable section\n\n')
    o.append(lines(d.get('options', ['set_option linter.iris.style.nameCheck false'])))
    if d.get('options', True):
        o.append('\n')
    o.append('namespace Perennial\n\nopen Iris Iris.BI Net\n\n')
    o.append(f'namespace {pkg}\n\n')
    o.append(INSTANCES + '\n' + BOOT_DEF + '\n')
    o.append(f'/-- {d["system_doc"].strip()} -/\n')
    o.append('def system [GoGlobalContext] (σ : Nat → state) : List (Expr × state) :=\n')
    ents = [f'(boot cmd.{m.n}.initialize\' cmd.{m.n}.main, σ {m.i})' for m in ms]
    if d.get('system_layout', 'line') == 'line':
        o.append('  [' + ', '.join(ents) + ']\n')
    else:
        o.append('  [' + ',\n   '.join(ents) + ']\n')
    o.append('\n' + lines(d['addrs_def']) + '\n')
    o.append(f'end {pkg}\nend Perennial\n')
    return ''.join(o)


# ---------------------------------------------------------------------------------------------
# Lean: the addresses (`addrs_module`): the deployment's address lists, in a module of their own that
# imports no kit spec, so that the statement's definitions say only what runs where

def addrs_file(kit, kg):
    am = kg['addrs_module']
    o = [lean_header(kit), doc(am['doc']), 'module\n\n']
    o.append(lines(am.get('imports', ['public import Perennial.Std.ByteString'])))
    o.append('\n@[expose] public section\n\nnoncomputable section\n\nnamespace Perennial\n\n')
    for ns, text in am['defs']:
        o.append(f'namespace {ns}\n\n{lines(text)}\nend {ns}\n\n')
    o.append('end Perennial\n')
    return ''.join(o)


# ---------------------------------------------------------------------------------------------
# Lean: the proof of the statement

WP_BOOT_PLAIN = '''theorem wp_boot [hG : HeapGS .hasLC GF] [sem : go.Semantics]
    (init : val) (main pkg : GoString) [IsPkgInit (IProp GF) pkg] (getIs : GoString → IProp GF)
    (Hinit : {{ ownInitializing getIs }}
        (App (Val init) (Val #()))
      {{ RET #(); ownInitializing getIs ∗ isPkgInit (PROP := IProp GF) pkg }})
    (P : IProp GF)
    (Hf : {{ isPkgInit (PROP := IProp GF) pkg ∗ P }}
        (App (Val (@! main)) (Val #()))
      {{ RET #(); True }}) :
    ⊢ P -∗ ownGoState ∅ -∗ WP (boot init main) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro HP Hgs
  unfold boot
  wp_apply Hinit $$ [Hgs] as ⟨-, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  wp_pures
  wp_apply Hf $$ [HP]
  · iframe
  ipureintro; rfl
'''

WP_BOOT_GOSTATE = '''/-- After the initialization, the machine's package state. -/
theorem ownInitializing_goState [hG : HeapGS .hasLC GF] (getIs : GoString → IProp GF) :
    ownInitializing getIs ⊢
      ∃ σ : GMap GoString Bool, ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ := by
  rw [ownInitializing_unseal]
  unfold ownInitializingDef
  iintro ⟨%s, Hg, -⟩
  iexists s
  iexact Hg

{doc}
theorem wp_boot [hG : HeapGS .hasLC GF] [sem : go.Semantics]
    (init : val) (main pkg : GoString) [IsPkgInit (IProp GF) pkg] (getIs : GoString → IProp GF)
    (Hinit : {{ ownInitializing getIs }}
        (App (Val init) (Val #()))
      {{ RET #(); ownInitializing getIs ∗ isPkgInit (PROP := IProp GF) pkg }})
    (P : IProp GF)
    (Hf : ∀ σ : GMap GoString Bool,
      {{ isPkgInit (PROP := IProp GF) pkg ∗ P ∗
          ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ }}
        (App (Val (@! main)) (Val #()))
      {{ RET #(); True }}) :
    ⊢ P -∗ ownGoState ∅ -∗ WP (boot init main) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }} := by
  iintro HP Hgs
  unfold boot
  wp_apply Hinit $$ [Hgs] as ⟨Hi, #Hpkg⟩
  · rw [ownInitializing_unseal]
    unfold ownInitializingDef
    iexists ∅
    iframe Hgs
    iintro !>
    iapply BigSepM.bigSepM_empty.2
    iempintro
  ihave Hi := ownInitializing_goState getIs $$ Hi
  icases Hi with ⟨%σ, Hσ⟩
  wp_pures
  wp_apply (Hf σ) $$ [HP Hσ]
  · iframe
  ipureintro; rfl
'''

PLAIN_DOC = '''/-- A command's boot program, from its initializer's spec (with the program's package table
`getIs`) and a spec of its `main` with precondition `P` ({src}). -/
'''


def boot_section(pr):
    v = pr.get('boot', 'plain')
    o = ['section boot\nvariable [GoGlobalContext] {GF : BundledGFunctors}\n\n']
    if v == 'plain':
        o.append(PLAIN_DOC.replace('{src}', pr.get('boot_src', "remote's counter's `wp_boot`")))
        o.append(WP_BOOT_PLAIN)
    else:
        o.append(WP_BOOT_GOSTATE.replace('{doc}', pr['boot_doc'].rstrip()))
    o.append('\nend boot\n')
    return ''.join(o)


def proof_file(kit, kg):
    pr, st, pkg = kg['proof'], kg['statement'], kg['lean_pkg']
    ms = machines(kg)
    thm = st['theorem']
    o = [lean_header(kit), doc(pr['doc']), 'module\n\n']
    o.append(f'public import Dsverify.Spec.{pkg}.TopLevelRobustness\n')
    o.append(lines(pr.get('imports')))
    o.extend(f'public import Dsverify.Proof.{pkg}.cmd.{m.n}.PkgTable\n' for m in ms)
    o.extend(f'public import Dsverify.Proof.{pkg}.cmd.{m.n}.Init\n' for m in ms)
    o.append('\n@[expose] public section\n\n')
    o.append(lines(pr.get('options', ['set_option linter.iris.style.nameCheck false',
                                      'set_option linter.unusedSectionVars false',
                                      'set_option maxRecDepth 100000'])))
    o.append('\nnoncomputable section\n\nnamespace Perennial\n\n'
             'open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Robustness\n\n')
    o.append(f'namespace {pkg}\n\n')
    o.append(lines(pr.get('opens')) + '\n')
    o.append(INSTANCES.rstrip('\n') + ' netExts_hasReflect\n' + '  GooseGlobalGS.gooseInvGS\n\n')
    o.append(boot_section(pr) + '\n')
    # the theorem
    head = pr.get('head', f'/-- **The {kg.get("title", kit)} kit, closed** (see the statement\'s file). -/\n'
                          f'theorem {thm} : {thm}.spec := by')
    o.append(lines(head))
    ss = ' '.join(f's{m.i}' for m in ms)
    names = [n for n, _, _ in premises(st)]
    if names:
        o.append(f'  intro gctx lctx sem {ss} bvi\n    {" ".join(names)} σ g threads\n')
    else:
        o.append(f'  intro gctx lctx sem {ss} bvi σ g threads\n')
    o.append(lines(pr.get('bridge', f'  refine robust_of_distProtoRB (GF := remoteGF) {st["addrs"]} '
                                     f'(system σ) g threads ({st["steps"]}) ?_\n  intro G π hrb')))
    o.append(lines(pr['start']))
    o.append('  imodintro\n')
    for j, m in enumerate(ms):
        share = role_get(m, 'share')
        o.append(f'  iexists fun i => if i = 0 then iprop({share})\n' if j == 0 else
                 f'      else if i = {m.i} then iprop({share})\n')
    o.append('      else iprop(True)\n')
    o.append('''  isplitr
  · ipureintro
    intro i m hm hG hGG hctx
    obtain ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩ := hG
    dsimp only at hGG hctx
    subst hGG hctx
    letI hG : HeapGS .hasLC remoteGF := ⟨G', ⟨Lexts, Llctx, Lheap, Lgs, Lthr, Lcr⟩⟩
''')
    if 'have' in pr:
        o.append(lines(pr['have']))
    else:
        for n, t, cls in premises(st):
            if t.startswith('    (∀ G L, letI := heapAt G L; '):
                o.append(f'    haveI : {cls[0]} remoteGF := {n} G\' hG.goose_localGS\n')
        # classes discharged in the proof, not premises (dsv-fix4: per-function axioms; KITGEN's
        # statement `discharged`, [(class, term)], the term usually a linking module's `hyps_holds`)
        for cls, term in st.get('discharged', []):
            o.append(f'    haveI : {cls} remoteGF := {term}\n')
    o.append('    match i, hm with\n')
    for m in ms:
        frame = role_get(m, 'frame')
        o.append(f'''    | {m.i}, hm =>
      cases hm
      dsimp only
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      iintro {role_get(m, 'intro')} Hgs
      iapply wp_boot cmd.{m.n}.initialize' cmd.{m.n}.main _ cmd.{m.n}.getIsPkgInit
          (cmd.{m.n}.wp_initialize' _ cmd.{m.n}.getIsPkgInit_wf) _
          ({role_get(m, 'main')}) $$ [{frame}] Hgs
      iframe #
''')
        if frame:
            o.append(f'      iframe {frame}\n')
    o.append('  · simp only [system]\n')
    for m in ms:
        sp = role_get(m, 'split')
        o.append(f'    iapply BigSepL.bigSepL_cons.2\n    isplitl [{sp}]\n'
                 f'    · simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]\n')
        pre = role_get(m, 'split_pre')
        if pre:
            o.append(''.join(f'      {x}\n' for x in pre.split('\n')))
        o.append('      iframe #\n')
        if sp:
            o.append(f'      iframe {sp}\n')
    o.append('    iapply BigSepL.bigSepL_nil.2\n    iempintro\n\n')
    if pr.get('tail'):
        o.append(lines(pr['tail']) + '\n')
    o.append(f'#print axioms {pr.get("axioms_of", thm)}\n\n')
    o.append(f'end {pkg}\nend Perennial\n')
    return ''.join(o)


# ---------------------------------------------------------------------------------------------
# Lean: Mains

def mains_file(kit, kg):
    mn, pkg = kg['mains'], kg['lean_pkg']
    ms = machines(kg)
    o = [lean_header(kit), doc(mn['doc']), 'module\n\n']
    o.extend(f'public import Dsverify.Proof.{pkg}.cmd.{m.n}.Base\n' for m in ms)
    o.append(lines(mn.get('imports')))
    o.append('\n@[expose] public section\n\n')
    o.append(lines(mn.get('options', ['set_option linter.iris.style.nameCheck false',
                                      'set_option linter.unusedSectionVars false'])))
    o.append('\nnoncomputable section\n\nnamespace Perennial\n\n')
    o.append(lines(mn['opens']) + '\n')
    for m in ms:
        o.append(f'namespace {pkg}.cmd.{m.n}\n\nsection proof\n')
        o.append(lines(sub(mn['variables'], m)) + '\n')
        o.append(lines(role_get(m, 'wp_main')) + '\n')
        o.append(f'end proof\n\nend {pkg}.cmd.{m.n}\n\n')
    o.append('end Perennial\n')
    return ''.join(o)


# ---------------------------------------------------------------------------------------------
# Lean: a first-run boot's tables (generalizing etc/dsv/_swiftpaxos_boot.py and dsv-vr's
# _vr_boot.py)

def wfname(q):
    return q.replace('«', '').replace('»', '').replace('.', '_')


def boot_chain(kg, b=None):
    """The table command's package chain: [(package, [children])] in order, the commands left
    out (read from gen-init's `cmd/<table>/PkgTable.lean`)."""
    b = b or kg['boot']
    # (`table_file`: a package table of the kit's own, gen-init's PROGRAMS entry for a package whose
    # functions the machines call directly, with no per-machine commands)
    path = os.path.join(ROOT, b['table_file']) if 'table_file' in b else \
        os.path.join(ROOT, 'Dsverify', 'Proof', pkg_path(kg), 'cmd', b['table'], 'PkgTable.lean')
    txt = open(path).read()
    blocks = re.findall(r'  have (h\d+) : GetIsPkgInitProp pkg_id\.(\S+) \(getIsPkgInit \(GF := GF\)\) := by\n'
                        r'    refine And\.intro \?_ \?_\n    · rfl\n    exact (.*)\n', txt)
    names = {h: q for h, q, _ in blocks}
    out = []
    for h, q, ex in blocks:
        if q.startswith(f'{kg["lean_pkg"]}.cmd.'):
            continue
        out.append((q, [names[c] for c in re.findall(r'\bh\d+\b', ex)]))
    return out


BOOT_HEAD = '''/-
{doc}
-/
module

{imports}

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial
'''

GOFF = '''/-- The table `G` with the packages of `S` not initialized (their entry `False`). -/
def gOff (S : List GoString) (G : GoString → IProp GF) : GoString → IProp GF := fun p =>
  if p ∈ S then iprop(False) else G p

theorem gOff_ne (S : List GoString) (G : GoString → IProp GF) (p : GoString) (h : p ∉ S) :
    gOff S G p = G p := by
  unfold gOff; rw [if_neg h]

theorem gOff_off (S : List GoString) (G : GoString → IProp GF) (p : GoString) (h : p ∈ S) :
    gOff S G p ⊢ iprop(False) := by
  unfold gOff; rw [if_pos h]

theorem gOff_sub (S S' : List GoString) (G : GoString → IProp GF) (h : ∀ q ∈ S', q ∈ S)
    (p : GoString) : gOff S G p ⊢ gOff S' G p := by
  unfold gOff
  by_cases h' : p ∈ S'
  · rw [if_pos (h p h'), if_pos h']
  · rw [if_neg h']
    split
    · exact false_elim
    · exact .rfl

theorem gOff_le (S : List GoString) (G : GoString → IProp GF) (p : GoString) :
    gOff S G p ⊢ G p := by
  unfold gOff
  split
  · exact false_elim
  · exact .rfl

theorem gOff_nil (G : GoString → IProp GF) : gOff [] G = G := by
  funext p; unfold gOff; simp
'''


def tup(kids):
    return f'⟨{kids}True.intro⟩' if kids else 'True.intro'


def boot_table_file(kit, kg, b=None):
    # (an extra boot, `boots`: its table in namespace `table_pkg`, a package of the kit)
    b = b or kg['boot']
    pkg = b.get('table_pkg', kg['lean_pkg'])
    short = pkg.rsplit('.', 1)[1]
    chain = boot_chain(kg, b)
    closure = {}
    for q, cs in chain:
        s = {q}
        for c in cs:
            s |= closure[c]
        closure[q] = s
    owned = b['owned']
    free = [q for q, _ in chain if not (closure[q] & set(owned))]
    o = [lean_header(kit) + BOOT_HEAD.format(doc=b['table_doc'].rstrip(),
                                             imports=f'public import Dsverify.Proof.{pkg}.Base')]
    o.append(f'namespace {pkg}\n')
    o.append('open Iris Iris.BI Iris.ProgramLogic Iris.Std\n')
    o.append('section table\nvariable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]\n'
             'variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]\n')
    o.append(GOFF)
    o.append('/-- The kit\'s owned packages (the file header). -/\ndef ownedPkgs : List GoString :=\n  [' +
             ', '.join(f'pkg_id.{q}' for q in owned) + ']\n')
    o.append(f'/-- A program\'s table gives every package of `{short}`\'s import closure its fact. -/\n'
             'structure KitG (G : GoString → IProp GF) : Prop where')
    for q, _ in chain:
        o.append(f'  e_{wfname(q)} : G pkg_id.{q} = isPkgInit (PROP := IProp GF) pkg_id.{q}')
    o.append('')
    for q, cs in chain:
        kids = ''.join(f'wf_{wfname(c)} h, ' for c in cs)
        o.append(f'theorem wf_{wfname(q)} {{G : GoString → IProp GF}} (h : KitG G) :\n'
                 f'    GetIsPkgInitProp pkg_id.{q} G :=\n'
                 f'  And.intro h.e_{wfname(q)} {tup(kids)}\n')
    for q, cs in chain:
        if q not in free:
            continue
        kids = ''.join(f'wfO_{wfname(c)} h S hS, ' for c in cs)
        o.append(f'theorem wfO_{wfname(q)} {{G : GoString → IProp GF}} (h : KitG G) (S : List GoString)\n'
                 f'    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.{q} (gOff S G) :=\n'
                 f'  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.{q} ∉ ownedPkgs) (hS _ hm))).trans\n'
                 f'    h.e_{wfname(q)}) {tup(kids)}\n')
    o.append('end table\n')
    o.append(f'end {pkg}\nend Perennial\n')
    return '\n'.join(o)


BOOT_CMD = '''namespace {pkg}.cmd.{n}

section boot
{variables}

theorem kitG : {tp}KitG (getIsPkgInit (GF := {GF})) := by
  constructor <;> rfl

set_option maxHeartbeats 4000000 in
/-- **Command `{n}`'s boot**: its initialization from the machine's empty package state, through
`{short}`'s first one, {returns} -/
theorem wp_boot [HasExt reflectExt] :
    {{{{ ownGoState (hG := hG.goose_localGS.goose_go_stateGS) ∅ }}}}
      (App (Val initialize') (Val #()))
    {{{{ RET #(); ownInitializing (getIsPkgInit (GF := {GF})) ∗
{post} }}}} := by
  wp_start as Hgs
  ihave Hown := ownInitializing_of_empty
    ({tp}gOff (pkg_id.{pkg}.cmd.{n} :: {tp}bootS1) (getIsPkgInit (GF := {GF}))) $$ Hgs
  iapply wp_package_init_first (pkg_id.{pkg}.cmd.{n})
    (P := isPkgInit (PROP := IProp {GF}) pkg_id.{pkg}.cmd.{n}){qsep}(Q := {Q})
    (gA := {tp}gOff (pkg_id.{pkg}.cmd.{n} :: {tp}bootS1) (getIsPkgInit (GF := {GF})))
    (gB := {tp}gOff {tp}bootS1 (getIsPkgInit (GF := {GF}))) (gC := getIsPkgInit (GF := {GF}))
    (hA := {tp}gOff_off _ _ _ (by decide)) (hAB := {tp}gOff_sub _ _ _ (by decide)) (heq := rfl) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  try wp_auto
  wp_apply {boot} kitG $$ Hown as ⟨Hown, #Hd, HR⟩
  try wp_auto
  iframe Hown HR
  isplitr
  · ipureintro; exact isPanic_intoVal ()
  is_pkg_init_finish

end boot

end {pkg}.cmd.{n}
'''


class _Cmd:
    """An extra boot's command (`boots`' `cmds`): its name, as a machine's for the templates."""

    def __init__(self, n, pkg):
        self.n, self.pkg, self.id, self.i, self.k = n, pkg, None, None, None


def boot_cmds_file(kit, kg, b=None):
    # (an extra boot, `boots`: its commands `cmds`, its table's names qualified by `table_ns`, its
    # boot lemma `boot` from the module `boot_import`)
    b = b or kg['boot']
    pkg = kg['lean_pkg']
    short = b.get('table_pkg', pkg).rsplit('.', 1)[1]
    ms = [_Cmd(n, pkg) for n in b['cmds']] if 'cmds' in b else machines(kg)
    imports = '\n'.join(f'public import Dsverify.Proof.{pkg}.cmd.{m.n}.PkgTable' for m in ms) + \
        f'\npublic import {b.get("boot_import", f"Dsverify.Proof.{pkg}.BootLinked")}'
    o = [lean_header(kit) + BOOT_HEAD.format(doc=b['cmds_doc'].rstrip(), imports=imports)]
    o.append(lines(b['opens']).rstrip('\n') + '\n')
    if b.get('attributes'):
        o.append(lines(b['attributes']))
    GF = b.get('gf', 'GF')
    for m in ms:
        o.append(BOOT_CMD.format(
            pkg=pkg, n=m.n, short=short, GF=GF, variables=lines(sub(b['variables'], m)).rstrip('\n'),
            tp=b.get('table_ns', ''), boot=b.get('boot', f'boot_{short}'),
            returns=b['returns'], Q=b['q'], qsep=b.get('q_sep', ' '),
            post=sub(b['post'], m).rstrip('\n')))
    o.append('end Perennial\n')
    return '\n'.join(o)


# ---------------------------------------------------------------------------------------------
# Scaffolds (written once, never checked: the hand-written files' starting points)

def nonvacuity_scaffold(kit, kg):
    st, pkg = kg['statement'], kg['lean_pkg']
    ps = premises(st)
    if not ps:
        return {}
    o = [doc(f'''The {kg.get("title", kit)} kit's non-vacuity instances (NON-VACUITY rule, notes/dsv-kitgen.md):
one built instance per premise class of `{st["theorem"]}.spec`, from proved specs where they exist,
else the interim axioms. A test-only module (no proof imports it); the gates build it.
(Scaffold written by {ME} --scaffold; hand-written from here on.)'''),
         'module\n\n', f'public import Dsverify.Spec.{pkg}.TopLevelRobustness\n\n',
         '@[expose] public section\n\nnoncomputable section\n\nnamespace Perennial\n\n',
         f'namespace {pkg}\n\n', 'open github_com.mit_pdos.etcd_grove.examples.lib.remote.counter (remoteGF)\n\n']
    for n, t, cls in ps:
        for c in cls:
            if c.split()[0].endswith('.InitHyp'):
                # an `InitHyp` is Go's initializer trust, a visible premise with no instance ever
                # (etc/dsv/README.md, "`InitHyp`"): no stub
                o.append(f'-- `{c}` (premise `{n}`): an InitHyp, never instantiated (etc/dsv/README.md)\n\n')
                continue
            o.append(f'/-- `{c}` has an instance (premise `{n}`). -/\n'
                     f'theorem nonvacuous_{wfname(c.split()[0])} [GoGlobalContext] [GoLocalContext] :\n'
                     f'    ∀ G L, letI := heapAt G L; Nonempty ({c} remoteGF) := by\n  sorry\n\n')
    o.append(f'end {pkg}\nend Perennial\n')
    return {os.path.join('Dsverify', 'Proof', pkg_path(kg), 'NonVacuityLinked.lean'): ''.join(o)}


def start_scaffold(kit, kg):
    pkg = kg['lean_pkg']
    o = [doc(f'''The {kg.get("title", kit)} kit's start (`kit_start`): from the deployment's start resources (the
protocol library's registry, the addresses unset), the kit's ghost state, remote's slot map with
`K` call units per client address (`mapCtx_alloc`), the addresses' protocols, remote's pending
library, and every machine's share (exactly the preconditions of the generated proof's `wp_main`s).
(Scaffold written by {ME} --scaffold; hand-written from here on.)'''),
         'module\n\n', f'public import Dsverify.Proof.{pkg}.TopLevelDefs\n\n',
         '@[expose] public section\n\nnoncomputable section\n\nnamespace Perennial\n\n',
         f'namespace {pkg}\n\n', '-- theorem kit_start : ⊢ regCtx -∗ ([∗list] a ∈ <addrs>, addrUnset a) ={⊤}=∗ ∃ ..., <shares>\n\n',
         f'end {pkg}\nend Perennial\n']
    return {os.path.join('Dsverify', 'Proof', pkg_path(kg), 'Start.lean'): ''.join(o)}


# ---------------------------------------------------------------------------------------------
# The challenge's library premise: `KitLibs` (notes/dsv-kitlibs-check.md)

KITLIBS_TEMPLATE = 'etc/dsv/challenge-KitLibs.lean'
KITLIBS_CHECK = 'etc/kitlibs-check.py'


def _kitlibs_check():
    """etc/kitlibs-check.py as a module (its `variant_text` is the statement variant's reference)."""
    sp = importlib.util.spec_from_file_location('kitlibs_check', os.path.join(ROOT, KITLIBS_CHECK))
    mod = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod


def kitlibs_module(kg):
    return f'Dsverify.Spec.{kg["lean_pkg"]}.KitLibs'


def kitlibs_instance_module(kg):
    return f'Dsverify.Proof.{kg["lean_pkg"]}.KitLibsLinked'


def kitlibs_spec_file(kit, kg):
    """The challenge's statement: the landed statement (`spec_file`, from KITGEN) with its premises
    replaced by the one `KitLibs` premise, `kitLibs.premise` beside it: etc/kitlibs-check.py
    --variant's text, kitgen's header as its first line."""
    # (`heap_at='defs'`: the statement's definitions declare `heapAt`, so the variant does not)
    text, _, _ = _kitlibs_check().variant_text(spec_file(kit, kg), f'etc/dsv/{kit}.py', kitlibs_module(kg),
                                               gf=kg.get('kitlibs_check', {}).get('gf', 'remoteGF'),
                                               heap_at=kg['statement'].get('heap_at') != 'defs',
                                               allowed_axioms=allowed_axioms(kg))
    return lean_header(kit).rstrip('\n') + ' (the challenge\'s KitLibs variant of the statement)\n' + \
        text.split('\n', 1)[1]


def go_namespace(path):
    """Goose's Lean namespace of a Go module path (`github.com/xiang90/paxos` ↦ `github_com.xiang90.paxos`)."""
    return '.'.join(re.sub(r'[.-]', '_', c) for c in path.split('/'))


def go_module_path(kg):
    return re.search(r'(?m)^module (\S+)', open(os.path.join(ROOT, kg['go_module_dir'], 'go.mod')).read()).group(1)


def kitlibs_file(kit, kg):
    """The agent's `KitLibs.lean`, from the template (shipped empty; not fixed)."""
    t = open(os.path.join(ROOT, KITLIBS_TEMPLATE)).read()
    pp = pkg_path(kg)
    vals = dict(DEFS_MODULE=f'Dsverify.Proof.{kg["lean_pkg"]}.TopLevelDefs', PKG=kg['lean_pkg'],
                SYSTEM=f'`{go_module_path(kg)}`', KIT=kit,
                SPEC_FILE=f'Dsverify/Spec/{pp}/TopLevelRobustness.lean',
                INSTANCE_FILE=mod_path(kitlibs_instance_module(kg)))
    return re.sub(r'\{\{(\w+)\}\}', lambda mt: vals[mt.group(1)], t)


KITLIBS_STUB = """/-
The non-vacuity instance of the challenge's library premise (`{kitlibs}`): a test-only module
(nothing imports it). Prove `kitLibs_nonvacuity` from proved specs where they exist, else from
axioms declared in this file alone, each about one library function (`{conf}` lists them for
the lab's review). A `sorry` here is refused.
-/
module

public import {stmt}

@[expose] public section

noncomputable section

namespace Perennial

namespace {pkg}

attribute [local instance] {instances}

/-- The non-vacuity instance: `KitLibs` holds at every machine's heap. -/
theorem kitLibs_nonvacuity : kitLibs.premise := by
  sorry

end {pkg}
end Perennial
"""


def kitlibs_conf_name(kit):
    return f'etc/dsv/{kit}-kitlibs-check.conf'


def kitlibs_fixed_name(kit):
    return f'etc/dsv/{kit}-fixed-modules.txt'


def kitlibs_conf(kit, kg, head):
    """etc/dsv/<kit>-kitlibs-check.conf (keys: etc/kitlibs-check.py's docstring). KITGEN's optional
    `kitlibs_check` dict overrides `system`, `driver`, `model` (lists) and `global_addr`; the
    defaults are the open questions' current answers. Its `gf` (default `remoteGF`: the machines' ghost
    state in the variant's `KitLibs gf`) and `stub_instances` (the non-vacuity stub's extension-list
    instances, qualified: the stub opens nothing) shape the challenge's statement variant and stub
    (`statement.heap_at='defs'` the variant's `heapAt`; notes/dsv-kitlibs-check.md): `model=net`
    only, the narrow `globalAddr` exception (`negative`)."""
    pkg, thm = kg['lean_pkg'], kg['statement']['theorem']
    kc = kg.get('kitlibs_check', {})
    system = kc.get('system', [go_namespace(go_module_path(kg))])
    driver = kc.get('driver', ['github_com.mit_pdos.etcd_grove.examples.lib', 'github_com.anishathalye.porcupine'])
    model = kc.get('model', ['net'])
    o = [f'# kitlibs-check of the {kg.get("title", kit)} challenge\'s library premise (notes/dsv-kitlibs-check.md),\n'
         f'# written by {ME} --export-challenge {kit} from etcd-grove {head}\n',
         f'statement_module=Dsverify.Spec.{pkg}.TopLevelRobustness\n',
         f'spec=Perennial.{pkg}.{thm}.spec\n', f'premise=Perennial.{pkg}.kitLibs.premise\n',
         f'kitlibs=Perennial.{pkg}.KitLibs\n', f'kitlibs_module={kitlibs_module(kg)}\n',
         f'kitlibs_file={mod_path(kitlibs_module(kg))}\n',
         f'instance=Perennial.{pkg}.kitLibs_nonvacuity\n', f'instance_module={kitlibs_instance_module(kg)}\n']
    o += [f'system={s}\n' for s in system] + [f'driver={d}\n' for d in driver] + [f'model={m_}\n' for m_ in model]
    o.append(f'global_addr={kc.get("global_addr", "negative")}\n')
    o.append(f'fixed={kitlibs_fixed_name(kit)}\n')
    return ''.join(o)


def package_modules():
    """The Lean modules of the workspace's packages and of Lean's own library (their built `.olean`s):
    fixed in every challenge (`.lake/packages/` and the toolchain are not the agent's)."""
    import json
    dirs = []
    ov = os.path.join(ROOT, '.lake', 'package-overrides.json')
    if os.path.exists(ov):
        dirs = [p_['dir'] for p_ in json.load(open(ov))['packages']]
    elif os.path.isdir(os.path.join(ROOT, '.lake', 'packages')):
        dirs = [os.path.join(ROOT, '.lake', 'packages', d) for d in os.listdir(os.path.join(ROOT, '.lake', 'packages'))]
    import shutil
    lean = shutil.which('lean') or os.path.expanduser('~/.elan/bin/lean')
    pre = subprocess.run([lean, '--print-prefix'], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    libs = [os.path.join(d, '.lake', 'build', 'lib', 'lean') for d in dirs]
    if pre:
        libs.append(os.path.join(pre, 'lib', 'lean'))
    mods = set()
    for lib in libs:
        for dp, _, fs in os.walk(lib):
            for f in fs:
                if f.endswith('.olean'):
                    mods.add(os.path.relpath(os.path.join(dp, f), lib)[:-6].replace(os.sep, '.'))
    if not any(m_.startswith('Perennial') or m_.startswith('Iris.') for m_ in mods) or 'Init' not in mods:
        sys.exit('kitgen: the packages\' and Lean\'s built modules were not found (for the KitLibs fixed list)')
    return mods


# ---------------------------------------------------------------------------------------------
# The files, check, audit

def generated(kit, kg):
    out = {}
    pp = pkg_path(kg)
    if 'roles' in kg and kg.get('go_mains', True):
        out.update(go_mains(kit, kg))
    out.update(go_consts(kit, kg))
    if 'statement' in kg and kg['statement'].get('generate', True):
        out[os.path.join('Dsverify', 'Spec', pp, 'TopLevelRobustness.lean')] = spec_file(kit, kg)
    if 'addrs_module' in kg:
        out[os.path.join('Dsverify', 'Proof', pp, 'Addrs.lean')] = addrs_file(kit, kg)
    if 'defs' in kg:
        out[os.path.join('Dsverify', 'Proof', pp, 'TopLevelDefs.lean')] = defs_file(kit, kg)
    if 'proof' in kg:
        out[os.path.join('Dsverify', 'Proof', pp, 'TopLevelRobustness.lean')] = proof_file(kit, kg)
    if 'mains' in kg:
        out[os.path.join('Dsverify', 'Proof', pp, 'Mains.lean')] = mains_file(kit, kg)
    if 'boot' in kg:
        out[os.path.join('Dsverify', 'Proof', pp, 'BootTable.lean')] = boot_table_file(kit, kg)
        # (no per-machine commands, `cmds_file: None`: no command boots)
        if kg['boot'].get('cmds_file', 'BootCmdsLinked.lean'):
            out[os.path.join('Dsverify', 'Proof', pp, 'BootCmdsLinked.lean')] = boot_cmds_file(kit, kg)
    for b in kg.get('boots', []):
        # an extra boot (commands of another package of the kit, with a table of their own)
        out[os.path.join('Dsverify', 'Proof', b['table_pkg'].replace('.', '/'), 'BootTable.lean')] = \
            boot_table_file(kit, kg, b)
        if b.get('cmds_file'):
            out[os.path.join('Dsverify', 'Proof', pp, b['cmds_file'])] = boot_cmds_file(kit, kg, b)
    return out


def find_class(c):
    """Where premise class `c` (`a.b.Cls`, maybe applied: `a.NoSignals a.quietSigs`; a Lean name
    under `Perennial`) is declared: (file, line, the declaration's line count with its doc comment
    and its fields), or None."""
    c = c.split()[0]
    parts = c.split('.')
    name, ns = parts[-1], parts[:-1]
    r = subprocess.run(['git', 'grep', '-n', '-E',
                        rf'^(class|structure|def|abbrev) ({re.escape(".".join(ns))}\.)?{re.escape(name)}\b',
                        '--', 'Dsverify/*.lean', 'Net/*.lean', 'Proof/*.lean', 'Spec/*.lean'],
                       cwd=ROOT, capture_output=True, text=True)
    hits = [h.split(':', 2) for h in r.stdout.splitlines()]
    pre = '/'.join(ns)
    best = [h for h in hits if f' {c}' in h[2]] or [h for h in hits if pre and f'/{pre}/' in '/' + h[0]]
    if not best:
        return None
    f, ln = best[0][0], int(best[0][1])
    src = open(os.path.join(ROOT, f)).read().split('\n')
    s = ln - 1  # back over its doc comment
    while s > 0 and src[s - 1].strip() and not src[s - 1].startswith(('end ', 'variable', 'section', 'namespace')):
        s -= 1
    e = ln  # forward over its continuation lines and fields (indented or blank, up to the next declaration)
    while e < len(src) and (not src[e].strip() or src[e].startswith((' ', '\t'))):
        e += 1
    while e > ln and not src[e - 1].strip():
        e -= 1
    return f, ln, e - s


def audit(kit, kg):
    st = kg['statement']
    spec = os.path.join('Dsverify', 'Spec', pkg_path(kg), 'TopLevelRobustness.lean')
    n = len(open(os.path.join(ROOT, spec)).read().split('\n')) - 1
    print(f'kitgen --audit {kit}: what a reader of `{st["theorem"]}.spec` checks\n')
    print(f'  {n:5d}  {spec}  (the statement; generated from etc/dsv/{kit}.py, committed)')
    defs = os.path.join('Dsverify', 'Proof', pkg_path(kg), 'TopLevelDefs.lean')
    if os.path.exists(os.path.join(ROOT, defs)):
        nd = len(open(os.path.join(ROOT, defs)).read().split('\n')) - 1
        print(f'  {nd:5d}  {defs}  (the definitions it names: boot, system, the addresses)')
    else:
        nd = 0
    total = n + nd
    cls = [c for _, _, cs in premises(st) for c in cs]
    if cls:
        print(f'\n  the premise classes ({len(cls)}):')
    for c in cls:
        w = find_class(c)
        if w is None:
            print(f'      ?  {c}  (declaration not found: read it by hand)')
        else:
            f, ln, k = w
            total += k
            print(f'  {k:5d}  {c}  ({f}:{ln})')
    if not cls:
        print('\n  no premise classes: the statement rests on its definitions alone')
    print(f'\n  {total:5d}  lines in all (the definitions they name in turn are not counted)')


# ---------------------------------------------------------------------------------------------
# --export-challenge DIR KIT: the kit as a challenge for an automatic-proving run (notes/dsv-kitgen.md,
# "The challenge export"; the interface of notes/dsv-skill.md): this repository's tracked tree,
# without the kit's proofs, other kits' proofs, the notes and the lab's old harness; the dsverify
# skill (or not: --no-skill), the challenge's CLAUDE.md, CHALLENGE.txt; the lab's files beside it.

SORRY = re.compile(r'\bsorry\b')
GOOSE_SORRY = re.compile(r'(?m)^  sorry -- axiomatized type$')
IMP = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)
COMMENT = re.compile(r'/-.*?-/|--[^\n]*', re.S)
SKILL = '.claude/skills/dsverify'
TEMPLATE = 'etc/dsv/challenge-CLAUDE.md'
PROMPT_TEMPLATE = 'etc/dsv/challenge-prompt.txt'
# the section of etc/dsv/README.md about the experiment scripts: stripped from the exported README
EXPERIMENT_SECTION = '## Running an experiment on a challenge'


def _tiers():
    """etc/tier-check.py's modules, tiers and imports (repository modules only)."""
    spec = importlib.util.spec_from_file_location('kitgen_tiercheck', os.path.join(ROOT, 'etc', 'tier-check.py'))
    tc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tc)
    tiers, _ = tc.classify()
    return tiers, tc.IMPORTS


def closure(roots, imports, stop=lambda m: False):
    seen, st = set(), list(roots)
    while st:
        m = st.pop()
        if m in seen or m not in imports:
            continue
        seen.add(m)
        st.extend(i for i in imports[m] if not stop(i))
    return seen


def kit_files():
    """Every kit file (with or without KITGEN), by name."""
    out = {}
    for f in sorted(os.listdir(DSV)):
        if f.endswith('.py') and not f.startswith('_') and f != 'kitgen.py':
            spec = importlib.util.spec_from_file_location('kitgen_kitfile_' + f[:-3], os.path.join(DSV, f))
            m = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(m)
            out[f[:-3]] = m
    return out


def kit_roots(m):
    """A kit's own Lean trees, `Dsverify/{Proof,Spec}/<root>/`: KITGEN's `proof_roots`, else its
    goose project's first owned directory."""
    kg = getattr(m, 'KITGEN', {})
    if 'proof_roots' in kg:
        # (2026-12-01, plain-export) a root written as a path (hraft's `github_com/hashicorp`) matched no
        # module, so every other kit's challenge shipped hraft's proofs: a root is a module prefix
        return [r.replace('/', '.') for r in kg['proof_roots']]
    owned = getattr(m, 'GOOSE', {}).get('owned', [])
    return [owned[0].replace('/', '.')] if owned else []


def in_roots(mod, roots):
    return any(mod == t or mod.startswith(t + '.')
               for r in roots for t in (f'Dsverify.Proof.{r}', f'Dsverify.Spec.{r}'))


def gen_outputs(m):
    """gen-init's generated modules of a kit: its packages' `Init`, its programs' `PkgTable`."""
    return {f'Dsverify.Proof.{q}.Init' for q in getattr(m, 'PKGS', [])} | \
        {'Dsverify.' + v[:-5].replace('/', '.') for v in getattr(m, 'PROGRAMS', {}).values()}


def proof_module(kg):
    return f'Dsverify.Proof.{kg["lean_pkg"]}.TopLevelRobustness'


def mod_path(m):
    return m.replace('.', '/') + '.lean'


def challenge_plan(kit, kg):
    """What the challenge holds of the Lean trees: (allow: the kit's own modules exported, with
    why; others: the other kits' modules exported, with why; the statement; tiers, imports)."""
    tiers, imports = _tiers()
    kits = kit_files()
    roots = kit_roots(kits[kit])
    stmt = f'Dsverify.Spec.{kg["lean_pkg"]}.TopLevelRobustness'
    # the challenge's statement is the KitLibs variant: its closure is its own imports' (the landed
    # premise classes, the reference solution, are not among them), plus the statement itself
    vimps = [i for i in IMP.findall(kitlibs_spec_file(kit, kg)) if i != kitlibs_module(kg)]
    cs = closure(vimps, imports) | {stmt}
    # the kit's modules the challenge gives: KITGEN's explicit `challenge_allow` (patterns, `*` any
    # name part; `{pkg}` the kit package), never inferred (the user's split, 2026-11-24: the driver,
    # the statement and the deployment plumbing are given; the kit's specs and proofs are answers)
    if 'challenge_allow' not in kg:
        sys.exit(f'kitgen: etc/dsv/{kit}.py has no KITGEN challenge_allow (the kit modules a challenge gives)')
    pats = [re.compile('^' + re.escape(sub(p_, kg=kg)).replace(r'\*', r'[^.]+') + '$') for p_ in kg['challenge_allow']]
    allow = {}
    for m in imports:
        if in_roots(m, roots) and any(pt.match(m) for pt in pats):
            if m.endswith('.NonVacuityLinked'):
                continue  # the landed premises' instances: the reference solution's
            allow[m] = ('statement' if m in cs else 'generated' if m in gen_outputs(kits[kit]) else 'given')
    bad = sorted(m for m in cs if in_roots(m, roots) and m not in allow)
    if bad:
        sys.exit('kitgen: the statement imports modules of the kit the challenge must not give (not on '
                 'challenge_allow):\n  ' + '\n  '.join(bad))
    bad = sorted(m for m in allow if tiers[m] not in ('spec', 'defs'))
    if bad:
        sys.exit('kitgen: challenge_allow names proof modules:\n  ' + '\n  '.join(bad))
    missing = sorted(g for g in gen_outputs(kits[kit]) if g in imports and in_roots(g, roots) and g not in allow)
    if missing:
        sys.exit('kitgen: gen-init\'s generated files of the kit are not on challenge_allow:\n  ' + '\n  '.join(missing))
    # the other examples (kits and plain parts): none of their Lean but the translations a shipped module
    # imports (`prune_translations`, in the export) -- not their proofs, not their gen-init outputs, which
    # gen-init skips in the challenge (CHALLENGE.txt's `left-kit:`/`left-part:`); (until 2026-12-01 their
    # generated files were kept with what they import, and with them hraft's protocol library); of their
    # Spec/Proof only what the statement imports (none so far), which the export test checks has no theorem
    exs = other_examples(kit=kit)
    others = {m: 'statement' for m in cs if example_of(m, exs) and not is_translation(m)}
    return allow, others, roots, exs, stmt, tiers, imports


def tracked():
    r = subprocess.run(['git', 'ls-files', '-z'], cwd=ROOT, capture_output=True, text=True)
    return [f for f in r.stdout.split('\0') if f]


# the coordination tooling and its data: the session registry, the GitHub inbox and its tests
COORDINATION = ('etc/sessions.txt', 'etc/gh-inbox.py', 'notes/coordination.md', 'etc/dsv/leak-names.txt')
# the experiment scripts (etc/dsv/README.md, "Running an experiment on a challenge"): the lab's side
# of a run, never in its view (the checks name what they look for)
EXPERIMENT = ('etc/dsv/sandbox.sh', 'etc/dsv/run.sh', 'etc/dsv/experiment.sh', 'etc/dsv/check-env.sh',
              'etc/dsv/verify.sh', 'etc/dsv/proxy.py', 'etc/dsv/inside.sh', 'etc/dsv/ask-hook.sh',
              'etc/dsv/model-hook.sh', 'etc/dsv/managed-settings.json', 'etc/dsv/loadlog.sh',
              'etc/dsv/snapshot.sh', 'etc/dsv/tokens.py', 'etc/dsv/backtrack.py', 'etc/dsv/parallel.py',
              'etc/dsv/compare.py', 'etc/dsv/rundone.py')
# the plain examples' export (etc/challenge-export.py, notes/plain-export.md): the lab's side too (its
# prompt template and per-example configurations), in no challenge
PLAIN_EXPORT = ('etc/challenge-export.py', 'etc/challenges')


def excluded(f, kit, allow, others, roots, exs):
    """Why the export leaves tracked file `f` out, or None."""
    top = f.split('/', 1)[0]
    if top == 'notes':
        return 'notes'
    if f == 'CLAUDE.md':
        return 'etcd-grove\'s CLAUDE.md (the template replaces it)'
    if top == '.claude':
        return None if f.startswith(SKILL + '/') else '.claude (not the skill)'
    if f.startswith('old/dsverify/'):
        return 'the lab\'s old harness'
    if top in ('issues', 'nonissues') or f == 'etc/issues-status.py':
        return 'the findings tracker (it names people, sessions and forks\' branches)'
    if f in COORDINATION or f.startswith('etc/gh-inbox-test/'):
        return 'coordination (sessions, people)'
    if f in EXPERIMENT or f == PROMPT_TEMPLATE or f.startswith('etc/dsv/statement/'):
        return 'the experiment scripts (the lab\'s side of a run)'
    if f == PLAIN_EXPORT[0] or f.startswith(PLAIN_EXPORT[1] + '/'):
        return 'the plain examples\' export (the lab\'s side)'
    mt = re.match(r'etc/tcb-collections/dsv-(\w+)\.txt$', f)
    if mt and mt.group(1) != kit:
        return 'another kit\'s trust-base baseline'
    if f.startswith('Dsverify/Scratch/'):
        return 'scratch'
    # every plain example's trust-base baseline (vr-plain, 2026-12-01: vr is no kit, its proof no
    # challenge's; its Go, examples/dsverify/vr, stays: the gates' jsongen check reads it)
    for name, pp_ in plain_parts().items():
        if f == pp_['tcb']:
            return f"{name}'s trust-base baseline (the part {pp_['root']}/, not a kit)"
    if f.startswith('etc/kitlibs-check-test/'):
        return 'kitlibs-check\'s validation (rabia\'s reference KitLibs)'
    if f.endswith('.lean'):
        m = f[:-5].replace('/', '.')
        if top == 'Dsverify' and in_roots(m, roots):
            return None if m in allow else 'the kit\'s proof'
        # another example's Lean (a kit's, a plain part's): all of it but what the statement imports; its
        # translations are kept here and pruned after (`prune_translations`) unless a shipped module
        # imports them
        e = example_of(m, exs)
        if e and not is_translation(m) and m not in others:
            return f"another example's Lean ({e['name']})"
    return None


PROOF_STUB = """module

public import {spec}

@[expose] public section

noncomputable section

namespace Perennial

namespace {pkg}

/-- **The goal** (`{spec_file}`). -/
theorem {thm} : {thm}.spec := by
  sorry

end {pkg}
end Perennial
"""


def fill_template(kit, kg, head, fixed, nv, checks, code_changes):
    t = open(os.path.join(ROOT, TEMPLATE)).read()
    t = re.sub(r'<!-- Template:.*?-->\n\n?', '', t, count=1, flags=re.S)
    pp = pkg_path(kg)
    vals = {
        'TITLE': kg.get('title', kit), 'KIT': kit, 'GO_DIR': kg['go_module_dir'],
        'THEOREM': kg['statement']['theorem'],
        'SPEC_FILE': f'Dsverify/Spec/{pp}/TopLevelRobustness.lean',
        'PROOF_FILE': f'Dsverify/Proof/{pp}/TopLevelRobustness.lean',
        'PROOF_MODULE': proof_module(kg),
        'FIXED_FILES': '\n'.join(f'- `{f}`' for f in fixed),
        'KITLIBS_FILE': mod_path(kitlibs_module(kg)),
        'NONVACUITY_MODULE': f'`{nv}`',
        'CHECKS': '\n'.join(f'  - `{c}`' for c in checks),
        'CODE_CHANGES': code_changes, 'SOURCE': head,
        'AXIOMS_DONE': axioms_done(kg),
    }
    t = re.sub(r'\{\{(\w+)\}\}', lambda mt: vals[mt.group(1)], t)
    return t


def allowed_axioms(kg):
    """The kit's axiom allowlist (KITGEN `allowed_axioms`: a list of (axiom's full Lean name, why), the
    user's decision on #47, 2026-11-30; notes/dsv-kitgen.md, "The axiom allowlist"): trust-boundary axioms
    of the exported tree the goal's proof may rest on besides Lean's three. Written to the comparator's
    `challenge.conf` (`allowed_axioms=`, one line each), which `etc/dsv/statement/goal-check.sh` and
    `comparator-check.sh` read; named in the statement's header and in CLAUDE.md's "Done". Empty: Lean's
    three only (the text as before)."""
    al = kg.get('allowed_axioms', [])
    for a in al:
        if not (isinstance(a, tuple) and len(a) == 2 and re.fullmatch(r"Perennial(\.[\w']+)+", a[0])):
            sys.exit(f'kitgen: KITGEN allowed_axioms entry {a!r} is not (Perennial.<full name>, why)')
    return al


def axioms_done(kg):
    thm = kg['statement']['theorem']
    al = allowed_axioms(kg)
    if not al:
        return f'`#print axioms {thm}` lists only `propext`, `Classical.choice` and `Quot.sound`;'
    names = ' and '.join(f'`{a}`' for a, _ in al) if len(al) == 2 else ', '.join(f'`{a}`' for a, _ in al)
    return (f'`#print axioms {thm}` lists only `propext`, `Classical.choice` and `Quot.sound`, and of the\n'
            f'   allowlisted axioms (the statement\'s header, "Allowed axioms") at most {names}; no other axiom;')


def lean_root(kg):
    """The kit's Go module path as its Lean trees name it (`github.com/xiang90/paxos` ->
    `github_com/xiang90/paxos`), as etc/dsv/statement/comparator-check.sh computes it."""
    gomod = re.search(r'(?m)^module (\S+)', open(os.path.join(ROOT, kg['go_module_dir'], 'go.mod')).read()).group(1)
    return '/'.join(re.sub(r'[.-]', '_', x) for x in gomod.split('/'))


def challenge_prompt(kit, kg):
    """The opening prompt of a run on the kit's challenge: etc/dsv/challenge-prompt.txt filled from
    KITGEN (its `prompt` dict: `system`, `check`). Needs no build."""
    pr = kg.get('prompt') or {}
    for k in ('system', 'check'):
        if not pr.get(k):
            sys.exit(f"kitgen: etc/dsv/{kit}.py: KITGEN's prompt has no {k!r} (etc/dsv/challenge-prompt.txt)")
    t = open(os.path.join(ROOT, PROMPT_TEMPLATE)).read()
    t = re.sub(r'<!-- Template:.*?-->\n', '', t, count=1, flags=re.S)
    pp = pkg_path(kg)
    vals = {
        'KIT': kit, 'SYSTEM': pr['system'].strip(), 'CHECK': pr['check'].strip(),
        'GO_DIR': kg['go_module_dir'], 'KIT_FILE': f'etc/dsv/{kit}.py',
        'THEOREM': kg['statement']['theorem'],
        'SPEC_FILE': f'Dsverify/Spec/{pp}/TopLevelRobustness.lean',
        'PROOF_FILE': f'Dsverify/Proof/{pp}/TopLevelRobustness.lean',
        'LEAN_ROOT': lean_root(kg),
        'AXIOMS': "Lean's three axioms (propext, Classical.choice, Quot.sound)" + (
            ' and, of the trust base, only the ones its header allows (' +
            ', '.join(a for a, _ in allowed_axioms(kg)) + ')' if allowed_axioms(kg) else ''),
    }
    return re.sub(r'\{\{(\w+)\}\}', lambda mt: vals[mt.group(1)], t)


def strip_experiment_section(t):
    """etc/dsv/README.md without its section on the experiment scripts (to the next `## `)."""
    return re.sub(r'(?ms)^' + re.escape(EXPERIMENT_SECTION) + r'\n.*?(?=^## |\Z)', '', t).rstrip('\n') + '\n'


def export_challenge(kit, kg, dest, skill=True, skill_from=None, code_changes='allowed', allow_dirty=False):
    import hashlib
    import shutil
    dest = os.path.abspath(dest)
    if os.path.exists(dest) and os.listdir(dest):
        sys.exit(f'kitgen: {dest} is not empty')
    git = lambda *a: subprocess.run(['git', *a], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    head = git('rev-parse', 'HEAD')
    dirty = git('status', '--porcelain', '--untracked-files=no')
    if dirty and not allow_dirty:
        sys.exit('kitgen: the work tree has uncommitted changes (commit them, or --allow-dirty)')
    allow, others, roots, exs, stmt, tiers, imports = challenge_plan(kit, kg)
    os.makedirs(dest, exist_ok=True)
    lab = dest.rstrip('/') + '.lab'
    os.makedirs(lab, exist_ok=True)
    # the run's opening prompt (the lab's: never in the agent's tree)
    open(os.path.join(lab, 'prompt.txt'), 'w').write(challenge_prompt(kit, kg))
    left = {}
    files = tracked()
    for f in files:
        why = excluded(f, kit, allow, others, roots, exs)
        if why:
            left[f] = why
    # the landed statement's premise classes (the reference solution) are left out unless a shipped
    # module other than the statement imports them (rabia's proto Spec: gen-init's `message` init)
    kept = {f[:-5].replace('/', '.') for f in files if f.endswith('.lean') and f not in left}
    for _, _, cls in premises(kg['statement']):
        for c in cls:
            w = find_class(c)
            if not w:
                continue
            cm_ = w[0][:-5].replace('/', '.')
            if not any(cm_ in imports.get(x, []) for x in kept if x != stmt):
                left[w[0]] = 'a landed premise class (the reference solution)'
    # keep the Lean trees closed under imports: a module importing a left-out one is left out too
    kept = {f[:-5].replace('/', '.') for f in files if f.endswith('.lean') and f not in left}
    changed = True
    while changed:
        changed = False
        for m in sorted(kept):
            miss = [i for i in imports.get(m, []) if i not in kept]
            if miss and m not in allow:
                kept.discard(m)
                left[mod_path(m)] = f'imports the left-out {miss[0]}'
                changed = True
    # the other examples' translations no shipped module imports
    for m in prune_translations(kept, imports, exs):
        kept.discard(m)
        left[mod_path(m)] = f"another example's translation ({example_of(m, exs)['name']}), imported by nothing shipped"
    for f in files:
        if f in left:
            continue
        if f.startswith(SKILL + '/') and (not skill or skill_from):
            continue
        s, d = os.path.join(ROOT, f), os.path.join(dest, f)
        if os.path.islink(s) or not os.path.isfile(s):
            continue
        os.makedirs(os.path.dirname(d), exist_ok=True)
        shutil.copy2(s, d)
        if f == 'etc/dsv/README.md':
            open(d, 'w').write(strip_experiment_section(open(s).read()))
    # the checks' data in the challenge's terms: tier-check's lists without the left-out modules (it
    # refuses a listed module the tree lacks), and gen-init's outputs the export left out (another
    # kit's `InitLinked`: a linking module, its proof), which CHALLENGE.txt lists for gen-init to skip
    exported = {f[:-5].replace('/', '.') for f in files if f.endswith('.lean') and f not in left} | \
        {proof_module(kg), kitlibs_module(kg), kitlibs_instance_module(kg)}
    tier_left = filter_tier_lists(dest, exported)
    # (the left-out examples' are skipped whole, `left-kit:`/`left-part:`)
    gen_left = sorted(p_ for p_ in gen_init_list() if p_ in left and not
                      (p_.endswith('.lean') and example_of(p_[:-5].replace('/', '.'), exs)))
    # the skill from another revision
    skill_tree = 'none'
    if skill:
        rev = skill_from or 'HEAD'
        skill_tree = git('rev-parse', f'{rev}:{SKILL}')
        if skill_from:
            arc = subprocess.run(['git', 'archive', '--format=tar', rev, SKILL], cwd=ROOT, capture_output=True)
            subprocess.run(['tar', '-x', '-C', dest], input=arc.stdout, check=True)
    # the goal's file: the statement's proof, a `sorry`
    pp, pkg, thm = pkg_path(kg), kg['lean_pkg'], kg['statement']['theorem']
    pf = os.path.join(dest, 'Dsverify', 'Proof', pp, 'TopLevelRobustness.lean')
    os.makedirs(os.path.dirname(pf), exist_ok=True)
    # (with the allowlisted axioms' modules the statement lacks: the comparator's challenge needs them)
    axf, axmiss = axiom_modules([a for a, _ in allowed_axioms(kg)], imports)
    if axmiss:
        sys.exit('kitgen: allowlisted axioms not declared in any module of the tree:\n  ' + '\n  '.join(axmiss))
    vimps = [i for i in IMP.findall(kitlibs_spec_file(kit, kg)) if i != kitlibs_module(kg)]
    axmods = set(axf.values()) - closure(vimps, imports) - {stmt}
    lost = sorted(m for m in axmods if mod_path(m) in left)
    if lost:
        sys.exit('kitgen: the export would leave out allowlisted axioms\' modules:\n  ' + '\n  '.join(lost))
    goal_stub = stub_with_axioms(PROOF_STUB.format(spec=stmt, pkg=pkg, thm=thm,
                                                   spec_file=f'Dsverify/Spec/{pp}/TopLevelRobustness.lean'),
                                 stmt, axmods)
    open(pf, 'w').write(goal_stub)
    # the statement: the KitLibs variant, over the agent's `KitLibs` (shipped empty, from the
    # template) and its non-vacuity module (a `sorry` stub, which kitlibs-check refuses)
    sf = os.path.join(dest, 'Dsverify', 'Spec', pp, 'TopLevelRobustness.lean')
    open(sf, 'w').write(kitlibs_spec_file(kit, kg))
    open(os.path.join(dest, mod_path(kitlibs_module(kg))), 'w').write(kitlibs_file(kit, kg))
    nvf = os.path.join(dest, mod_path(kitlibs_instance_module(kg)))
    os.makedirs(os.path.dirname(nvf), exist_ok=True)
    open(nvf, 'w').write(KITLIBS_STUB.format(kitlibs=mod_path(kitlibs_module(kg)), conf=kitlibs_conf_name(kit),
                                             stmt=stmt, pkg=pkg, instances=kg.get('kitlibs_check', {}).get(
                                                 'stub_instances', 'Net.netExts Net.netExtsSemantics '
                                                 'Net.netExtsInterp Net.netExts_hasNet')))
    # the fixed files: the statement, TopLevelDefs, the statement's other kit modules
    fixed = [f'Dsverify/Spec/{pp}/TopLevelRobustness.lean', f'Dsverify/Proof/{pp}/TopLevelDefs.lean']
    fixed += sorted(mod_path(m) for m, why in allow.items() if why == 'statement' and mod_path(m) not in fixed)
    nv = kitlibs_instance_module(kg)
    # kitlibs-check's conf and the fixed modules (the challenge's as exported, the packages' and
    # Lean's; not the agent's KitLibs, its instance, the goal's file)
    conf = kitlibs_conf(kit, kg, head)
    mine = {kitlibs_module(kg), kitlibs_instance_module(kg), proof_module(kg)}
    fixed_mods = sorted((lean_modules(dest) | package_modules()) - mine)
    open(os.path.join(dest, kitlibs_conf_name(kit)), 'w').write(conf)
    open(os.path.join(dest, kitlibs_fixed_name(kit)), 'w').write('\n'.join(fixed_mods) + '\n')
    checks = [f'python3 etc/goose.py --check --project dsv-{kit}']
    if os.path.isdir(os.path.join(ROOT, 'etc', 'proph-patches', f'dsv-{kit}')):
        checks.append(f'python3 etc/proph_patch.py --project dsv-{kit}')
    checks += ['python3 etc/gen-init.py --check', f'python3 etc/dsv/kitgen.py --check --no-codecs {kit}',
               'python3 etc/tier-check.py --check', f'python3 {KITLIBS_CHECK} {kitlibs_conf_name(kit)}']
    cm = fill_template(kit, kg, head, fixed, nv, checks, code_changes)
    open(os.path.join(dest, 'CLAUDE.md'), 'w').write(cm)
    # kitgen's generated files the challenge leaves out (the proof's skeleton, Mains: the kit's
    # proofs), which `kitgen --check` in the challenge then skips
    gen = generated(kit, kg)
    omitted = sorted(f for f in gen if not os.path.exists(os.path.join(dest, f)) or
                     f == f'Dsverify/Proof/{pp}/TopLevelRobustness.lean')
    with open(os.path.join(dest, 'CHALLENGE.txt'), 'w') as fh:
        fh.write(f'source: {head}{" (dirty)" if dirty else ""}\nkit: {kit}\n'
                 f'skill: {skill_tree}{" from " + skill_from if skill_from and skill else ""}\n'
                 f'claude-md: sha256 {hashlib.sha256(cm.encode()).hexdigest()}\n'
                 f'statement: kitlibs\n')
        for f in omitted:
            fh.write(f'omitted: {f}\n')
        for f in gen_left:
            fh.write(f'left-gen-init: {f}\n')
        fh.write(left_example_lines(exs))
    # the lab's files (outside the agent's tree): the comparator's, and the manifest
    c = os.path.join(lab, 'comparator')
    os.makedirs(c, exist_ok=True)
    import json
    pin = perennial_pin()
    gomod = re.search(r'(?m)^module (\S+)', open(os.path.join(ROOT, kg['go_module_dir'], 'go.mod')).read()).group(1)
    open(os.path.join(c, 'challenge.conf'), 'w').write(
        f'# the comparator\'s check of the goal (etc/dsv/statement/comparator-check.sh\'s conventions),\n'
        f'# written by {ME} --export-challenge {kit} from etcd-grove {head}\n'
        f'theorem=Perennial.{pkg}.{thm}\nsolution={proof_module(kg)}\nlayout=Dsverify\n'
        f'gomodule={gomod}\ntest=./{kg["go_pkg_dir"]}\nperennial={pin}\n'
        f'# the challenge is the exported tree (etcd-grove\'s translations and infrastructure), not Goose\'s\n'
        f'# output regenerated by the lab: the statement\'s module over it\n'
        f'tree=etcd-grove {head}\nstatement={stmt}\n'
        + ''.join(f'allowed_axioms={a}\n' for a, _ in allowed_axioms(kg)))
    open(os.path.join(c, 'Challenge.lean'), 'w').write(
        f'/-\nThe comparator\'s challenge: `{thm}.spec`, its proof a `sorry` (the exported tree\'s\n'
        f'`Dsverify/Proof/{pp}/TopLevelRobustness.lean`). Written by {ME} --export-challenge {kit}.\n-/\n'
        + goal_stub)
    # kitlibs-check as the lab runs it: its own copies (the agent could edit the tree's)
    kd = os.path.join(lab, 'kitlibs-check')
    os.makedirs(kd, exist_ok=True)
    for f in (KITLIBS_CHECK, 'etc/KitLibsCheck.lean'):
        shutil.copy2(os.path.join(ROOT, f), kd)
    open(os.path.join(kd, os.path.basename(kitlibs_conf_name(kit))), 'w').write(conf)
    open(os.path.join(kd, os.path.basename(kitlibs_fixed_name(kit))), 'w').write('\n'.join(fixed_mods) + '\n')
    # what the challenge needs offline (no network in a run): the lab's image provides it
    write_offline(lab, dest, head, pin)
    with open(os.path.join(lab, 'MANIFEST.txt'), 'w') as fh:
        fh.write(f'# kitgen --export-challenge {kit} {dest}: etcd-grove {head}, Perennial {pin}\n')
        for m, why in sorted(allow.items()):
            fh.write(f'allow {m} {why} {tiers[m]}\n')
        for m, why in sorted(others.items()):
            fh.write(f'other {m} {why} {tiers[m]}\n')
        for f, why in sorted(left.items()):
            fh.write(f'left {f} ({why})\n')
        for x in tier_left:
            fh.write(f'left {x} (names a left-out module)\n')
        fh.write(f'left etc/dsv/README.md#{EXPERIMENT_SECTION[3:]} (the section on the experiment scripts: '
                 f'stripped from the exported README)\n')
    return allow, others, left, omitted


# ---------------------------------------------------------------------------------------------
# Shared with etc/challenge-export.py (the plain examples' export, notes/plain-export.md), which
# imports this file: the export's steps that do not depend on a kit

_PLAIN = None


def plain_parts():
    """The plain examples, each in a Lean part of its own (notes/vr-plain-plan.md): name -> {root, tcb (its
    trust-base collection), owned (its Lean package path, when etc/challenges/ configures it), gen (it is
    an entry of etc/gen-init.py's `PLAIN_PARTS`)}, from `PLAIN_PARTS` and etc/challenges/*.toml (the
    exportable ones). A kit's export leaves each of them out; a plain export, every other one."""
    global _PLAIN
    if _PLAIN is None:
        import tomllib
        spec = importlib.util.spec_from_file_location('kitgen_geninit', os.path.join(ROOT, 'etc', 'gen-init.py'))
        gi = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(gi)
        _PLAIN = {p_.name: dict(root=p_.root, tcb=f'etc/tcb-collections/{p_.name}.txt', owned=None, gen=True)
                  for p_ in gi.PLAIN_PARTS}
        d = os.path.join(ROOT, PLAIN_EXPORT[1])
        for f in sorted(os.listdir(d)) if os.path.isdir(d) else []:
            if f.endswith('.toml'):
                c = tomllib.load(open(os.path.join(d, f), 'rb'))
                e = _PLAIN.setdefault(f[:-5], dict(root=c['root'], gen=False))
                e.update(root=c['root'], tcb=c.get('tcb_collection', f'etc/tcb-collections/{f[:-5]}.txt'),
                         owned=c.get('owned'))
    return _PLAIN


# (2026-12-01, plain-export-2) A challenge ships none of another example's Lean but the translations
# something shipped imports: not its proofs, not its `Base`/`Init`/`PkgTable` either (until then both
# exports kept every example's gen-init outputs, with what they import, for `gen-init --check`: hraft's
# `Base` imports brought its protocol library, ~20 modules and ~600 theorems, into every challenge).
# CHALLENGE.txt's `left-kit:`/`left-part:` lines name the examples left out, whose generation
# etc/gen-init.py then skips (notes/plain-export.md).
TRANSLATION_TREES = ('Code', 'GeneratedProof', 'TrustedCode', 'ManualProof')


def other_examples(kit=None, plain=None):
    """Every example but the kit `kit` or the plain example `plain` (by name): a list of {name, kind
    ('kit': a Dsverify kit, `left-kit:`; 'part': a plain part, `left-part:` when etc/gen-init.py has its
    entry), prefixes (its whole Lean trees, as module prefixes), paths (its Lean package paths: a
    module of `Spec`/`Proof` with one of them is the example's wherever it is)}."""
    out = []
    for k, m in kit_files().items():
        if not (hasattr(m, 'KITGEN') or hasattr(m, 'GOOSE')) or k == kit:
            continue
        roots = kit_roots(m)
        # (the same system in the other form, swiftpaxos's kit beside its plain part: left out by its
        # trees only, its package path being the exported example's too)
        out.append(dict(name=k, kind='kit', gen=True, paths=[] if k == plain else roots,
                        prefixes=[f'Dsverify.{t}.{r}' for r in roots
                                  for t in ('Spec', 'Proof') + TRANSLATION_TREES]))
    mine = plain_parts().get(plain, {}).get('root')
    for n, p_ in plain_parts().items():
        if n == plain or p_['root'] == mine:
            continue
        out.append(dict(name=n, kind='part', gen=p_['gen'], paths=[p_['owned']] if p_['owned'] and n != kit else [],
                        prefixes=[p_['root']]))
    return out


def example_of(m, exs):
    """The example of `exs` whose Lean module `m` is, or None."""
    for e in exs:
        if any(m == x or m.startswith(x + '.') for x in e['prefixes']) or \
                any(f'.{t}.{x}.' in f'.{m}.' for t in ('Spec', 'Proof') for x in e['paths']):
            return e
    return None


def is_translation(m):
    return any(f'.{t}.' in f'.{m}.' for t in TRANSLATION_TREES)


def prune_translations(kept, imports, exs):
    """Of the import-closed module set `kept`, the other examples' translations that no other kept
    module imports (directly or not): the export leaves them out too."""
    core = [m for m in kept if not example_of(m, exs)]
    need = closure(core, {m: [i for i in imports.get(m, []) if i in kept] for m in kept})
    return sorted(m for m in kept if m not in need and example_of(m, exs))


DECL_THM = re.compile(r'(?m)^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*'
                      r'(?:theorem|lemma)\s')


def other_example_leaks(dest, exs):
    """The export test (every export runs it, in its leak check): the modules of the exported tree
    `dest` that are another example's (`exs`, `other_examples`) and under a `Proof` or `Spec` tree,
    with a `theorem` or `lemma` (comments aside): (leaks [(module, example)], how many of the other
    examples' modules the tree holds at all, of which translations)."""
    leaks, n, nt = [], 0, 0
    for m in sorted(lean_modules(dest)):
        e = example_of(m, exs)
        if not e:
            continue
        n += 1
        if is_translation(m):
            nt += 1
            continue
        if not ({'Proof', 'Spec'} & set(m.split('.'))):
            continue
        t = open(os.path.join(dest, mod_path(m)), errors='replace').read()
        if DECL_THM.search(COMMENT.sub('', t)):
            leaks.append((m, e['name']))
    return leaks, n, nt


DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
                  r'(axiom|theorem|lemma)\s+([^\s:({\[]+)')
SCOPE = re.compile(r'^(?:noncomputable\s+|@\[[^\]]*\]\s*|public\s+)*(namespace|section|end)\b\s*([\w.«»\'!?]*)')


def decls(m):
    """(kind, full name) of each `axiom`/`theorem`/`lemma` of module `m`, its namespaces resolved (`_root_.`
    honoured), read off the source text."""
    f = os.path.join(ROOT, mod_path(m))
    if not os.path.exists(f):
        return []
    out, stack = [], []
    for line in COMMENT.sub('', open(f, errors='replace').read()).splitlines():
        sm = SCOPE.match(line)
        if sm:
            kind, name = sm.groups()
            if kind == 'end':
                if stack:
                    stack.pop()
            else:
                stack.append(name if kind == 'namespace' else '')
            continue
        dm = DECL.match(line)
        if dm:
            n = dm.group(2)
            full = n[len('_root_.'):] if n.startswith('_root_.') else \
                '.'.join(x for x in stack + [n] if x)
            out.append((dm.group(1), full))
    return out


def axiom_modules(names, imports):
    """The declaring module of each axiom of `names` (full names) among the repository's modules
    `imports`: (found: name -> module, the names not found)."""
    want = set(names)
    if not want:
        return {}, []
    shorts = {w.rsplit('.', 1)[-1] for w in want}
    found = {}
    for m in imports:
        f = os.path.join(ROOT, mod_path(m))
        if not os.path.exists(f):
            continue
        t = open(f, errors='replace').read()
        if 'axiom' not in t or not any(x in t for x in shorts):
            continue
        for kind, full in decls(m):
            if kind == 'axiom' and full in want:
                found[full] = m
    return found, sorted(want - set(found))


def stub_with_axioms(stub, stmt, axmods):
    """A goal stub that imports, besides the statement `stmt`, the modules `axmods` (declaring allowlisted
    axioms the statement's closure lacks: the comparator's challenge environment must have every permitted
    axiom, else lean4export stops on the first, plain-export-2, 2026-12-01)."""
    imp = f'public import {stmt}\n'
    return stub.replace(imp, imp + ''.join(f'public import {m}\n' for m in sorted(axmods)), 1)


def left_example_lines(exs):
    """CHALLENGE.txt's lines naming the examples left out, for etc/gen-init.py to skip."""
    return ''.join(f'left-{e["kind"]}: {e["name"]}\n' for e in exs if e['gen'])


def filter_tier_lists(dest, exported):
    """tier-check's lists in the exported tree `dest` without the lines naming a module not in
    `exported` (it refuses a listed module the tree lacks); returns the dropped lines, for MANIFEST.txt."""
    tier_left = []
    for tf in ('etc/tier-linking.txt', 'etc/tier-baseline.txt'):
        d = os.path.join(dest, tf)
        if not os.path.exists(d):
            continue
        keep = []
        for line in open(d):
            mods = line.split('#', 1)[0].split()
            if line.startswith('#') or all(x in exported for x in mods):
                keep.append(line)
            else:
                tier_left.append(f'{tf}: {line.split("#", 1)[0].strip()}')
        open(d, 'w').write(''.join(keep))
    return tier_left


def gen_init_list():
    """Every file etc/gen-init.py generates (its `--list`), as paths."""
    r = subprocess.run([sys.executable, os.path.join(ROOT, 'etc', 'gen-init.py'), '--list'], cwd=ROOT,
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit(f'{ME}: etc/gen-init.py --list failed:\n{r.stderr}')
    return r.stdout.split()


def perennial_pin():
    import json
    return next(x['rev'] for x in json.load(open(os.path.join(ROOT, 'lake-manifest.json')))['packages']
                if x['name'] == 'perennial')


def write_offline(lab, dest, head, pin):
    """`lab`/OFFLINE.txt: what the exported tree `dest` needs with no network."""
    gt = re.search(r'(?m)^GO_TOOLCHAIN = "(\S+)"', open(os.path.join(ROOT, 'etc', 'goose.py')).read())
    gomods = sorted(os.path.relpath(dp, dest) for dp, _, fs in os.walk(dest)
                    if 'go.mod' in fs and '/.lake' not in dp and '/old/' not in dp + '/')
    lt = open(os.path.join(ROOT, 'lean-toolchain')).read().strip()
    with open(os.path.join(lab, 'OFFLINE.txt'), 'w') as fh:
        fh.write(f'# what {os.path.basename(dest)} needs with no network (notes/dsv-skill.md, 5): the lab\'s image\n'
                 f'# provides each; checked against etcd-grove {head}\n'
                 f'lean-toolchain: {lt}\n'
                 f'perennial: {pin} (built: .lake/packages/perennial with its packages, as lake-manifest.json pins)\n'
                 f'go-toolchain: {gt.group(1) if gt else "?"} (etc/goose.py GO_TOOLCHAIN; GOTOOLCHAIN=local with it on PATH)\n'
                 f'go-toolchain: go1.27.1 (etc/gates.sh\'s; the examples\' tests)\n'
                 f'# the Go modules whose dependencies must be in GOMODCACHE (`go mod download` in each, with\n'
                 f'# GOFLAGS=-modcacherw): the kit\'s, the models\', etc/prophcheck (prophcheck\'s module) and the rest\n')
        for d in gomods:
            fh.write(f'go-module: {d}\n')


def lean_modules(dest):
    present = set()
    for dp, dirs, fs in os.walk(dest):
        if dp == dest:
            dirs[:] = [d for d in dirs if d not in ('.lake', '.git', 'examples', 'models', 'third_party',
                                                    'old', 'etc', 'notes', 'issues', 'nonissues', '.claude')]
        for f in fs:
            if f.endswith('.lean'):
                present.add(os.path.relpath(os.path.join(dp, f), dest)[:-5].replace(os.sep, '.'))
    return present


# Names the export must not carry: the people of the project (refused) and the sessions' handles
# (reported), as etc/dsv/leak-names.txt lists them (with the allow-list) and etc/sessions.txt
# registers them (its handles and GitHub accounts). The export leaves both files out.
LEAK_NAMES = 'etc/dsv/leak-names.txt'


def leak_names():
    """(the people's names' regex: refused; the handles' regex: reported; the allow-list), or None
    without the list."""
    lst = os.path.join(ROOT, LEAK_NAMES)
    if not os.path.exists(lst):
        return None
    people, handles, allow = [], [], []
    for line in open(lst):
        if not line.strip() or line.startswith('#'):
            continue
        fs = line.rstrip('\n').split('\t')
        if fs[0] == 'allow':
            allow.append((re.compile(fs[1]), re.compile(fs[2]), fs[3]))
        else:
            {'person': people, 'handle': handles}[fs[0]].append(fs[1])
    reg = os.path.join(ROOT, 'etc', 'sessions.txt')
    if os.path.exists(reg):
        for line in open(reg):
            if line.strip() and not line.startswith('#'):
                fs = [x.strip() for x in line.split('|')]
                handles += [re.escape(x) for x in (fs[0], fs[3] if len(fs) > 3 else '') if x and x != '-']
    return (re.compile('(?i:' + '|'.join(people) + ')'),
            re.compile(r'(?<![\w-])(?:' + '|'.join(handles) + r')(?![\w-])'), allow)


def name_check(dest):
    """Every match of the people's names and the sessions' handles in the exported tree's text files,
    but those the allow-list covers: (failures, warnings)."""
    names = leak_names()
    if names is None:
        return [], [f'name: no {LEAK_NAMES} in {ROOT}: the names were not checked']
    bad_re, warn_re, allow = names
    bad, warn = [], {}
    for dp, dirs, fs in os.walk(dest):
        dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
        for f in fs:
            full = os.path.join(dp, f)
            rel = os.path.relpath(full, dest)
            if os.path.islink(full):
                continue
            try:
                data = open(full, 'rb').read()
            except OSError:
                continue
            if b'\0' in data[:8192]:
                continue
            text = data.decode('utf-8', errors='replace')
            rules = [m for p, m, _ in allow if p.search(rel)]
            for n, line in enumerate(text.splitlines(), 1):
                ok = lambda mt: any(a.start() <= mt.start() and mt.end() <= a.end()
                                    for r in rules for a in r.finditer(line))
                for mt in bad_re.finditer(line):
                    if not ok(mt):
                        bad.append(f'name: {rel}:{n}: {mt.group(0)!r} in {line.strip()[:120]!r}')
                for mt in warn_re.finditer(line):
                    if not ok(mt):
                        warn.setdefault(mt.group(0), set()).add(rel)
    return bad, [f'handle: {h} in {len(fs)} file(s), e.g. {min(fs)}' for h, fs in sorted(warn.items())]


def leak_check(kit, kg, dest):
    """After an export, on the tree as written: (1) of the kit's trees only the allow-list (and the
    goal's stub); (2) of the other kits' trees only what the plan keeps; (3) no notes, no
    `old/dsverify`, nothing of `.claude` but the skill, no other kit's tcb baseline; (4) every import
    of a module this repository has is present (or reported); (5) no `sorry` in the statement's
    closure but Goose's instances of axiomatized types. Returns (failures, warnings, counts)."""
    allow, others, roots, exs, stmt, tiers, imports = challenge_plan(kit, kg)
    present = lean_modules(dest)
    goal = proof_module(kg)
    bad, warn = [], []
    for m in sorted(present):
        if in_roots(m, roots):
            if m not in allow and m not in (goal, kitlibs_module(kg), kitlibs_instance_module(kg)):
                bad.append(f'leak: {m} (the kit\'s, not on the allow-list)')
        elif (e := example_of(m, exs)) and not is_translation(m) and m not in others:
            bad.append(f"leak: {m} (another example's, {e['name']})")
    # the export test: no other example's Spec/Proof module with a theorem or lemma
    leaks, _, _ = other_example_leaks(dest, exs)
    bad += [f"leak: {m} (another example's ({e}), with theorems)" for m, e in leaks]
    for p in ('notes', 'old/dsverify', 'etc/kitlibs-check-test'):
        if os.path.exists(os.path.join(dest, p)):
            bad.append(f'leak: {p}/')
    # the experiment scripts, the prompt's template, the README's section on them
    for f in EXPERIMENT + (PROMPT_TEMPLATE, 'etc/dsv/statement') + PLAIN_EXPORT:
        if os.path.exists(os.path.join(dest, f)):
            bad.append(f'leak: {f} (the experiment scripts)')
    rd = os.path.join(dest, 'etc', 'dsv', 'README.md')
    if os.path.exists(rd) and re.search(r'(?m)^' + re.escape(EXPERIMENT_SECTION) + r'$', open(rd).read()):
        bad.append('leak: etc/dsv/README.md has the section on the experiment scripts')
    cl = os.path.join(dest, '.claude')
    if os.path.isdir(cl):
        for dp, _, fs in os.walk(cl):
            for f in fs:
                rel = os.path.relpath(os.path.join(dp, f), dest)
                if not rel.startswith(SKILL + '/'):
                    bad.append(f'leak: {rel}')
    tc = os.path.join(dest, 'etc', 'tcb-collections')
    if os.path.isdir(tc):
        bad += [f'leak: etc/tcb-collections/{f}' for f in os.listdir(tc)
                if f.startswith('dsv-') and f != f'dsv-{kit}.txt']
    texts = {m: open(os.path.join(dest, mod_path(m)), errors='replace').read() for m in present}
    if texts.get(stmt) != kitlibs_spec_file(kit, kg):
        bad.append(f'statement: {mod_path(stmt)} is not the KitLibs variant')
    for f in (kitlibs_conf_name(kit), kitlibs_fixed_name(kit)):
        if not os.path.exists(os.path.join(dest, f)):
            bad.append(f'missing: {f}')
    for m, t in sorted(texts.items()):
        for i in IMP.findall(t):
            if i not in present and os.path.exists(os.path.join(ROOT, mod_path(i))):
                (bad if (in_roots(m, roots) or m in others) else warn).append(
                    f'open import: {m} imports {i}, not exported')
    cs = closure([stmt], {m: [i for i in IMP.findall(texts[m]) if i in present] for m in present})
    goose_sorry = 0
    for m in sorted(cs):
        t = texts[m]
        if '.GeneratedProof.' in f'.{m}.':
            goose_sorry += len(GOOSE_SORRY.findall(t))
            t = GOOSE_SORRY.sub('', t)
        if SORRY.search(COMMENT.sub('', t)):
            bad.append(f'sorry: {m} (in the statement\'s closure)')
    nb, nw = name_check(dest)
    return bad + nb, warn + nw, (len(present), len(cs), goose_sorry)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('kits', nargs='*')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--audit', action='store_true')
    ap.add_argument('--scaffold', action='store_true')
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--no-codecs', action='store_true')
    ap.add_argument('--export-challenge', metavar='DIR')
    ap.add_argument('--leak-check', metavar='DIR')
    ap.add_argument('--no-skill', action='store_true', help='export without the dsverify skill (the control arm)')
    ap.add_argument('--skill-from', metavar='REV', help="the skill as of REV's .claude/skills/dsverify")
    ap.add_argument('--code-changes', default='allowed', choices=['allowed', 'not allowed'])
    ap.add_argument('--allow-dirty', action='store_true')
    a = ap.parse_args()
    kits = load_kits()
    for k in a.kits:
        if k not in kits:
            sys.exit(f'kitgen: no KITGEN in etc/dsv/{k}.py')
    names = a.kits or sorted(kits)
    if a.export_challenge or a.leak_check:
        if len(a.kits) != 1:
            sys.exit('kitgen: --export-challenge/--leak-check take one kit')
        k = a.kits[0]
        if a.export_challenge:
            allow, others, left, omitted = export_challenge(
                k, kits[k], a.export_challenge, skill=not a.no_skill, skill_from=a.skill_from,
                code_changes=a.code_changes, allow_dirty=a.allow_dirty)
            print(f'kitgen: exported {k} to {a.export_challenge} ({"no skill" if a.no_skill else "with the skill"}): '
                  f'{len(allow)} of the kit\'s modules (the allow-list), {len(others)} of other kits\', '
                  f'{len(left)} tracked files left out, {len(omitted)} generated files omitted; '
                  f'the lab\'s files in {a.export_challenge.rstrip("/")}.lab')
        d = os.path.abspath(a.export_challenge or a.leak_check)
        bad, warn, (n, ns, gs) = leak_check(k, kits[k], d)
        for b in bad:
            print(f'kitgen: {b}')
        for w in warn:
            print(f'kitgen: warning: {w}')
        print(f'kitgen: leak check {"FAILED" if bad else "ok"} ({n} Lean modules; the statement\'s closure {ns} '
              f'modules, {"not " if any(b.startswith("sorry") for b in bad) else ""}sorry-free but Goose\'s '
              f'{gs} instances of axiomatized types; {len(warn)} warnings)')
        sys.exit(1 if bad else 0)
    if a.audit:
        for k in names:
            audit(k, kits[k])
        return
    if a.scaffold:
        for k in names:
            for f, txt in {**start_scaffold(k, kits[k]), **nonvacuity_scaffold(k, kits[k])}.items():
                p = os.path.join(ROOT, f)
                if os.path.exists(p):
                    print(f'kitgen: {f} exists; left as it is')
                else:
                    os.makedirs(os.path.dirname(p), exist_ok=True)
                    open(p, 'w').write(txt)
                    print(f'kitgen: wrote the scaffold {f}')
        return
    bad, nfiles = [], 0
    ch = os.path.join(ROOT, 'CHALLENGE.txt')  # an exported challenge: its omitted generated files
    cht = open(ch).read() if os.path.exists(ch) else ''
    omitted = set(re.findall(r'(?m)^omitted: (\S+)$', cht))
    for k in names:
        files = {f: t for f, t in generated(k, kits[k]).items() if f not in omitted}
        if re.search(r'(?m)^statement: kitlibs$', cht) and re.search(rf'(?m)^kit: {k}$', cht):
            # an exported challenge's statement is the KitLibs variant
            files[os.path.join('Dsverify', 'Spec', pkg_path(kits[k]), 'TopLevelRobustness.lean')] = kitlibs_spec_file(k, kits[k])
        for f, txt in sorted(files.items()):
            nfiles += 1
            p = os.path.join(ROOT, f)
            if a.list:
                print(f)
            elif a.check:
                if not os.path.exists(p) or open(p).read() != txt:
                    bad.append(f'differs: {f}')
            else:
                os.makedirs(os.path.dirname(p), exist_ok=True)
                if not os.path.exists(p) or open(p).read() != txt:
                    open(p, 'w').write(txt)
                    print(f'kitgen: wrote {f}')
        if not a.list and not a.no_codecs:
            bad += run_codecs(kits[k], a.check)
    if a.list:
        return
    for b in bad:
        print(f'kitgen: {b}')
    if bad:
        print(f'kitgen: FAILED ({len(bad)} failures, {nfiles} generated files and the codecs; run {ME})')
        sys.exit(1)
    print(f'kitgen: ok ({len(names)} kits, {nfiles} files{" up to date" if a.check else ""})')


if __name__ == '__main__':
    main()

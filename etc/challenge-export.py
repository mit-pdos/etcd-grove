#!/usr/bin/env python3
"""challenge-export: a plain example's proving challenge (notes/plain-export.md), from its configuration
`etc/challenges/<example>.toml`, for the dsverify lab's runs: the same lab inputs as `etc/dsv/kitgen.py
--export-challenge` writes for a kit, for an example in the plain form (its own Lean part, a hand-written
statement taking no premise, no kit file; notes/vr-plain-plan.md). No KitLibs variant, no kitlibs-check:
the statement is exported byte for byte.

Usage:
  etc/challenge-export.py EXAMPLE DIR      export the challenge to DIR (the agent's tree) and DIR.lab (the
                                           lab's files), then run the leak check on DIR
      --no-skill                           without the dsverify skill (the control arm)
      --skill-from REV                     the skill as of REV's .claude/skills/dsverify
      --code-changes allowed|'not allowed' (CLAUDE.md; default allowed)
      --allow-dirty                        export from a work tree with uncommitted changes (noted)
  etc/challenge-export.py --leak-check EXAMPLE DIR    the leak check of an exported tree
  etc/challenge-export.py --plan EXAMPLE   print what an export would give and leave out (writes nothing)
  etc/challenge-export.py --check          every configuration loads and its plan holds (pure Python, no
                                           Lean: the gates' check)

What DIR holds: the tracked tree, but the example's own proofs (every module of its `proof_roots` that is
neither in the statement's import closure nor `give`n), every other example's Lean (the kits' trees, the
other plain parts': their proofs, their `Base`/`Init`/`PkgTable` too; only the translations a shipped
module imports stay), and what the lab keeps to itself (notes, coordination, the experiment scripts,
this script and etc/challenges/); the goal's file as a `sorry` stub; CLAUDE.md from
etc/challenges/challenge-CLAUDE.md; the skill; CHALLENGE.txt (provenance; `left-gen-init:` lines, the
generated files gen-init --check skips while absent; `left-kit:`/`left-part:` lines, the examples whose
generation it skips). DIR.lab: prompt.txt (from
etc/challenges/challenge-prompt.txt), comparator/challenge.conf (with `allowed_axioms=`) and
comparator/Challenge.lean, OFFLINE.txt, MANIFEST.txt.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ME = 'etc/challenge-export.py'
CONF_DIR = 'etc/challenges'
TEMPLATE = 'etc/challenges/challenge-CLAUDE.md'
PROMPT_TEMPLATE = 'etc/challenges/challenge-prompt.txt'

# kitgen's export helpers (the parts that do not depend on a kit)
_spec = importlib.util.spec_from_file_location('kitgen', os.path.join(ROOT, 'etc', 'dsv', 'kitgen.py'))
kg = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(kg)

KEYS = {'title': str, 'project': str, 'root': str, 'go_dir': str, 'go_pkg_dir': str, 'statement': str,
        'proof': str, 'namespace': str, 'theorem': str, 'proof_roots': list, 'owned': str, 'give': list,
        'tcb_collection': str, 'allowed_axioms': list, 'prompt': dict, 'checks': list, 'premises': str}
REQUIRED = ('project', 'root', 'go_dir', 'go_pkg_dir', 'statement', 'proof', 'namespace', 'theorem',
            'proof_roots', 'owned', 'prompt')


def die(msg):
    sys.exit(f'challenge-export: {msg}')


def examples():
    d = os.path.join(ROOT, CONF_DIR)
    return sorted(f[:-5] for f in os.listdir(d) if f.endswith('.toml'))


def load(ex):
    """The example's configuration, checked for shape."""
    p = os.path.join(ROOT, CONF_DIR, f'{ex}.toml')
    if not os.path.exists(p):
        die(f'no {CONF_DIR}/{ex}.toml (the examples: {", ".join(examples())})')
    c = tomllib.load(open(p, 'rb'))
    for k, v in c.items():
        if k not in KEYS:
            die(f'{CONF_DIR}/{ex}.toml: unknown key {k!r}')
        if not isinstance(v, KEYS[k]):
            die(f'{CONF_DIR}/{ex}.toml: {k} is not a {KEYS[k].__name__}')
    for k in REQUIRED:
        if k not in c:
            die(f'{CONF_DIR}/{ex}.toml: no {k!r}')
    for k in ('system', 'check'):
        if not str(c['prompt'].get(k, '')).strip():
            die(f'{CONF_DIR}/{ex}.toml: prompt has no {k!r}')
    for a in c.get('allowed_axioms', []):
        if not (isinstance(a, dict) and set(a) == {'name', 'why'} and
                re.fullmatch(r"Perennial(\.[\w']+)+", a['name'])):
            die(f'{CONF_DIR}/{ex}.toml: allowed_axioms entry {a!r} is not {{name = "Perennial.<full name>", why = ...}}')
    c.setdefault('title', ex)
    c.setdefault('give', [])
    c.setdefault('checks', [])
    c.setdefault('allowed_axioms', [])
    c.setdefault('tcb_collection', f'etc/tcb-collections/{ex}.txt')
    # (rabia, 2026-12-01) the goal's premises, said in CLAUDE.md (default: none)
    c.setdefault('premises', 'the statement takes no premise')
    c['name'] = ex
    for m in (c['statement'], c['proof']):
        if not under(m, c['proof_roots']):
            die(f'{CONF_DIR}/{ex}.toml: {m} is not under proof_roots')
    return c


def pattern(p):
    """A `give` pattern as a regular expression: `**` any name parts (one or more), `*` one."""
    return re.escape(p).replace(r'\*\*', '\0').replace(r'\*', r'[^.]+').replace('\0', r'.+')


def under(m, roots):
    return any(m == r or m.startswith(r + '.') for r in roots)


def mod_path(m):
    return m.replace('.', '/') + '.lean'


def path_mod(f):
    return f[:-5].replace('/', '.')


def gomodule(c):
    return re.search(r'(?m)^module (\S+)', open(os.path.join(ROOT, c['go_dir'], 'go.mod')).read()).group(1)


def lean_root(c):
    """The Go module path as the part's trees name it (`github.com/tangledbytes/go-vsr` ->
    `github_com/tangledbytes/go_vsr`), as comparator-check.sh computes it."""
    return '/'.join(re.sub(r'[.-]', '_', x) for x in gomodule(c).split('/'))


def owned_trees(c):
    """The trees whose `.lean` files are the agent's (challenge.conf's `owned_tree=` lines, which
    comparator-check.sh takes from the solution): the `proof_roots` as paths, and the part's `Code/` and
    `GeneratedProof/` under the system's Go module path. With the system's package path as its roots
    (rabia, swiftpaxos: zeldovich-coordinator, #76 comment 7327869792) these are the part's four trees
    under the Go module path, the comparator's default; the part's other trees (a library's proofs and
    trust-boundary axioms under its own package path, `runtime/PkgInitDsv`) ship as the environment.
    (2026-12-01, rabia's first export: the whole part's `Spec/` and `Proof/`.)"""
    r = c['root']
    return [x.replace('.', '/') for x in c['proof_roots']] + [
        f'{r}/Code/{lean_root(c)}', f'{r}/GeneratedProof/{lean_root(c)}']


def part_env(c):
    """The part's `Spec/` and `Proof/` outside the agent's trees (`owned_trees`), shipped as the
    environment: CLAUDE.md's "Do not edit" names them (none when the roots are the whole part)."""
    r = c['root']
    own = owned_trees(c)
    own_paths = [t + '/' for t in own]
    return [f'{r}/{t}' for t in ('Spec', 'Proof') if f'{r}/{t}' not in own and any(
        not os.path.join(dp, f)[len(ROOT) + 1:].startswith(tuple(own_paths))
        for dp, _, fs in os.walk(os.path.join(ROOT, r, t)) for f in fs if f.endswith('.lean'))]


def translation(m):
    """A module of a translation (Goose's output, a trusted model), not a proof: never the example's
    proof, wherever its package path appears."""
    return any(f'.{t}.' in f'.{m}.' for t in ('Code', 'GeneratedProof', 'TrustedCode', 'ManualProof'))


def other_examples(c):
    """Every other example (kitgen's `other_examples`): the kits and the other plain parts, with their
    whole Lean trees (`prefixes`) and package paths."""
    exs = kg.other_examples(plain=c['name'])
    return exs, {e['name']: kg.plain_parts()[e['name']] for e in exs if e['kind'] == 'part'}


decls = kg.decls  # (kind, full name) of each axiom/theorem/lemma of a module, off its source text


def axiom_modules(c, imports):
    """Each allowlisted axiom's declaring module (repository modules only; an axiom of a dependency,
    Perennial's, is always there). Exits if one is not found."""
    found, missing = kg.axiom_modules([a['name'] for a in c['allowed_axioms']], imports)
    if missing:
        die('allowlisted axioms not declared in any module of the tree:\n  ' + '\n  '.join(missing))
    return found


def wp_theorems(m):
    """The theorems of `m` that prove a function's spec (a `wp_` name)."""
    return [n for k, n in decls(m) if k in ('theorem', 'lemma') and 'wp_' in n.rsplit('.', 1)[-1]]


def plan(c, gen_paths=None):
    """What the challenge holds of the Lean trees: allow (the example's modules it gives, with why),
    the statement's closure, the example's gen-init outputs it leaves out, the other examples' roots,
    tiers and imports. Exits on a configuration the export cannot honour."""
    tiers, imports = kg._tiers()
    stmt, roots = c['statement'], c['proof_roots']
    if stmt not in imports:
        die(f'the statement {stmt} is not a module of the tree')
    cs = kg.closure([stmt], imports)
    pats = [re.compile('^' + pattern(p) + '$') for p in c['give']]
    gen_paths = kg.gen_init_list() if gen_paths is None else gen_paths
    gen = {path_mod(p) for p in gen_paths if p.endswith('.lean')}
    allow = {}
    for m in imports:
        if under(m, roots) and (m in cs or any(pt.match(m) for pt in pats)):
            allow[m] = 'statement' if m in cs else 'generated' if m in gen else 'given'
    # the allowlisted axioms' modules, given whatever their tier (an axiom `<F>.wp_proof` makes its module
    # a proof module) with the part's modules they import (the vocabulary their statements are in): without
    # them the challenger could not use the axioms. Such a module must hold no proof of a function's spec.
    axm = axiom_modules(c, imports)
    for m in sorted(set(axm.values())):
        if under(m, roots):
            allow.setdefault(m, 'axiom')
    # (the vocabulary of every allowlisted axiom's module, whether that module is the example's or ships
    # as the environment: swiftpaxos's gob axioms, `SwiftPaxos/Proof/encoding/gob/`, are outside its
    # proof_roots and state their specs over the system's codec modules; h41, 2026-12-01)
    for m in sorted(kg.closure(sorted(set(axm.values())), imports)):
        if under(m, roots):
            allow.setdefault(m, 'axiom vocabulary')
    bad = sorted(f'{m}: {", ".join(t)}' for m in allow if allow[m].startswith('axiom') and (t := wp_theorems(m)))
    if bad:
        die('modules giving allowlisted axioms (or their vocabulary) also prove functions\' specs: split the '
            'axioms (and the definitions they are stated in) into a module of their own:\n  ' + '\n  '.join(bad))
    if c['proof'] in allow:
        die(f'the goal module {c["proof"]} is in the statement\'s closure or given')
    bad = sorted(m for m in allow if tiers.get(m) not in ('spec', 'defs') and not allow[m].startswith('axiom'))
    if bad:
        die('the challenge would give proof or linking modules of the example:\n  ' + '\n  '.join(
            f'{m} ({tiers.get(m)})' for m in bad))
    # what the given modules import of the example must be given too (else the tree is not closed, or a
    # proof leaks through an import)
    gclos = kg.closure(list(allow), imports)
    bad = sorted(m for m in gclos if under(m, roots) and m not in allow)
    if bad:
        die('the given modules import modules of the example that are not given:\n  ' + '\n  '.join(bad))
    for p in c['give']:
        if not any(re.match('^' + pattern(p) + '$', m) for m in allow):
            die(f'give pattern {p!r} matches no module')
    gen_left = sorted(p for p in gen_paths if p.endswith('.lean') and under(path_mod(p), roots)
                      and path_mod(p) not in allow)
    # the other examples (the kits, the other plain parts): none of their Lean but the translations a
    # shipped module imports (pruned in the export) -- not their proofs, not their gen-init outputs,
    # which gen-init skips in the challenge (CHALLENGE.txt's `left-kit:`/`left-part:` lines); of their
    # Spec/Proof only what the statement imports (none so far), which the export test checks has no
    # theorem. (Until 2026-12-01 their generated `Init`/`PkgTable` were kept with what they import, and
    # with hraft's `Base`s its protocol library, ~600 theorems, shipped in every challenge.)
    exs, parts = other_examples(c)
    others = {m: 'statement' for m in cs if kg.example_of(m, exs) and not translation(m)}
    return dict(allow=allow, cs=cs, gen_left=gen_left, exs=exs, parts=parts, tiers=tiers,
                imports=imports, gen_paths=gen_paths, others=others)


def excluded(f, c, pl):
    """Why the export leaves tracked file `f` out, or None."""
    top = f.split('/', 1)[0]
    if top == 'notes':
        return 'notes'
    if f == 'CLAUDE.md':
        return 'etcd-grove\'s CLAUDE.md (the template replaces it)'
    if top == '.claude':
        return None if f.startswith(kg.SKILL + '/') else '.claude (not the skill)'
    if f.startswith('old/dsverify/'):
        return 'the lab\'s old harness'
    if top in ('issues', 'nonissues') or f == 'etc/issues-status.py':
        return 'the findings tracker (it names people, sessions and forks\' branches)'
    if f in kg.COORDINATION or f.startswith('etc/gh-inbox-test/'):
        return 'coordination (sessions, people)'
    if f in kg.EXPERIMENT or f == kg.PROMPT_TEMPLATE or f.startswith('etc/dsv/statement/'):
        return 'the experiment scripts (the lab\'s side of a run)'
    if f == ME or f.startswith(CONF_DIR + '/'):
        return 'the plain examples\' export (the lab\'s side)'
    if re.match(r'etc/tcb-collections/dsv-\w+\.txt$', f):
        return 'a kit\'s trust-base baseline'
    for n, p in pl['parts'].items():
        if f == p['tcb']:
            return f'another example\'s trust-base baseline ({n})'
    if f.startswith('etc/kitlibs-check-test/'):
        return 'kitlibs-check\'s validation (rabia\'s reference KitLibs)'
    if f.endswith('.lean'):
        m = path_mod(f)
        if under(m, c['proof_roots']) and m not in pl['allow']:
            return 'the example\'s proof'
        e = kg.example_of(m, pl['exs'])
        if e and not translation(m) and m not in pl['others'] and not under(m, c['proof_roots']):
            return f"another example's Lean ({e['name']})"
    return None


PROOF_STUB = kg.PROOF_STUB


def stub(c, pl):
    """The goal's file as shipped (and the comparator's challenge module but its header): kitgen's stub,
    importing besides the statement the modules declaring the allowlisted axioms that the statement's
    closure lacks. (plain-export-2, 2026-12-01: without them the comparator's challenge environment has no
    such axiom, and lean4export stops on the first, "Constant Perennial.encoding.gob.Decoder.Decode.wp_proof
    not found in environment", swiftpaxos.)"""
    s = PROOF_STUB.format(spec=c['statement'], pkg=c['namespace'], thm=c['theorem'],
                          spec_file=mod_path(c['statement']))
    return kg.stub_with_axioms(s, c['statement'], set(axiom_modules(c, pl['imports']).values()) - pl['cs'])


def axioms_done(c):
    thm, al = c['theorem'], [a['name'] for a in c['allowed_axioms']]
    if not al:
        return f'`#print axioms {thm}` lists only `propext`, `Classical.choice` and `Quot.sound`;'
    return (f'`#print axioms {thm}` lists only `propext`, `Classical.choice` and `Quot.sound`, and of the\n'
            f'   allowlisted axioms at most {", ".join(f"`{a}`" for a in al)}; no other axiom;')


def fill(path, vals):
    t = open(os.path.join(ROOT, path)).read()
    t = re.sub(r'<!-- Template:.*?-->\n\n?', '', t, count=1, flags=re.S)
    return re.sub(r'\{\{(\w+)\}\}', lambda mt: vals[mt.group(1)], t)


def checks(c):
    out = [f'python3 etc/goose.py --check --project {c["project"]}']
    if os.path.isdir(os.path.join(ROOT, 'etc', 'proph-patches', c['project'])):
        out.append(f'python3 etc/proph_patch.py --project {c["project"]}')
    out += ['python3 etc/gen-init.py --check', 'python3 etc/tier-check.py --check'] + c['checks']
    return out


def prompt(c):
    al = [a['name'] for a in c['allowed_axioms']]
    return fill(PROMPT_TEMPLATE, {
        'EXAMPLE': c['name'], 'SYSTEM': c['prompt']['system'].strip(), 'CHECK': c['prompt']['check'].strip(),
        'GO_DIR': c['go_dir'], 'ROOT': c['root'], 'THEOREM': c['theorem'],
        'SPEC_FILE': mod_path(c['statement']), 'PROOF_FILE': mod_path(c['proof']), 'LEAN_ROOT': lean_root(c),
        'OWNED': ', '.join(owned_trees(c)),
        'AXIOMS': "Lean's three axioms (propext, Classical.choice, Quot.sound)" + (
            ' and, of the trust base, only the allowlisted ' + ', '.join(al) if al else '')})


def export(c, dest, skill=True, skill_from=None, code_changes='allowed', allow_dirty=False):
    dest = os.path.abspath(dest)
    if os.path.exists(dest) and os.listdir(dest):
        die(f'{dest} is not empty')
    git = lambda *a: subprocess.run(['git', *a], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    head = git('rev-parse', 'HEAD')
    dirty = git('status', '--porcelain', '--untracked-files=no')
    if dirty and not allow_dirty:
        die('the work tree has uncommitted changes (commit them, or --allow-dirty)')
    pl = plan(c)
    allow, imports = pl['allow'], pl['imports']
    os.makedirs(dest, exist_ok=True)
    lab = dest.rstrip('/') + '.lab'
    os.makedirs(lab, exist_ok=True)
    open(os.path.join(lab, 'prompt.txt'), 'w').write(prompt(c))
    files = kg.tracked()
    left = {f: why for f in files if (why := excluded(f, c, pl))}
    # keep the Lean trees closed under imports: a module importing a left-out one is left out too
    kept = {path_mod(f) for f in files if f.endswith('.lean') and f not in left}
    changed = True
    while changed:
        changed = False
        for m in sorted(kept):
            miss = [i for i in imports.get(m, []) if i not in kept]
            if miss:
                if m in allow:
                    die(f'the given {m} imports the left-out {miss[0]}')
                kept.discard(m)
                left[mod_path(m)] = f'imports the left-out {miss[0]}'
                changed = True
    # the other examples' translations no shipped module imports
    for m in kg.prune_translations(kept, imports, pl['exs']):
        kept.discard(m)
        left[mod_path(m)] = f"another example's translation ({kg.example_of(m, pl['exs'])['name']}), imported by nothing shipped"
    lost = sorted(f'{a} ({m})' for a, m in axiom_modules(c, imports).items() if mod_path(m) in left)
    if lost:
        die('the export would leave out allowlisted axioms\' modules:\n  ' + '\n  '.join(lost))
    for f in files:
        if f in left or (f.startswith(kg.SKILL + '/') and (not skill or skill_from)):
            continue
        s, d = os.path.join(ROOT, f), os.path.join(dest, f)
        if os.path.islink(s) or not os.path.isfile(s):
            continue
        os.makedirs(os.path.dirname(d), exist_ok=True)
        shutil.copy2(s, d)
        if f == 'etc/dsv/README.md':
            open(d, 'w').write(kg.strip_experiment_section(open(s).read()))
    exported = {path_mod(f) for f in files if f.endswith('.lean') and f not in left} | {c['proof']}
    tier_left = kg.filter_tier_lists(dest, exported)
    # (the left-out examples' are skipped whole, `left-kit:`/`left-part:`)
    gen_left = sorted(p for p in pl['gen_paths'] if p in left and not
                      (p.endswith('.lean') and kg.example_of(path_mod(p), pl['exs'])))
    skill_tree = 'none'
    if skill:
        rev = skill_from or 'HEAD'
        skill_tree = git('rev-parse', f'{rev}:{kg.SKILL}')
        if skill_from:
            arc = subprocess.run(['git', 'archive', '--format=tar', rev, kg.SKILL], cwd=ROOT, capture_output=True)
            subprocess.run(['tar', '-x', '-C', dest], input=arc.stdout, check=True)
    # the goal's file: a `sorry`
    pf = os.path.join(dest, mod_path(c['proof']))
    os.makedirs(os.path.dirname(pf), exist_ok=True)
    open(pf, 'w').write(stub(c, pl))
    # fixed: the statement's closure, and the allowlisted axioms' modules with their vocabulary (the
    # agent's trees hold them: owned_trees)
    fixed = [mod_path(c['statement'])] + sorted(mod_path(m) for m, why in allow.items()
                                                 if why in ('statement', 'axiom', 'axiom vocabulary')
                                                 and m != c['statement'])
    given = sorted(mod_path(m) for m, why in allow.items()
                   if why not in ('statement', 'axiom', 'axiom vocabulary'))
    cm = fill(TEMPLATE, {
        'TITLE': c['title'], 'EXAMPLE': c['name'], 'GO_DIR': c['go_dir'], 'ROOT': c['root'],
        'LEAN_ROOT': lean_root(c), 'PROJECT': c['project'], 'THEOREM': c['theorem'],
        'SPEC_FILE': mod_path(c['statement']), 'PROOF_FILE': mod_path(c['proof']), 'PROOF_MODULE': c['proof'],
        'FIXED_FILES': '\n'.join(f'- `{f}`' for f in fixed),
        'GIVEN': '\n'.join(f'- `{f}`' for f in given) or '- none',
        'CHECKS': '\n'.join(f'  - `{x}`' for x in checks(c)),
        'CODE_CHANGES': code_changes, 'AXIOMS_DONE': axioms_done(c), 'SOURCE': head,
        'PREMISES': c['premises'],
        'PART_ENV': ''.join(f'- anything under `{t}/` but `{t}/{lean_root(c)}/` (the part\'s libraries\' '
                            f'proofs, trust-boundary axioms and registrations: the environment);\n'
                            for t in part_env(c)),
        'OWNED': ', '.join(f'`{t}/`' for t in owned_trees(c))})
    open(os.path.join(dest, 'CLAUDE.md'), 'w').write(cm)
    # provenance (the lab's scripts name a run by its `example:`, a kit's by its `kit:`; `project:` is
    # where its prophecy patches go, etc/proph-patches/<project>/)
    with open(os.path.join(dest, 'CHALLENGE.txt'), 'w') as fh:
        fh.write(f'source: {head}{" (dirty)" if dirty else ""}\nexample: {c["name"]}\n'
                 f'project: {c["project"]}\n'
                 f'skill: {skill_tree}{" from " + skill_from if skill_from and skill else ""}\n'
                 f'claude-md: sha256 {hashlib.sha256(cm.encode()).hexdigest()}\n'
                 f'statement: plain\n')
        for f in gen_left:
            fh.write(f'left-gen-init: {f}\n')
        fh.write(kg.left_example_lines(pl['exs']))
    # the lab's files: the comparator's, OFFLINE.txt, the manifest
    cd = os.path.join(lab, 'comparator')
    os.makedirs(cd, exist_ok=True)
    pin = kg.perennial_pin()
    open(os.path.join(cd, 'challenge.conf'), 'w').write(
        f'# the comparator\'s check of the goal (etc/dsv/statement/comparator-check.sh\'s conventions),\n'
        f'# written by {ME} {c["name"]} from etcd-grove {head}\n'
        f'theorem=Perennial.{c["namespace"]}.{c["theorem"]}\nsolution={c["proof"]}\nlayout={c["root"]}\n'
        f'gomodule={gomodule(c)}\ntest=./{c["go_pkg_dir"]}\nperennial={pin}\n'
        f'# the agent\'s Lean: the solution\'s .lean files under these trees (else {c["root"]}/*/<gomodule>)\n'
        + ''.join(f'owned_tree={t}\n' for t in owned_trees(c)) +
        f'# the challenge is the exported tree (etcd-grove\'s translations and infrastructure), not Goose\'s\n'
        f'# output regenerated by the lab: the statement\'s module over it\n'
        f'tree=etcd-grove {head}\nstatement={c["statement"]}\n'
        + ''.join(f'allowed_axioms={a["name"]}\n' for a in c['allowed_axioms']))
    open(os.path.join(cd, 'Challenge.lean'), 'w').write(
        f'/-\nThe comparator\'s challenge: `{c["theorem"]}.spec`, its proof a `sorry` (the exported tree\'s\n'
        f'`{mod_path(c["proof"])}`). Written by {ME} {c["name"]}.\n-/\n' + stub(c, pl))
    kg.write_offline(lab, dest, head, pin)
    with open(os.path.join(lab, 'MANIFEST.txt'), 'w') as fh:
        fh.write(f'# {ME} {c["name"]} {dest}: etcd-grove {head}, Perennial {pin}\n')
        for a in c['allowed_axioms']:
            fh.write(f'axiom {a["name"]} ({a["why"]})\n')
        for m, why in sorted(allow.items()):
            fh.write(f'allow {m} {why} {pl["tiers"][m]}\n')
        for m, why in sorted(pl['others'].items()):
            fh.write(f'other {m} {why} {pl["tiers"][m]}\n')
        for f, why in sorted(left.items()):
            fh.write(f'left {f} ({why})\n')
        for x in tier_left:
            fh.write(f'left {x} (names a left-out module)\n')
        fh.write(f'left etc/dsv/README.md#{kg.EXPERIMENT_SECTION[3:]} (the section on the experiment scripts: '
                 f'stripped from the exported README)\n')
    return pl, left, gen_left


def leak_check(c, dest):
    """On the tree as written: (1) of the example's trees only the statement's closure, `give` and the
    goal's stub, and nowhere (outside the translations) a module of its package path but those; (2) no
    other example's Lean; (3) no notes, `old/dsverify`, `.claude` but the skill, the experiment scripts,
    the export's own files, a kit's or another example's baseline; (4) the statement and the goal's stub
    are the export's, and gen-init's left-out files absent; (5) every import of a module of this
    repository present; (6) no `sorry` in the statement's closure but Goose's instances of axiomatized
    types; (7) the people's names (kitgen's `name_check`). Returns (failures, warnings, counts)."""
    pl = plan(c)
    allow, roots = pl['allow'], c['proof_roots']
    present = kg.lean_modules(dest)
    owned = c['owned']
    bad, warn = [], []
    for m in sorted(present):
        if m == c['proof']:
            continue
        if under(m, roots) and m not in allow:
            bad.append(f'leak: {m} (the example\'s, neither the statement\'s closure nor given)')
        elif allow.get(m, '').startswith('axiom') and (t := wp_theorems(m)):
            bad.append(f'leak: {m} (given for an allowlisted axiom, but proves {", ".join(t)})')
        elif f'.{owned}.' in f'.{m}.' and not translation(m) and m not in allow:
            bad.append(f'leak: {m} (a module of the example\'s package path {owned}, not given)')
        elif (e := kg.example_of(m, pl['exs'])) and not translation(m) and m not in pl['others']:
            bad.append(f"leak: {m} (another example's, {e['name']})")
    # the export test: no other example's Spec/Proof module with a theorem or lemma
    leaks, _, _ = kg.other_example_leaks(dest, pl['exs'])
    bad += [f"leak: {m} (another example's ({e}), with theorems)" for m, e in leaks]
    for n, p in pl['parts'].items():
        if os.path.exists(os.path.join(dest, p['tcb'])):
            bad.append(f'leak: {p["tcb"]} (another example\'s baseline, {n})')
    for p in ('notes', 'old/dsverify', 'etc/kitlibs-check-test', CONF_DIR, ME):
        if os.path.exists(os.path.join(dest, p)):
            bad.append(f'leak: {p}')
    for f in kg.EXPERIMENT + (kg.PROMPT_TEMPLATE, 'etc/dsv/statement'):
        if os.path.exists(os.path.join(dest, f)):
            bad.append(f'leak: {f} (the experiment scripts)')
    rd = os.path.join(dest, 'etc', 'dsv', 'README.md')
    if os.path.exists(rd) and re.search(r'(?m)^' + re.escape(kg.EXPERIMENT_SECTION) + r'$', open(rd).read()):
        bad.append('leak: etc/dsv/README.md has the section on the experiment scripts')
    cl = os.path.join(dest, '.claude')
    if os.path.isdir(cl):
        for dp, _, fs in os.walk(cl):
            for f in fs:
                rel = os.path.relpath(os.path.join(dp, f), dest)
                if not rel.startswith(kg.SKILL + '/'):
                    bad.append(f'leak: {rel}')
    tc = os.path.join(dest, 'etc', 'tcb-collections')
    if os.path.isdir(tc):
        bad += [f'leak: etc/tcb-collections/{f} (a kit\'s baseline)' for f in os.listdir(tc) if f.startswith('dsv-')]
    for a, m in sorted(axiom_modules(c, pl['imports']).items()):
        if m not in present:
            bad.append(f'missing: {mod_path(m)} (declares the allowlisted {a})')
    sp = mod_path(c['statement'])
    if not os.path.exists(os.path.join(dest, sp)) or \
            open(os.path.join(dest, sp), 'rb').read() != open(os.path.join(ROOT, sp), 'rb').read():
        bad.append(f'statement: {sp} is not the source\'s, byte for byte')
    gp = os.path.join(dest, mod_path(c['proof']))
    if not os.path.exists(gp) or open(gp).read() != stub(c, pl):
        bad.append(f'goal: {mod_path(c["proof"])} is not the stub')
    ch = os.path.join(dest, 'CHALLENGE.txt')
    if not os.path.exists(ch):
        bad.append('missing: CHALLENGE.txt')
    else:
        for f in re.findall(r'(?m)^left-gen-init: (\S+)$', open(ch).read()):
            if os.path.exists(os.path.join(dest, f)):
                bad.append(f'leak: {f} (a left-gen-init file, present)')
    texts = {m: open(os.path.join(dest, mod_path(m)), errors='replace').read() for m in present}
    for m, t in sorted(texts.items()):
        for i in kg.IMP.findall(t):
            if i not in present and os.path.exists(os.path.join(ROOT, mod_path(i))):
                (bad if under(m, roots) or m in allow else warn).append(f'open import: {m} imports {i}, not exported')
    cs = kg.closure([c['statement']], {m: [i for i in kg.IMP.findall(texts[m]) if i in present] for m in present})
    goose_sorry = 0
    for m in sorted(cs):
        t = texts[m]
        if '.GeneratedProof.' in f'.{m}.':
            goose_sorry += len(kg.GOOSE_SORRY.findall(t))
            t = kg.GOOSE_SORRY.sub('', t)
        if kg.SORRY.search(kg.COMMENT.sub('', t)):
            bad.append(f'sorry: {m} (in the statement\'s closure)')
    nb, nw = kg.name_check(dest)
    return bad + nb, warn + nw, (len(present), len(cs), goose_sorry)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('args', nargs='*', metavar='EXAMPLE [DIR]')
    ap.add_argument('--leak-check', action='store_true')
    ap.add_argument('--plan', action='store_true')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--no-skill', action='store_true')
    ap.add_argument('--skill-from', metavar='REV')
    ap.add_argument('--code-changes', default='allowed', choices=['allowed', 'not allowed'])
    ap.add_argument('--allow-dirty', action='store_true')
    a = ap.parse_args()
    if a.check:
        gp = kg.gen_init_list()
        for ex in examples():
            c = load(ex)
            if not os.path.exists(os.path.join(ROOT, mod_path(c['statement']))):
                # (a configuration written ahead of its example's conversion)
                print(f'challenge-export: {ex}: pending (no {mod_path(c["statement"])} yet)')
                continue
            pl = plan(c, gp)
            for k in ('statement', 'proof'):
                if k == 'statement' and not os.path.exists(os.path.join(ROOT, mod_path(c[k]))):
                    die(f'{ex}: no {mod_path(c[k])}')
            st = open(os.path.join(ROOT, mod_path(c['statement']))).read()
            if not re.search(rf'(?m)^namespace {re.escape(c["namespace"])}$', st) or \
                    not re.search(rf'(?m)^def {re.escape(c["theorem"])}\.spec\b', st):
                die(f'{ex}: {mod_path(c["statement"])} has no `def {c["theorem"]}.spec` in namespace {c["namespace"]}')
            prompt(c)
            print(f'challenge-export: {ex}: ok ({len(pl["allow"])} modules given, the statement\'s closure '
                  f'{len(pl["cs"])}, {len(pl["gen_left"])} of its gen-init outputs left out, {len(pl["others"])} '
                  f'Spec/Proof modules of other examples in the statement\'s closure, {len(pl["exs"])} other '
                  f'examples left out)')
        return
    if not a.args:
        ap.error('EXAMPLE required')
    c = load(a.args[0])
    if a.plan:
        pl = plan(c)
        for m, why in sorted(pl['allow'].items()):
            print(f'allow {m} {why} {pl["tiers"][m]}')
        for f in pl['gen_left']:
            print(f'left-gen-init {f}')
        for m, why in sorted(pl['others'].items()):
            print(f'other {m} {why}')
        return
    if len(a.args) != 2:
        ap.error('EXAMPLE DIR required')
    d = os.path.abspath(a.args[1])
    if not a.leak_check:
        pl, left, gl = export(c, d, skill=not a.no_skill, skill_from=a.skill_from,
                              code_changes=a.code_changes, allow_dirty=a.allow_dirty)
        print(f'challenge-export: exported {c["name"]} to {d} ({"no skill" if a.no_skill else "with the skill"}): '
              f'{len(pl["allow"])} of the example\'s modules (the statement\'s closure and given), {len(left)} tracked '
              f'files left out, {len(gl)} gen-init outputs left out; the lab\'s files in {d}.lab')
    bad, warn, (n, ns, gs) = leak_check(c, d)
    for b in bad:
        print(f'challenge-export: {b}')
    for w in warn:
        print(f'challenge-export: warning: {w}')
    print(f'challenge-export: leak check {"FAILED" if bad else "ok"} ({n} Lean modules; the statement\'s closure '
          f'{ns} modules, {"not " if any(b.startswith("sorry") for b in bad) else ""}sorry-free but Goose\'s '
          f'{gs} instances of axiomatized types; {len(warn)} warnings)')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

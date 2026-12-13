#!/usr/bin/env python3
"""gen-driver-boottable: a driver's BootTable.lean, from its program's PkgTable.lean.

  etc/gen-driver-boottable.py               write every driver's BootTable.lean
  etc/gen-driver-boottable.py --check       write nothing; exit 1 if a committed file differs
  etc/gen-driver-boottable.py DRIVER...     only these drivers (keys of `DRIVERS`)

A driver is the program every machine of an example runs (its initialization, then its entry point),
with its owned packages: its own package and the libraries whose first initializations the boot
proves or returns as the machine's owned resources. Its boot table follows the package graph of the
PkgTable that etc/gen-init.py generates, which changes with Perennial's pin (its standard-library
packages' imports); rerun this after gen-init. `--check` runs in etc/gates.sh after gen-init's.

Each driver is one entry of `DRIVERS` (`Driver`): the part `Net/`'s library drivers
`examples/net/<driver>` (notes/library-drivers.md), from their server command's table, and vr's
`vsrnet` (the part `Vr/`, notes/vr-plain-plan.md), paxos's `paxosnet` (the part `Paxos/`,
notes/paxos-plain-plan.md), swiftpaxos's `swiftnet` (the part `SwiftPaxos/`,
notes/swiftpaxos-plain-plan.md), craq's `craqnet` (the part `Craq/`, notes/craq-plain-plan.md), chord's `chordnet` (the part `Chord/`,
notes/chord-plain-plan.md), epaxos's `epaxosnet` (the part
`Epaxos/`, notes/epaxos-plain-plan.md), rabia's `rabianet` (the part `Rabia/`, notes/rabia-plain-plan.md), hraft's `hraftnet` and
`rserver` (the part `Hraft/`, notes/hraft-plain-plan.md) and quepaxa's `quepaxanet` (the part `QuePaxa/`,
notes/quepaxa-plain-plan.md). A new example adds an entry.
"""
import dataclasses, os, re, sys, textwrap
W=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECK='--check' in sys.argv[1:]
ARGS=[a for a in sys.argv[1:] if not a.startswith('-')]


@dataclasses.dataclass
class Driver:
  """One driver's boot table.

  - `root`: its part's module root (`Net`, `Vr`, `Paxos`, `SwiftPaxos`, `Craq`, `Epaxos`, `Rabia`);
  - `pkg`: its program's package (the namespace of the table);
  - `dir`: its package's directory under `<root>/Proof/` (`BootTable.lean` is written there);
  - `table`: its `PkgTable.lean`, relative to `dir`;
  - `owned`: the owned packages besides `pkg`;
  - `name`: the name the docs give its program (`<name>`'s import closure);
  - `title`, `source`, `owned_doc`: the header's title, what the table is written from, and what the
    owned packages are;
  - `g_off_le`: also emit `gOff_le` (`gOff S G p ⊢ G p`);
  - `wfx`: owned libraries (with their names in the docs) whose facts are also emitted at a table in
    which they are initialized (`wfX_*`), when their imports avoid the owned packages;
  - `wfx_chain`: also when their imports are owned libraries of `wfx` (net/rpc's net/http), each of
    which then takes its own `pkg_id.r ∉ S` (`hn_r`): swiftpaxos's boot, where `client`'s first run
    (with net/rpc's and net/http's) comes before `swift`'s, and net/rpc's facts are needed at the
    table in which `swift` and concurrent-map are not initialized yet."""
  root: str
  pkg: str
  dir: str
  table: str
  owned: list
  name: str
  title: str
  source: str
  owned_doc: str
  g_off_le: bool = False
  wfx: dict = dataclasses.field(default_factory=dict)
  wfx_chain: bool = False


EX='github_com.mit_pdos.etcd_grove.examples.net'
LIBNAME={'net.rpc': 'net/rpc', 'net.http': 'net/http'}


def net_driver(d, libs):
  """`Net/`'s library driver `examples/net/<d>`, owning the libraries `libs`."""
  return Driver(root='Net', pkg=f'{EX}.{d}', dir=f'{EX.replace(".", "/")}/{d}',
                table='cmd/server/PkgTable.lean', owned=libs, name=d, title=f'`net/{d}`',
                source="the server command's `PkgTable.lean`, both commands having the same closure",
                owned_doc=', '.join([f'`{d}`'] + [LIBNAME[l] for l in libs]) +
                ", whose first initializations return the machine's owned resources",
                wfx={l: LIBNAME[l] for l in libs})


VR='github_com.tangledbytes.go_vsr'
SW='github_com.imdea_software.swiftpaxos'
CRAQ='github_com.despreston.go_craq'
EP='github_com.imdea_software.swiftpaxos_epaxos'
HRAFT='github_com.hashicorp.raft'
DRIVERS={
  'rpcdriver': net_driver('rpcdriver', ['net.rpc', 'net.http']),
  'httpdriver': net_driver('httpdriver', ['net.http']),
  'vr': Driver(root='Vr', pkg=f'{VR}.examples.vsrnet', dir=f'{VR.replace(".", "/")}/examples/vsrnet',
               table='PkgTable.lean', owned=[f'{VR}.pkg.replica', f'{VR}.pkg.network', 'encoding.json'],
               name='vsrnet', title='vr',
               source="`vsrnet`'s `PkgTable.lean`: every machine runs `vsrnet`'s initialization, then"
               " its entry point",
               owned_doc="the path of encoding/json's first run, `vsrnet`, go-vsr's `replica` and"
               " `network`, encoding/json, whose first initializations the boot proves: `BootLinked.lean`",
               g_off_le=True),
  'rabia': Driver(root='Rabia', pkg='rabia.examples.rabianet', dir='rabia/examples/rabianet',
                  table='PkgTable.lean', owned=[], name='rabianet', title='rabia',
                  source="`rabianet`'s `PkgTable.lean`: every machine runs `rabianet`'s initialization,"
                  " then its entry point",
                  owned_doc="`rabianet` alone: every other package's first initialization is its"
                  " `wp_initialize'` (the machine's package state, `ownGoState`, handed to the entry"
                  " point after it)",
                  g_off_le=True),
  'quepaxa': Driver(root='QuePaxa', pkg='raxos.examples.quepaxanet', dir='raxos/examples/quepaxanet',
                    table='PkgTable.lean', owned=[], name='quepaxanet', title='quepaxa',
                    source="`quepaxanet`'s `PkgTable.lean`: every machine runs `quepaxanet`'s"
                    " initialization, then its entry point",
                    owned_doc="`quepaxanet` alone: every other package's first initialization is its"
                    " `wp_initialize'` (the machine's package state, `ownGoState`, handed to the entry"
                    " point after it)",
                    g_off_le=True),
  'paxos': Driver(root='Paxos', pkg='github_com.xiang90.paxos.examples.paxosnet',
                  dir='github_com/xiang90/paxos/examples/paxosnet', table='PkgTable.lean', owned=[],
                  name='paxosnet', title='paxos',
                  source="`paxosnet`'s `PkgTable.lean`: every machine runs `paxosnet`'s initialization,"
                  " then its entry point",
                  owned_doc="`paxosnet` alone: every other package's first initialization is its"
                  " `wp_initialize'` (the machine's package state, `ownGoState`, handed to the entry"
                  " point after it)",
                  g_off_le=True),
  'chord': Driver(root='Chord', pkg='github_com.armon.go_chord.examples.chordnet',
                  dir='github_com/armon/go_chord/examples/chordnet', table='PkgTable.lean', owned=[],
                  name='chordnet', title='chord',
                  source="`chordnet`'s `PkgTable.lean`: every machine runs `chordnet`'s initialization,"
                  " then its entry point",
                  owned_doc="`chordnet` alone: every other package's first initialization is its"
                  " `wp_initialize'` (the machine's package state, `ownGoState`, handed to the entry"
                  " point after it)",
                  g_off_le=True),
  'swiftpaxos': Driver(root='SwiftPaxos', pkg=f'{SW}.examples.swiftnet',
                       dir=f'{SW.replace(".", "/")}/examples/swiftnet', table='PkgTable.lean',
                       owned=[f'{SW}.swift', 'github_com.orcaman.concurrent_map', f'{SW}.client',
                              'net.rpc', 'net.http'],
                       name='swiftnet', title='swiftpaxos',
                       source="`swiftnet`'s `PkgTable.lean`: every machine runs `swiftnet`'s initialization,"
                       " then its entry point",
                       owned_doc="those whose first initialization the boot proves, `swiftnet`, `swift`,"
                       " concurrent-map, `client`: `BootLinked.lean`; and net/rpc's and net/http's,"
                       " `RpcFirstInit`",
                       g_off_le=True, wfx={'net.rpc': 'net/rpc', 'net.http': 'net/http'},
                       wfx_chain=True),
  'craq': Driver(root='Craq', pkg=f'{CRAQ}.examples.craqnet', dir=f'{CRAQ.replace(".", "/")}/examples/craqnet',
                 table='PkgTable.lean', owned=[f'{CRAQ}.transport.netrpc', 'net.rpc', 'net.http'],
                 name='craqnet', title='craq',
                 source="`craqnet`'s `PkgTable.lean`: every machine runs `craqnet`'s initialization, then"
                 " its entry point",
                 owned_doc="`craqnet` and `transport/netrpc`, whose first initializations the boot proves"
                 " (`BootLinked.lean`), and net/rpc's and net/http's, Net's first runs",
                 g_off_le=True),
  'epaxos': Driver(root='Epaxos', pkg=f'{EP}.examples.epaxosnet',
                   dir=f'{EP.replace(".", "/")}/examples/epaxosnet', table='PkgTable.lean',
                   owned=[f'{EP}.examples.epaxosnet', f'{EP}.master', 'net.rpc', 'net.http'],
                   name='epaxosnet', title='epaxos',
                   source="`epaxosnet`'s `PkgTable.lean`: every machine runs `epaxosnet`'s initialization,"
                   " then its entry point",
                   owned_doc="those whose first initialization the boot proves, `epaxosnet`, `master`:"
                   " `BootLinked.lean`; and net/rpc's and net/http's, `RpcFirstInit`",
                   g_off_le=True, wfx={'net.rpc': 'net/rpc', 'net.http': 'net/http'}),
  # hashicorp raft (the part `Hraft/`, notes/hraft-plain-plan.md; until 2026-12-01 kitgen's `boot`/`boots` of
  # the kit hraft): the no-crash machines' `hraftnet` and the restartable servers' `rserver`
  'hraft': Driver(root='Hraft', pkg=f'{HRAFT}.examples.hraftnet',
                  dir=f'{HRAFT.replace(".", "/")}/examples/hraftnet', table='PkgTable.lean',
                  owned=['net.rpc'], name='hraftnet', title='hraft',
                  source="`hraftnet`'s `PkgTable.lean`: every machine of the no-crash deployment runs"
                  " `hraftnet`'s initialization, then its entry point",
                  owned_doc="`hraftnet`, whose first initialization the boot proves, and net/rpc's,"
                  " Net's first run",
                  g_off_le=True),
  'hraft-rserver': Driver(root='Hraft', pkg=f'{HRAFT}.examples.hraftnet.rserver',
                          dir=f'{HRAFT.replace(".", "/")}/examples/hraftnet/rserver', table='PkgTable.lean',
                          owned=[f'{HRAFT}.examples.hraftnet.rpctransport', 'net.rpc'], name='rserver',
                          title='hraft (the restartable servers)',
                          source="`rserver`'s `PkgTable.lean`: every server machine of `hraft_robust`"
                          " runs `rserver`'s initialization, then its entry point",
                          owned_doc="`rserver` and `rpctransport`, whose first initializations the boot"
                          " proves, and net/rpc's, Net's first run",
                          g_off_le=True),
}


def header(e):
  body = (f"The tables of a machine's boot (written by `etc/gen-driver-boottable.py` from {e.source}):"
          f" generic in a program's table `G` that gives every package of `{e.name}`'s import closure"
          f" its `isPkgInit` (`BootG G`), the facts at `G` (`wf_*`) and, for the packages whose closure"
          f" avoids the owned packages (`ownedPkgs`: {e.owned_doc}), at `gOff S G` for `S` a sub-list of"
          f" `ownedPkgs` (`wfO_*`): the table in which the packages of `S` are not initialized yet.")
  # (a code span is never broken across lines)
  body = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\x00'), body)
  body = textwrap.fill(body, width=100, break_long_words=False, break_on_hyphens=False)
  body = body.replace('\x00', ' ')
  mod = f'{e.root}.Proof.{e.dir.replace("/", ".")}.{e.table[:-len(".lean")].replace("/", ".")}'
  return f'''/- Lean-first (no Rocq counterpart).

# {e.title}: the package facts of its machines' first initialization

{body}
-/
module

public import {mod}

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace Perennial
'''


def wfname(q): return q.replace('«','').replace('»','').replace('.','_')
def tup(k): return f'⟨{k}True.intro⟩' if k else 'True.intro'


def generate(e):
  """The driver's `BootTable.lean` (its path, its text, the number of packages, of free ones)."""
  DIR=f'{W}/{e.root}/Proof/{e.dir}'
  PKG=e.pkg
  txt=open(f'{DIR}/{e.table}').read()
  blocks=re.findall(r'  have (h\d+) : GetIsPkgInitProp pkg_id\.(\S+) \(getIsPkgInit \(GF := GF\)\) := by\n    refine And\.intro \?_ \?_\n    · rfl\n    exact (.*)\n', txt)
  names={h:q for h,q,_ in blocks}
  chain=[]
  for h,q,ex in blocks:
      if q.startswith(f'{PKG}.cmd.'): continue
      chain.append((q,[names[c] for c in re.findall(r'\bh\d+\b', ex)]))
  closure={}
  for q,cs in chain:
      s={q}
      for c in cs: s|=closure[c]
      closure[q]=s
  owned=[PKG]+list(e.owned)
  free=[q for q,_ in chain if not (closure[q]&set(owned))]
  o=[header(e)]
  o.append(f'namespace {PKG}\n')
  o.append('open Iris Iris.BI Iris.ProgramLogic Iris.Std\n')
  o.append('section table\nvariable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]\nvariable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]\nvariable [package_sem : Assumptions]\n')
  o.append('''/-- The table `G` with the packages of `S` not initialized (their entry `False`). -/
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

theorem gOff_nil (G : GoString → IProp GF) : gOff [] G = G := by
  funext p; unfold gOff; simp
''')
  if e.g_off_le:
    o.append('''theorem gOff_le (S : List GoString) (G : GoString → IProp GF) (p : GoString) :
    gOff S G p ⊢ G p := by
  unfold gOff
  split
  · exact false_elim
  · exact .rfl
''')
  o.append("/-- The owned packages (the file header). -/\ndef ownedPkgs : List GoString :=\n  ["+', '.join(f'pkg_id.{q}' for q in owned)+"]\n")
  o.append("/-- A program's table gives every package of `"+e.name+"`'s import closure its fact. -/\nstructure BootG (G : GoString → IProp GF) : Prop where")
  for q,_ in chain: o.append(f'  e_{wfname(q)} : G pkg_id.{q} = isPkgInit (PROP := IProp GF) pkg_id.{q}')
  o.append('')
  for q,cs in chain:
      k=''.join(f'wf_{wfname(c)} h, ' for c in cs)
      o.append(f'theorem wf_{wfname(q)} {{G : GoString → IProp GF}} (h : BootG G) :\n    GetIsPkgInitProp pkg_id.{q} G :=\n  And.intro h.e_{wfname(q)} {tup(k)}\n')
  for q,cs in chain:
      if q not in free: continue
      k=''.join(f'wfO_{wfname(c)} h S hS, ' for c in cs)
      o.append(f'theorem wfO_{wfname(q)} {{G : GoString → IProp GF}} (h : BootG G) (S : List GoString)\n    (hS : ∀ q ∈ S, q ∈ ownedPkgs) : GetIsPkgInitProp pkg_id.{q} (gOff S G) :=\n  And.intro ((gOff_ne S G _ (fun hm => (by decide : pkg_id.{q} ∉ ownedPkgs) (hS _ hm))).trans\n    h.e_{wfname(q)}) {tup(k)}\n')
  wfxd=[]
  for q,cs in chain:
      if q not in e.wfx: continue
      if all(c in free for c in cs):
          k=''.join(f'wfO_{wfname(c)} h S hS, ' for c in cs)
          o.append(f'/-- {e.wfx[q]}\'s facts at a table in which it is initialized (its imports avoid the owned packages). -/\ntheorem wfX_{wfname(q)} {{G : GoString → IProp GF}} (h : BootG G) (S : List GoString)\n    (hS : ∀ q ∈ S, q ∈ ownedPkgs) (hn : pkg_id.{q} ∉ S) : GetIsPkgInitProp pkg_id.{q} (gOff S G) :=\n  And.intro ((gOff_ne S G _ hn).trans h.e_{wfname(q)}) {tup(k)}\n')
          wfxd.append(q)
      elif e.wfx_chain and all(c in free or c in wfxd for c in cs):
          rs=[r for r,_ in chain if r in wfxd and r in closure[q]]
          def hns(x): return ''.join(f' hn_{wfname(r)}' for r,_ in chain if r in wfxd and r in closure[x] and r != x)
          k=''.join((f'wfO_{wfname(c)} h S hS, ' if c in free else f'wfX_{wfname(c)} h S hS hn_{wfname(c)}{hns(c)}, ') for c in cs)
          hyps=''.join(f' (hn_{wfname(r)} : pkg_id.{r} ∉ S)' for r in rs)
          o.append(f'/-- {e.wfx[q]}\'s facts at a table in which it and the owned libraries it imports are initialized (its other imports avoid the owned packages). -/\ntheorem wfX_{wfname(q)} {{G : GoString → IProp GF}} (h : BootG G) (S : List GoString)\n    (hS : ∀ q ∈ S, q ∈ ownedPkgs) (hn : pkg_id.{q} ∉ S){hyps} :\n    GetIsPkgInitProp pkg_id.{q} (gOff S G) :=\n  And.intro ((gOff_ne S G _ hn).trans h.e_{wfname(q)}) {tup(k)}\n')
          wfxd.append(q)
  o.append('end table\n')
  o.append(f'end {PKG}\nend Perennial\n')
  return f'{DIR}/BootTable.lean', '\n'.join(o), len(chain), len(free)


bad=False
for D in (ARGS or list(DRIVERS)):
  if D not in DRIVERS:
    sys.exit(f'gen-driver-boottable: unknown driver {D} (`DRIVERS`: {", ".join(DRIVERS)})')
  OUT, text, n, nfree = generate(DRIVERS[D])
  if CHECK:
      cur=open(OUT).read() if os.path.exists(OUT) else None
      if cur!=text:
          print(f'gen-driver-boottable: {D}/BootTable.lean differs (run etc/gen-driver-boottable.py)'); bad=True
      else:
          print(f'gen-driver-boottable: {D} ok')
  else:
      open(OUT,'w').write(text)
      print('gen-driver-boottable: wrote', os.path.relpath(OUT, W), f'({n} packages, {nfree} outside the owned closure)')

sys.exit(1 if bad else 0)

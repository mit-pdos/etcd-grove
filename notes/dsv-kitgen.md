# dsv-kitgen: generating a dsverify kit's plumbing (`etc/dsv/kitgen.py`)

Branch `dsv-kitgen` (off `lean`). The user moved kit generation from the dsverify-lab repository
into etcd-grove; the lab's `harness/kitgen/kitgen.py` (and its frozen copy under `old/dsverify/`)
targets the old harness (`driver.Run`, the rig) and is kept for history only. This generator
targets etcd-grove's kits on `examples/lib/remote` (paxos, rabia, epaxos, quepaxa, swiftpaxos).

## What a kit is made of, and what repeats

A landed kit has, per machine (the driver, which runs `remote.Check` against the driver's model; `nC` client machines, the servers):
- a Go command `examples/<kitpkg>/cmd/<n>/main.go` calling the kit package's `Orch()`,
  `Client(c)` or `Server(id)`;
- a Lean `wp_main` in `Mains.lean` (the command's `main` from the kit function's spec);
- a binder `[<n>_sem : cmd.<n>.Assumptions]` in the statement, an entry of `system`, an import
  of its `Base`, `PkgTable` and `Init`, a share in the top-level proof's `iexists`, a `match`
  case booting it (`wp_boot` + its `wp_main`), and a step of the final big-separating split.

The kit's own content is small by comparison: the addresses, the statement's premises, the
start (the ghost allocation, `mapCtx_alloc`'s budget, the address protocols), each role's share
and the arguments its `wp_main` gets. `kitgen.py` writes the repetition from that content.

## Inputs: the `KITGEN` section of `etc/dsv/<kit>.py`

The kit file (etc/dsv/README.md) gets one more optional name, `KITGEN` (a dict; the name `KIT` is
taken: `goose.dsv_kits()` sets `m.KIT` to the kit's name; and `goose.dsv_kits()` skips
`kitgen.py` itself, the one change to `etc/goose.py`). Every part is optional: a kit adopts
the generator file by file. The values are Python, so a template is a format string over a
machine's fields (`{n}` its command, `{id}` its Go id, `{i}` its index in `system`, `{k}` its
index in its role, `{pkg}` the kit's Lean package), or a function of the machine for what varies
by more than a substitution (paxos's servers 1..3 are acceptors, 4..5 learners).

| key | meaning |
|---|---|
| `name`, `title` | the kit's name and the name its prose uses (`paxos`, `EPaxos`) |
| `go_module_dir`, `go_pkg_dir`, `go_import`, `go_pkg` | the kit's Go module (`examples/dsverify/paxos`), its kit package directory in it, import path and package name |
| `lean_pkg` | the kit package's Lean namespace (`github_com.xiang90.paxos.examples.paxosnet`) |
| `roles` | the machines, in `system` order: per role its command name (`orch`, `client{id}`), ids, Go call (`Client({id})`), Go doc, and the Lean templates below |
| `go_consts` | optional `kit_gen.go`: constants (name, type, value, doc) and address functions (`ClientAddrs()`: a scheme host + base port + count, or a list). Not used by the landed kits (their addresses are in `kit.go`, translated; moving them would change the translation) |
| `codecs` | the codec generators to call: `('rpc'|'json'|'pb', toml, outdir, pkg, extra flags)`; `models/net/rpc/rpcgen.py`, `models/json/jsongen.py`, `models/protobuf/pbgen.py`, never re-implemented |
| `statement` | the top-level statement (`spec_file`; the keys below, "The statement's keys") |
| `defs` | `TopLevelDefs.lean`: doc, extra imports, `system`'s doc and layout, the addresses' definition |
| `proof` | `TopLevelRobustness.lean` (the proof): doc, imports, opens, the boot lemma's variant (`plain`: paxos's `wp_boot`; `gostate`: rabia's, handing `main` the package state), the theorem's head and tail, the bridge (`robust_of_distProtoRB` ...), the start (a call of a hand-written `kit_start` lemma, or, for the retrofits, the kit's lines verbatim), and per role: its share, intro pattern, `wp_main` term, framed hypotheses, the final split's hypotheses and extra steps |
| `mains` | `Mains.lean`: doc, imports, opens, the section's variables, per role its `wp_main` text |
| `boot` | the first-run boot tables (`BootTable.lean`, `BootCmdsLinked.lean`), generalizing `_swiftpaxos_boot.py` and dsv-vr's `_vr_boot.py`: the table's source command, the owned packages, the resource `Q` the boot returns, the variables, opens and docs |
| `proof_roots` | the kit's own Lean trees, `Dsverify/{Proof,Spec}/<root>/` (default: the kit package), which `--export-challenge` never exports but the statement's closure |
| `prompt` | the opening prompt's sentences about the system (`system`: a phrase; `check`: what its driver checks, a relative clause), filled into `etc/dsv/challenge-prompt.txt` by `--export-challenge` as `DIR.lab/prompt.txt` |
| (premise classes) | read from `statement.premises`: the scaffold's non-vacuity stubs and `--audit`'s list |

### The statement's keys

One key per thing (unified 2026-11-29, branch `dsv-export-all/2026-11-29`, from the six retrofit
branches' overlapping ones; every kit's statement text unchanged):

| key | meaning |
|---|---|
| `theorem`, `doc` | the theorem's name (`<theorem>.spec`) and the file's doc comment |
| `imports` | imports after the two defaults (`TopLevelDefs`, then `Bounds`) |
| `import_list` | instead: the whole import list, in its order (vr, gryff, craq, epaxos, swiftpaxos: `Bounds` first). Not with `imports` |
| `open` | the outer `open` line (default `open Iris Iris.BI Net`; swiftpaxos adds `Dsv`) |
| `opens` | the `open` lines inside the kit's namespace |
| `instances` | the `attribute [local instance]` block, as lines (default the `netExts` line; swiftpaxos's `netShaExts`; craq's adds a continuation line `  GooseGlobalGS.gooseInvGS`) |
| `heap_at` | where `heapAt` is: `'spec'` (declared in the statement, `heap_at_doc` its docstring: rabia, craq), `'defs'` (the statement's definitions declare it: vr's and epaxos's `TopLevelDefs`, swiftpaxos's; the KitLibs variant then declares none), absent (nowhere: paxos; the variant declares one) |
| `premises` | the heap premises (a class name gives `(∀ G L, letI := heapAt G L; <class> remoteGF) →`; `dict(raw=..., classes=[...])` is copied) |
| `binders` | the lines from `[go.BasicIntoValInj]` to the `σ` binders, as written, in place of the generated ones (vr: the `∀ (σ ...)` form with no premise; gryff: `[rpc_sem : net.rpc.Assumptions]` after `[go.BasicIntoValInj]`; epaxos, swiftpaxos: a five-space `[go.BasicIntoValInj],`). Its premises' text must be in it; it binds `(threads : Nat)` exactly when `threads` is unset (kitgen checks both) |
| `threads` | a term for `Robust`'s thread bound (`rpcThreadBound`: craq, epaxos, gryff, swiftpaxos), in place of the bound variable `threads`, whose binder the generated lines then omit |
| `addrs`, `steps` | `DistDeploy`'s address list and the step bound (`remoteStepBound`) |

Generated otherwise: `[go.BasicIntoValInj],`, the premises, `∀ (σ ...) (g ...) [(threads : Nat)],`
with premises; `[go.BasicIntoValInj]` and `(σ ...) (g ...) [(threads : Nat)],` without. The
challenge's variant and stub take `kitlibs_check.gf` (the machines' ghost state in `KitLibs gf`,
default `remoteGF`; swiftpaxos's `netDistGF`) and `kitlibs_check.stub_instances` (the stub's
extension list, qualified). Every generated Lean file carries the header line (gryff's too: the
`header=False` its branch had is gone; the four gryff files gained the line). Retired keys (the
retrofit branches'): `bounds_first`, `default_imports` (now `import_list`), `forall`, `forall_binders`
(now `binders`), `instances_more` (now `instances`), `kitlibs_check.heap_at` (now `heap_at='defs'`),
vr's detection of `heapAt` in `TopLevelDefs` (now `heap_at='defs'`), `header`.

The KitLibs variant (`etc/kitlibs-check.py`'s `variant_text`, one for every kit) keeps from the
statement as written: the imports of `KEEP_IMPORTS` (with `Dsverify.Proof.Bounds`) in its order, the
outer `open`, the inner opens (after remote's `remoteGF` one, which it always has), the
`attribute [local instance]` block with its continuation lines, the instance binders after
`[go.BasicIntoValInj]`, and the `σ` binders line (so `threads` is bound only when the statement binds
it); `gf` and `heap_at` as above. hraft's statement (a crashing deployment, `(d : hraft_dist.Deployment)`,
a multi-line `open`) is not of this shape, before or after; it has no KITGEN statement and no export.

K (the remote calls' budget units per client address, `mapCtx_alloc ... K`) and `readTries` are
the kit's numbers (`budget = dict(K=..., read_tries=...)`); a generated `kit_start` call passes
them, and the generated proof checks nothing about them (the kit lemma does).

## Outputs

Generated (header `-- Generated by etc/dsv/kitgen.py from etc/dsv/<kit>.py; do not edit.`, a Lean
file's first line; `// Code generated by etc/dsv/kitgen.py from etc/dsv/<kit>.py; DO NOT EDIT.`, a Go
file's LAST line: goose's translation records Go source positions (`/-- go: main.go:6:6 -/`), so a
first line changed the translation of every retrofitted command (found by `goose.py --check`);
committed, `--check`ed by the gates):
- Go: `cmd/<n>/main.go` for every machine; `kit_gen.go` (constants, addresses) if `go_consts`;
  the codecs, by calling their generators (`--check` passes `--check` through).
- Lean, under `Dsverify/{Spec,Proof}/<lean_pkg path>/`:
  - `Spec/.../TopLevelRobustness.lean`: the statement (`def <thm>.spec : Prop`);
  - `TopLevelDefs.lean`: `boot`, `system`, the addresses, `heapAt`;
  - `TopLevelRobustness.lean` (proof): imports, `wp_boot`, the theorem: intro, bridge, the
    start, the shares, one `match` case per machine, the final split, `#print axioms`;
  - `Mains.lean`: one `wp_main` per command;
  - `BootTable.lean`, `BootCmdsLinked.lean` (kits whose boot is a first run, `boot`).

Scaffolds (`--scaffold`: written once if absent, never overwritten or checked; they are the
hand-written files' starting points): `Start.lean` with a `kit_start` stub whose conclusion is the
shares the generated proof destructs, and `NonVacuityLinked.lean` with one `example`-style stub
per premise class (`theorem <class>_inst : <premise> := by sorry`), to be filled with instances
built from proved specs or the interim axioms (NON-VACUITY rule: a kit's statement is closed only
when each premise class has a built instance in this test-only module, which the gates build).

## What stays hand-written

The kit's Go (`kit.go`: the model, codec, `Orch`/`Client`/`Server`), its proofs (`Kit.lean`,
`KitProof.lean`, `Linked.lean`, the protocol's proofs, `kit_start`), the premise classes' content
(`Init.lean`'s `InitHyp`, the `Hyps` classes), and the non-vacuity instances' proofs.

## Trust

The generator is untrusted. What it writes is committed, and the reader audits the committed
files, not the generator: `Spec/.../TopLevelRobustness.lean` is a file read and reviewed like
any other (its header says it is generated, and from what). The generated proofs are checked by
Lean like any proof. `kitgen.py --check` (in `etc/gates.sh`, beside `gen-init --check`) keeps the
files equal to the generator's output, so the configuration stays the source.

`--audit [kit]` prints what a reader must check: the statement file, and each premise class it
names, with the file, the line and the class's line count, and the totals.

## Migration of the existing kits

Each landed kit adopts `KITGEN` part by part, with no statement text changed (rule: a retrofit
reports any difference instead of making it):
1. paxos (this branch): the cmd mains, the statement, `TopLevelDefs`, the proof, `Mains`.
2. swiftpaxos: its boot tables (`boot`), replacing `etc/dsv/_swiftpaxos_boot.py` (same output).
3. rabia, quepaxa, epaxos: the same parts as paxos; their premises as `statement.premises`.
4. dsv-vr (not landed): its `_vr_boot.py` becomes a `boot` section when it lands.
New kits start from `KITGEN` with a `kit_start` lemma and `kit_gen.go`.

## The challenge export (`--export-challenge DIR KIT`; user decisions, 2026-11-24)

For the dsverify-lab harness's automatic-proving runs, whose containers cannot see etcd-grove. First
version: an import-closure tree with a `Goal.lean` (commit 31c211dca1). Revised to the interface
notes/dsv-skill.md (branch dsv-skill 1437eb7705, merged here) defines, copied below: the agent runs
goose, gen-init, kitgen and tier-check in the challenge, so the challenge is the tracked tree with
exclusions, not a closure. etc/dsv/README.md, "Exporting a proving challenge", lists what it holds.

### The interface (notes/dsv-skill.md, "Interface with kitgen's export", copied)

1. **Skill**: `--export-challenge KIT DIR` copies `.claude/skills/dsverify/` whole to
   `DIR/.claude/skills/dsverify/`; `--no-skill` leaves it out (the control arm). Nothing else of
   `.claude/` is copied.
2. **CLAUDE.md**: the export fills `etc/dsv/challenge-CLAUDE.md`'s `{{...}}` fields and writes
   `DIR/CLAUDE.md`, with the header comment removed, identical with and without the skill. It does not
   copy etcd-grove's own `CLAUDE.md` or `notes/`.
3. **Provenance**: `DIR/CHALLENGE.txt` with `source: <etcd-grove commit>` (refusing a dirty tree or
   noting it), `kit: <kit>`, `skill: <tree hash of .claude/skills/dsverify at that commit, or none>`,
   `claude-md: <hash of the filled CLAUDE.md>`; hashes only. Optionally `--skill-from REV`.
4. **What not to export**: the kit's proofs, other kits' `Dsverify/` proofs and notes,
   `old/dsverify/`, `issues/` and `nonissues/` entries of dsverify kits, `notes/dsv-*.md`, and the
   `etc/tcb-collections/dsv-*.txt` baselines of other kits.
5. **Offline**: the Go toolchain `etc/goose.py` pins, the kit's Go module cache (`examples/dsverify/<kit>`
   and `models/`), the Lake packages built, and `prophcheck`'s module.
6. **Checks**: `{{CHECKS}}` defaults: goose `--check --project dsv-<kit>`, `proph_patch`, gen-init
   `--check`, kitgen `--check <kit>`, tier-check `--check`; the export keeps the ones its tree supports.
7. **Non-vacuity**: the challenge ships the kit's `NonVacuityLinked.lean` as a fixed file; the
   template names it.
8. Left to the coordinator: `{{CODE_CHANGES}}`, and whether the statement ships with the generated
   proof skeleton and `Start.lean` scaffold.

### How kitgen implements it

1. Done; `--skill-from REV` extracts `REV:.claude/skills/dsverify` (`git archive`), and CHALLENGE.txt
   names that tree.
2. Done. Fields: `TITLE` (KITGEN `title`, else the kit's name), `FIXED_FILES` = the statement,
   `TopLevelDefs.lean`, each premise class's file (`--audit`'s lookup) and the non-vacuity module;
   `CODE_CHANGES` from `--code-changes` (default `allowed`, the skill's default); `SOURCE` the commit.
3. Done: dirty refused unless `--allow-dirty` (then `source: <commit> (dirty)`); `claude-md: sha256 ...`;
   plus `omitted:` lines (kitgen's generated files the challenge leaves out; `kitgen --check` reads them)
   and `left-gen-init:` lines (gen-init's outputs the export leaves out, the other kits' `InitLinked`:
   their proofs; gen-init skips them while absent: 2026-11-29, `dsv-export-fixes`; dropping the other
   kits from gen-init's inputs instead would change `PkgInitDsv.lean` and the shared inits, which every
   kit's generation feeds).
4. Done, plus: other kits' Lean is kept only where this kit's landed proof uses it or gen-init's
   generated files import it (gen-init `--check` compares every kit's generated files); a module
   importing a left-out one is left out (iterated; for paxos 29 modules, swiftpaxos's gob and
   concurrent-map specs among them); `Dsverify/Scratch/`. "Other kits" are every kit file's
   `KITGEN.proof_roots`, else its goose project's first owned directory.
5. Written, not provided: `DIR.lab/OFFLINE.txt` lists the Lean toolchain, the Perennial pin (built),
   goose's Go toolchain (`GO_TOOLCHAIN`, go1.27.3) and the gates' (go1.27.1), and every Go module of the
   tree whose dependencies GOMODCACHE needs (prophcheck's among them). The lab's image provides them
   (copying gigabytes of toolchains and builds into each export would not serve a reused image).
6. Done: the checks are those five, `proph_patch` only when `etc/proph-patches/dsv-<kit>/` exists;
   kitgen's with `--no-codecs` (codec generation runs `go` against module caches). All pass in paxos's
   export (below).
7. Done when the module exists (`allow` reason `non-vacuity (fixed)`); paxos has none (no premises),
   so its CLAUDE.md says "none (the statement has no premises)".
8. The goal's file ships as a stub (`theorem <thm> : <thm>.spec := by sorry`); the generated proof
   skeleton and the `Start.lean` scaffold are not shipped (the skeleton imports the kit's `Linked`,
   so it cannot build without the kit's proofs).

The comparator's files and the manifests go to `DIR.lab/`, outside the agent's tree:
`comparator/challenge.conf` (`theorem=Perennial.<pkg>.<thm>`, `solution=` the proof module,
`layout=Dsverify`, `gomodule=`, `test=`, `perennial=`, and new `tree=etcd-grove <commit>`,
`statement=<module>`) and `Challenge.lean` (the stub's text). **Gap (lab side, not changed here):**
comparator-check.sh builds its challenge by regenerating Goose's output into `DsvLab` with a KitStd;
an etcd-grove statement depends on the exported tree (Net, the main tree, the translations), so the
lab needs a `tree=` mode in which the challenge workspace is a fresh copy of the exported tree.

### The challenge's split (user decision, 2026-11-24; as in the lab)

The challenge GIVES the driver and the theorem; the agent invents the logically atomic client spec
and proves it. So `--export-challenge` ships:
- the system's Go and the kit's Go glue (the commands' mains, the remote adapter);
- `examples/lib/remote` and porcupine WITH their proofs, Net, the models, Perennial (shared);
- the fixed `TopLevelRobustness` statement;
- the generated deployment plumbing that only says what runs where: the addresses, `system`, `boot`,
  the budgets and the `DistDeploy` wiring;
- the kit's library-premise classes, fixed as in the landed kit for now.

It STRIPS, as answers: the kit's client spec (the `svcOp`/`opMaybe` logatomic contract's
instantiation: `Kit.lean` and the like); all of the kit's protocol, server and client specs and
proofs; the start lemma's kit-specific ghost allocation; any kit-specific part of the top-level
proof beyond generated plumbing (no kit-specific proof skeleton ships: the goal's file is a stub).

How: each kit's KITGEN lists what a challenge gives of its Lean, `challenge_allow` (patterns; never
inferred); the export stops if the statement's closure needs a kit module off the list, if the list
names a proof module, or if gen-init's generated files of the kit are off it; the leak check refuses
every other module of the kit's trees. For paxos the landed statement's closure held the kit's specs
and the protocol's vocabulary (`Kit`, `Deploy`, `Inv`, `Agents`, `Net`, `Wire`) only because
`TopLevelDefs` took the two address lists from `Deploy.lean` (`addrs`) and `Kit.lean`
(`clientAddrs`); they moved, names, namespaces and bodies unchanged, into the generated
`examples/paxosnet/Addrs.lean` (KITGEN `addrs_module`), which `Deploy.lean` imports (and `Kit.lean`
through it), and `TopLevelDefs` imports only it. paxos's allow-list: the statement, `TopLevelDefs`,
`Addrs`, the package facts (`Base` of `paxos`, `paxosnet`, each command) and gen-init's `Init`/
`PkgTable`: 37 modules; the statement's closure is 101 modules (was 112). The challenge's fixed files
(CLAUDE.md's "Do not edit") are every kit module of the statement's closure.

Terminology (user): the machine running `remote.Check` is the DRIVER, its model the driver's model;
landed identifiers (`cmd/orch`, `Orch.spec`) stay.

### The leak check (`--leak-check DIR KIT`; run after every export)

On the tree as written: (1) of the kit's Lean only the allow-list and the goal's stub; (2) of other
kits' only the plan's; (3) no `notes/`, `old/dsverify/`, `.claude` but the skill, other kits'
baselines; (4) every import of a module of this repository present (a failure for the kit's and
other kits' modules, a warning elsewhere); (5) no `sorry` in the statement's closure but Goose's
`sorry -- axiomatized type` instances (in the landed trust base; counted). Negative tests (first
version, same checks): a planted `KitProof.lean` fails (1) and (4); a `sorry` added to
`Net/Statement/DistDeploy.lean` fails (5).

## Findings

- **paxos's statement closure carried the kit's proof design** (`Kit`, `Inv`, `Agents`, `Net`, `Wire`
  through `TopLevelDefs`'s imports of `Kit.lean` and `Deploy.lean`, for the two address lists).
  Resolved by the generated `Addrs.lean` ("The challenge's split"); no statement text changed.
  rabia, quepaxa, epaxos, swiftpaxos have no `challenge_allow` yet: exporting them stops with that
  message until each gets its list (and, likely, the same address move).
- **epaxos's codec cannot be regenerated as its module stands**: `rpcgen.py --check` on
  `examples/dsverify/epaxos/examples/epaxosnet/rpc.toml` fails (`module models.lab provides package
  models.lab/rpcdesc and is replaced but not required`): its `go.mod` lacks the `models.lab`
  requirement swiftpaxos's has. So epaxos's KITGEN cannot list its codec yet; the gates have never
  checked it (their codec loops list pbgen's and jsongen's inputs only).
- **The KitLibs variant dropped instance binders after `[go.BasicIntoValInj]` and always bound an
  unused `threads`** (`etc/kitlibs-check.py`'s `variant_text`; now "The statement's keys"): gryff's `[rpc_sem : net.rpc.Assumptions]`
  was lost from the challenge's statement, and a kit with a fixed bound (`rpcThreadBound`: craq,
  swiftpaxos, epaxos, gryff) got `(threads : Nat)` bound and unused. Fixed: the binders stay, `threads`
  is bound only when the conclusion names it (paxos's, rabia's, quepaxa's, vr's variants unchanged).
- The generic boot section reproduces dsv-vr's `_vr_boot.py` output byte for byte as well (tested in
  a scratch root against `origin/dsv-vr` 7d6581b114's `BootTable.lean` and `BootCmdsLinked.lean`,
  header aside); the VR section to adopt is in "Migration" below.

## Progress

- `etc/dsv/kitgen.py`: `--check`, `--audit`, `--scaffold`, `--list`, `--export-challenge`,
  `--leak-check`; wired into `etc/gates.sh` (section `sec_goose`, after gen-init: the boot tables
  read gen-init's PkgTables).
- paxos retrofit: KITGEN in `etc/dsv/paxos.py`; the 10 commands' mains, the statement,
  `TopLevelDefs`, the proof, `Mains` regenerated: **byte-identical but for the one header line each**
  (14 files; `paxos_remote_robust.spec`'s text unchanged).
- swiftpaxos: the boot tables from the generic `boot` section (same output as `_swiftpaxos_boot.py`
  but the header line, which moved from the doc comment to the first line; the script retired), and
  its net/rpc codec checked through `rpcgen.py --check`.
- rabia retrofit: KITGEN in `etc/dsv/rabia.py` (built from the landed files by a one-off extraction
  script, then checked by `kitgen --check`): the 12 commands' mains, the statement with its ten heap
  premises and `heapAt`, `TopLevelDefs`, the proof (`boot='gostate'`, `rabia_remote_robust_of` as
  `head`, the closing theorem as `tail`, the `haveI` lines derived from the premises), `Mains`:
  **byte-identical but the header line** (16 files; `rabia_remote_robust.spec`'s text unchanged).
  `--audit rabia`: 99 + 53 lines and the ten classes (234 lines in all).
- Export (the interface and the split): paxos exported with and without the skill from one commit:
  37 kit modules (the allow-list), 235 of other kits', 2543 tracked files left out (29 of them
  because they import a left-out module), 2 generated files omitted (`Mains`, the proof); 23,753 Lean
  modules; leak check ok (the statement's closure 101 modules, sorry-free but Goose's 174
  axiomatized-type instances); the arms differ only in `.claude/skills/dsverify/` and CHALLENGE.txt's
  `skill:` line, CLAUDE.md byte-identical; `--skill-from origin/dsv-skill` gives that revision's
  tree. Negative test: a planted `Kit.lean` fails the leak check. In the export: `kitgen --check
  --no-codecs paxos`, `tier-check --check` (227 known violations), `gen-init --check` (273 files) and
  `goose --check --project dsv-paxos` pass.

### Migration, next

- gryff (branch `dsv-kitgen-gryff/2026-11-29`): done for the statement, `TopLevelDefs`, `Addrs`, `Mains`,
  `challenge_allow`, `prompt` (KITGEN in `etc/dsv/gryff.py`; all four files byte-identical to the
  landed ones but kitgen's header line (since `dsv-export-all`; the branch had `header=False`) and the address move: `clientAddrs`, name, namespace and body
  unchanged, from `KitSpecs.lean` into the generated `Addrs.lean`, which `TopLevelDefs` imports
  instead of `KitSpecs`, as paxos's). Left hand-written: the Go mains (`go_mains=False`: the servers'
  doc, `(package gryffnet; 1: the master, else a replica)`, is not `GO_MAIN`'s, and the landed mains
  have no trailer line), the top-level proof (its owned server boots and `robust_of_distProtoLisRBTT`
  bridge are not the `plain`/`gostate` variants), the server boots (`_gryff_boot.py` kept: its
  `wp_gryff_own` allocations and three excluded-set chains are not the generic `boot` section's), and
  the net/rpc codec (not listed under `codecs`).
- swiftpaxos (2026-11-29, branch `dsv-kitgen-swiftpaxos/2026-11-29`): done. The statement from
  KITGEN `statement`, byte-identical but the header line (new generic keys: `import_list`, the whole
  import list in its order; `open`, the outer open line; `instances`, the extension list's attribute
  line, here `netShaExts`, whose SHA-256 extension excludes collisions; `binders`, the lines from
  `[go.BasicIntoValInj]` to the `σ` binders as written; `threads`, a term for `Robust`'s thread bound,
  here `rpcThreadBound`). No proph-patch (none exists for dsv-swiftpaxos). Its statement's closure held
  the kit's vocabulary and the whole swift model (452 modules) through `TopLevelDefs`'s import of
  `Start.lean`; now 349 and no kit spec: the addresses (`orchAddr` .. `plainAddrs` of the Spec's
  `swiftnet/Base.lean`, `swStartAddrs`/`swAddrs` of `Start.lean`) moved, names, namespace and bodies
  unchanged, into the generated `examples/swiftnet/Addrs.lean` (`addrs_module`), the extension list
  and `netDistGF` (the `Dsv` section of `Proof/.../swiftpaxos/Base.lean`) into `Exts.lean`, and
  `libsAt` (no statement names it) from `TopLevelDefs` to `Start.lean`. `challenge_allow`: the
  statement, `TopLevelDefs`, `Addrs`, `Exts`, the package facts (`Base`) and the `Init`s/`PkgTable`s:
  62 modules. kitgen's export now requires only the kit's own generated files on the list (gods' and
  uuid's `Init`, gen-init outputs of swiftpaxos's `PKGS` outside its tree, are the shared tree's).
  The KitLibs variant (etc/kitlibs-check.py) keeps the statement's outer open, its inner opens, its
  instances line and its `σ` binders instead of paxos's fixed ones (paxos's, rabia's, vr's and
  quepaxa's variants unchanged; craq's, gryff's, epaxos's, hraft's change: their thread-bound binder,
  extra opens/instances); KITGEN `kitlibs_check`'s `gf` (`netDistGF`), `heap_at=False` (TopLevelDefs's
  `heapAt`) and `stub_instances` (the non-vacuity stub's) shape it.
- craq (branch `dsv-kitgen-craq/2026-11-29`): `statement`, `challenge_allow`, `addrs_module`, `defs`,
  `go_module_dir`/`go_pkg_dir`, `prompt`, `proof_roots`. The statement and `TopLevelDefs` generated
  byte-identical but the header line (`craq_remote_robust.spec`'s text unchanged); its one premise
  (`RpcHttpServe` under `∀ π : NetProtoGS`) raw; new statement keys `default_imports` (craq's import
  order), `instances_more` (`GooseGlobalGS.gooseInvGS`), `threads='rpcThreadBound'` (no binder; the
  other kits' output unchanged). The roles gain `orch` (the statement's twelve machines); the boot keeps
  its eleven commands (`boot.cmds`, BootCmdsLinked unchanged). The address move, as paxos's: the
  three address lists from `Kit.lean` to a generated `Addrs.lean` (names, namespace, bodies
  unchanged), so `TopLevelDefs` imports no kit spec (it imported `Kit`, whose closure holds
  `Craq/Protocol`, `Wire`, `ModelSet`). `kitlibs-check.py`'s variant keeps `Dsverify.Proof.Bounds`
  (no variant imported it, and neither the template `KitLibs` nor `TopLevelDefs` reaches it; the same line as `dsv-export-fixes/2026-11-29`'s) and the statement's own
  conclusion binders (no unused `threads` for a constant bound). No proof or `Proof/` TopLevel file.

- rabia, quepaxa, epaxos: the paxos parts (statement premises as `statement.premises`: rabia's are all
  heap premises; quepaxa's include raw ones; epaxos's `heapAt` is in `TopLevelDefs`, `defs.heap_at`
  is not implemented yet), Mains and the proof's `have` lines (`proof.have`).
- vr (done 2026-11-29, branch `dsv-kitgen-vr/2026-11-29`): its boot was already the `boot` section;
  KITGEN now has `statement` (the landed text **byte for byte but kitgen's header line**: the landed
  layout through two new generic statement options, `bounds_first` (Bounds imported before
  TopLevelDefs) and `forall_binders` (the `[go.BasicIntoValInj],` then `∀ (σ ...)` form without
  premises), and `opens` for its `remoteGF` line), `challenge_allow`, `prompt` and the Go paths
  (`go_module_dir`, `go_pkg_dir`, ...). Not taken over: `TopLevelDefs` (its `heapAt` would need
  `defs.heap_at`), the proof, `Mains` (`go_mains=False`; the commands' mains stay hand-written).
  kitgen changes, generic: a kit's gen-init output outside its Lean trees (vr's `log.slog` model's
  `Init`) is shared Lean, not checked against `challenge_allow`; the KitLibs variant
  (`kitlibs-check.py`'s `variant_text`, new `heap_at=False`) omits `heapAt` when the kit's
  `TopLevelDefs` declares one (vr's; the variant's would be a duplicate declaration).
  `challenge_allow` (64 modules): the statement, `TopLevelDefs`, `Wire.Addrs` (the address lists,
  importing only `Perennial.Golang.Defn`: no address move needed), the package facts (`Base`) and
  gen-init's `Init`/`PkgTable` of every vr package and command (until 2026-11-29 also
  `pkg.events.SetFrameDecoder`, the hook's 100-line `wp_SetFrameDecoder`, which vsrwire's generated
  `Init.lean` ran its `init()` through: superseded, below, "No kit proof in a challenge"). The statement's closure: 165 modules, sorry-free but
  Goose's 140 axiomatized-type instances; `BootTable`/`BootCmdsLinked` omitted (the kit's proofs).
  Export test (VM, this branch with `dsv-export-fixes/2026-11-29` merged in a test copy): the export
  exits 0, leak check ok (6 handle warnings); in the tree goose `--check --project dsv-vr`, gen-init
  `--check` (298 files), `kitgen --check --no-codecs vr`, `tier-check --check` pass, the statement's
  module builds (2,870 jobs), the goal's stub builds with its one `sorry`, and kitlibs-check refuses
  only the template's `sorry` instance. Without the fixes branch the leak check fails only on the
  shared person-name lines and the statement on the variant's missing `Bounds` import (both the
  fixes branch's). Not done: the lab's `sandbox.sh --challenge` pretest.
- rabia, quepaxa: the paxos parts (statement premises as `statement.premises`: rabia's are all
  heap premises; quepaxa's include raw ones), Mains and the proof's `have` lines (`proof.have`).
- epaxos (2026-11-29, branch `dsv-kitgen-epaxos/2026-11-29`): done for the export: KITGEN's
  `statement` (the landed text unchanged: the file gains only kitgen's header line, as paxos's did),
  `addrs_module`, `challenge_allow`, `prompt`, `proof_roots`. Generic kitgen options it needed (no other
  kit's output changes): `statement.import_list` (every import, in the kit's order), `statement.binders`
  (the binder lines from `[go.BasicIntoValInj]` to the `σ`/`g` line, as written: epaxos's have a
  five-space `[go.BasicIntoValInj],` and no `threads` binder), `statement.threads` (a named bound,
  `rpcThreadBound`), `statement.heap_at='defs'` (`heapAt` is `TopLevelDefs`'s: the KitLibs variant
  does not declare it again; `defs.heap_at` is still not implemented, `TopLevelDefs` stays
  hand-written); gen-init's files outside the kit's trees (gods') need no `challenge_allow`. kitlibs-check's
  variant keeps the statement's own `σ`/`g` line (with or without `threads`). The address move, as
  paxos's: `epAddrs` and what it joins (`serverAddrs`, `replicaAddrs`, `replicaNodes`, `replicaIp`,
  `rpcAddrOf`, `replicaRpcAddrs`, `epClientAddrs`, `epStartAddrs`) into the generated `Addrs.lean`,
  names, namespaces, docs and bodies unchanged, so that `TopLevelDefs` imports `Addrs`, not `Start`
  (whose closure is the kit's whole proof). The roles are now all seventeen machines; the boot's
  commands are named (`boot.cmds`, the six servers), so its files are unchanged. Not generated:
  `TopLevelDefs`, the proof, Mains (the proof's shape is `robust_of_distProtoLisRBTT`'s, not the
  template's).
- dsv-vr, when it lands: replace `_vr_boot.py` by this `boot` section (tested):
  `table='server1'`, `owned=[vsrnet, pkg.replica, pkg.network, 'encoding.json']`,
  `opens` its three lines, `variables` (generic `GF`), `q='encoding.json.codecFresh (GF := GF)'`,
  `q_sep='\n    '`, `post` its two lines, `returns` its sentence, the two docs.

### No kit proof in a challenge (2026-11-29; the user's decision on #47)

A challenge gives the statement, its definitions and the generated plumbing, and **no part of the
kit's own proofs**. vr's was the one exception (branch `dsv-vr-noproof/2026-11-29`): `vsrwire`'s
`init()` calls `events.SetFrameDecoder(decodeFrame)`, and its generated `Init.lean` applied the kit's
proof `wp_SetFrameDecoder`, so `challenge_allow` gave that proof. Now the generated `Init.lean` of
`vsrwire`, and of every package above it (`vsrnet`, the twelve commands), take that call's spec as a
class, `examples.vsrwire.SetFrameDecoderHyp` (`examples/vsrwire/Base.lean`, a `Prop` class whose one
field is `events.SetFrameDecoder.spec`'s triple), as a section variable. The kit's proof is the
class's instance (`setFrameDecoderHyp_inst`, `pkg/events/SetFrameDecoder.lean`), which `BootLinked`
imports; a challenger proves the instance. This goes through gen-init, as a kit's
`INIT_CLASS_HYPS` (package -> class; `etc/gen-init.py`'s `dsv_class_hyps` adds the variable after
`package_sem` in the `Init.lean`/`InitLinked.lean` of every package whose closure holds the
package). `challenge_allow` no longer names `pkg.events.SetFrameDecoder`. No statement text,
axiom or `sorry` changed; the landed theorem's proof only names the instance.
(The `Init.lean`/`InitLinked.lean` split was not an option: `InitLinked` is linking, so the challenge
could not give it, and the split would propagate to `vsrnet` and every command, leaving their
initializers to the challenger.)

The other kits (paxos, craq, epaxos, gryff, swiftpaxos), checked on the same branch: every module
their `challenge_allow` gives is a statement, `TopLevelDefs`, `Addrs`, a package fact (`Base`), a
generated `Init`/`PkgTable`, or swiftpaxos's `Exts` (two lemmas about the sha extension's
instances), and their generated initializers apply only Perennial's and the framework's lemmas
(`errors.wp_New_errorString`, `wp_GlobalAlloc`, `wp_map_make1`, gryff's `wp_NewProph` and
`wp_slice_make3`): no kit proof shipped, nothing to change.

### The axiom allowlist (2026-11-30; the user's decision on #47; branch `dsv-axiom-allowlist/2026-11-30`)

Every machine of the craq, epaxos, gryff and swiftpaxos deployments runs net/http's package initializer,
whose only specs are Net's interim axioms `net.http.wp_initialize'` and `net.http.wp_init_first` (#61);
no proof can replace them (opaque initializers) and kitlibs-check admits no premise stating them (an
initializer triple; `model=net`). The user chose an **axiom allowlist** over a premise class (the
superseded branch `dsv-nethttp-inithyp/2026-11-30`: `net.http.InitHyp` as a fixed premise; not landed):
the challenge statements' text stays as exported, and the goal's `#print axioms` may show, besides
Lean's three, exactly the kit's allowlisted axioms.

- **Configuration**: KITGEN `allowed_axioms`, a list of (the axiom's full Lean name, why) pairs
  (`kitgen.py`'s `allowed_axioms` checks the shape). craq, epaxos, gryff, swiftpaxos list the two
  net/http axioms; paxos and vr none. Adding an axiom later (craq's log axioms, gob's, pending the
  project lead) is an entry in the kit file.
- **The export**: `challenge.conf` (the comparator's, in `DIR.lab`) gets one `allowed_axioms=NAME`
  line per entry; the statement's header gets an "Allowed axioms" paragraph naming each with its why
  (`etc/kitlibs-check.py`'s `allowed_paragraph`; the theorem's text is unchanged); CLAUDE.md's "Done"
  item 2 (template field `{{AXIOMS_DONE}}`) and the opening prompt (`{{AXIOMS}}`) name them. Without an
  allowlist every text is byte-identical to before (paxos, vr).
- **The checks**: `etc/dsv/statement/goal-check.sh` (step 3) accepts Lean's three and the conf's
  `allowed_axioms=`, refuses any other axiom (and `sorryAx`); `comparator-check.sh` passes them to the
  comparator's `permitted_axioms` and records them in `result.json`'s `axioms`.
- Not changed: the dsverify skill's text (`CHALLENGE.md`, "Done" 2, says Lean's three; the challenge's
  CLAUDE.md and statement header give the allowlist; changing the skill would change every export's
  skill hash), kitlibs-check (the non-vacuity instance's axioms are judged as before).
- **Checked** (VM, 2026-11-30, at 483798cba5): `etc/gates.sh` all passed (tcb 355 axioms / 0 sorries,
  73 collections match). Exports of craq, epaxos, gryff, swiftpaxos, paxos, vr: each exits 0, leak check
  ok, the statement builds, the stub builds with only its `sorry`, kitlibs-check refuses only the stub's
  `sorryAx`; the four kits' `challenge.conf` lists the two axioms. paxos's and vr's statement variant,
  CLAUDE.md and prompt are byte-identical to `lean`'s. `goal-check.sh` on the craq export: a goal over
  the two net/http axioms PASSes the axiom step; one with a third axiom FAILs naming it; the stub FAILs
  on `sorryAx`; on the paxos export the two-axiom goal FAILs (no allowlist). `comparator-check.sh` not
  run end to end (the lab's comparator tools).

### rabia and quepaxa challenges (2026-11-30; branch `dsv-rabia-quepaxa/2026-11-30`)

Taken over from dsverify-lab (#47). Both kits' proofs are finished; the math/rand vacuity fix (rabia's
and quepaxa's `Intn` premise unsatisfiable while `isPkgInit math.rand` was `True`) landed with
math-rand-isinit (`e6bfdf9ea8`, `notes/math-rand-isinit.md`): nothing left to do for it.
- **rabia**: the address move, as paxos's: `maxS`, `digits2`, `kitAddr`, `proxyAddr`, `netAddr`,
  `cfgAddr`, `cliAddr`, `cliCfgAddr`, `nC`, `serverAddrs`, `protoAddrs` from `Core/Proto.lean` to the
  generated `examples/rabianet/Addrs.lean` (KITGEN `addrs_module`; names, namespace `rabia`, docs and
  bodies unchanged; `Core/Proto.lean` imports it), so `TopLevelDefs` imports `Addrs`, not the protocol
  (its `rabiaKitAddrs` docstring now says `Addrs.lean`). `challenge_allow` (63 modules: the statement,
  `TopLevelDefs`, `Addrs`, every rabia package's and command's `Base`/`Init`, the `PkgTable`s; the
  statement's closure has 27 of them), `title`, `prompt`.
- **quepaxa**: KITGEN (the statement byte-identical to the landed text but kitgen's header line,
  through `import_list`, `binders` (its `∀ (qv : QpVocab)` bound between premises), raw `premises`,
  `heap_at='spec'`; `roles`, `challenge_allow` (51 modules), `prompt`, the Go paths, `proof_roots`).
  The address move: `decStr` (`Ghost.lean`), `portAddr` .. `unusedAddrs` (`Proto.lean`), `clientAddrs`
  (`Kit.lean`), `kitAddrs` (`StartAddr.lean`) into the generated `examples/quepaxanet/Addrs.lean`
  (`Ghost.lean` imports it); the hand-written `TopLevelDefs` imports it instead of `StartAddr`. Its
  Go mains, `TopLevelDefs`, proof and `Mains` stay hand-written.
- **What a challenge can carry** (kitlibs-check probe, every axiom verbatim through each kit's conf):
  rabia's gogo `Register*`, zerolog's `Event.*`, `Notify.wp_proofQuietSigs` are rule-1 specs; its two
  gogo `wp_initialize'` (initializer triples) and `runtime.initFuncsOk` (a triple over `@! f`, `f` in a
  list; accepted restated as nine explicit conjuncts, but runtime's shared `wp_initialize'` rests on
  the axiom) are allowlist candidates; its landed premise (go-redis `InitHyp`) is admitted (rule 2).
  quepaxa's `math.rand.Seed` (verbatim) and `fmt.Println` (restated over a copy of `printOk`) are
  carriable; `gob`'s and `yaml_v2`'s `wp_initialize'` are allowlist candidates; protobuf's
  `Marshal`/`Unmarshal` are stated over QuePaxa's message types (`msg.marshalPre`, `Msg.lean`: system
  vocabulary). Its landed premises cannot be carried: `GrpcHyp` (over the codec of QuePaxa's
  messages), `GrpcWorldHyp` (a ghost allocation law) and `MapHyp` (a `sync.Map` model instance and
  ghost laws) are refused under any conf. So quepaxa's challenge exports but is not provable through
  KitLibs; the allowlist (axioms) does not reach statement premises (the coordinator's decision pending).

### Builds and axioms

- fk-lean1, head 489560bccf (paxos retrofit, before the address move): the five kits' statements
  through a scratch module: each `*_remote_robust` depends on `propext`, `Classical.choice`,
  `Quot.sound` only.
- This host (the user's decision: kitgen work builds here), the final head's Lean (c1c8b0cbb4; the
  scratch module dropped): `lake build` of the five `TopLevelRobustness` proofs, 4,783 jobs, rc 0;
  `#print axioms` of paxos, rabia, swiftpaxos and epaxos (in their files) and of quepaxa (`lake env
  lean` on a file outside the repo): Lean's three axioms each. `build-slot.sh` cannot start in this
  session (`systemd-run` needs polkit rights it lacks, as `etc/gates.sh` notes), so the build took the
  three slot locks with `flock` itself and ran with `LEAN_NUM_THREADS=16`, the artifact cache on,
  `.lake/package-overrides.json` at `/shared/perennial-47ec64a9d` (built here).
- The exported paxos challenge (with the skill, the split; exported from the docs commit after
  f7559c131f, its Lean identical to the head's), built here in its own directory (one slot lock, the artifact
  cache, the same Perennial): `lake build` of the goal's module
  `Dsverify.Proof.github_com.xiang90.paxos.examples.paxosnet.TopLevelRobustness`, 2,477 jobs, rc 0,
  no error; the only `sorry` is the goal stub's (`declaration uses sorry` at its line 14). So the
  statement and everything it needs elaborate without the kit's specs and proofs.
- fk-lean1: my worktree `dsv-kitgen` and the branches `kitgen-export-*` removed there.

## What remains

- (2026-12-01) The plain examples (vr, and each kit as it converts) are exported by `etc/challenge-export.py`
  (`notes/plain-export.md`), which shares this file's export helpers; two fixes to kitgen's export came
  with it (vr's gen-init inputs kept, hraft's path-form `proof_roots`), recorded there.

- rabia, quepaxa, swiftpaxos: `challenge_allow` (and likely each kit's address move, as
  paxos's), then their exports; the quepaxa KITGEN retrofit (statement premises of raw form).
- epaxos's `go.mod` lacks the `models.lab` requirement, so its codec can't be checked by rpcgen.
- The lab side (not touched): comparator-check.sh's `tree=` mode; sandbox.sh `--challenge DIR`.
- The non-vacuity scaffold is untested against Lean (no kit with premises has a NonVacuityLinked yet).
- `go_consts` (`kit_gen.go`) is unexercised by any kit (the landed kits keep their addresses in
  `kit.go`; moving them changes the translation).
- `build-slot.sh` fails in sessions without polkit rights (`systemd-run`); builds here took the slot
  locks with `flock` directly.

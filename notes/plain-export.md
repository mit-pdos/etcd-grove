# plain-export: the proving challenge of an example in the plain form (`etc/challenge-export.py`)

Branch `plain-export/2026-12-01` (helper h18 of i76; mit-pdos/etcd-grove#76, comments 7316097312 and
7316160313). The dsverify lab's section-5 runs need a challenge per example; `etc/dsv/kitgen.py
--export-challenge` reads a kit file, which the plain form (vr's, `notes/vr-plain-plan.md`: its own part,
a hand-written statement taking no premise, the deployment checked in Go) does not have. This is the
plain examples' exporter. It writes the same lab inputs as kitgen's export, so the lab's scripts take
either (with the small changes below).

## Usage

```
etc/challenge-export.py EXAMPLE DIR [--no-skill] [--skill-from REV] [--code-changes 'not allowed'] [--allow-dirty]
etc/challenge-export.py --leak-check EXAMPLE DIR      # the leak check of an exported tree (run after every export)
etc/challenge-export.py --plan EXAMPLE                # what an export gives and keeps (writes nothing)
etc/challenge-export.py --check                       # every configuration loads and its plan holds (in etc/gates.sh)
```

Pure Python and git (no Lean, no build): it runs on any host with the tree and the pinned Perennial
(gen-init's `--list`). The export refuses a dirty tree (`--allow-dirty`: noted in CHALLENGE.txt).

## The configuration: `etc/challenges/<example>.toml`

| key | meaning |
|---|---|
| `title` | the prose name (CLAUDE.md's title; default the example's name) |
| `project` | its Goose project (`goose.py --check --project`; prophecy patches in `etc/proph-patches/<project>/`) |
| `root` | the part (`Vr`): the comparator's `layout=`, under which the agent's files are `<root>/{Spec,Proof,Code,GeneratedProof}/<Go module path>/` |
| `go_dir`, `go_pkg_dir` | the system's Go module and the driver package in it (the comparator's `test=`) |
| `statement`, `proof` | the statement's module (exported byte for byte) and the goal's (shipped as a `sorry` stub) |
| `namespace`, `theorem` | the goal is `Perennial.<namespace>.<theorem>`, of type `<theorem>.spec` (`--check` checks the statement declares it) |
| `proof_roots` | the example's own Lean trees (module prefixes, `Vr.Spec`, `Vr.Proof`): left out but the statement's closure and `give` |
| `owned` | its Lean package path (`github_com.tangledbytes.go_vsr`): the leak check refuses any module of that path outside the translations that is not given, wherever it is (a proof copied into another tree) |
| `give` | the other modules of `proof_roots` the challenge ships (patterns: `*` one name part, `**` any): the package facts (`Base`) and gen-init's `Init`/`PkgTable`, which `gen-init --check` regenerates from its fixed configuration of the example; each must be tier spec or defs, and what they import of the example must be given too |
| `tcb_collection` | the example's own trust-base baseline (shipped; every other example's is left out) |
| `allowed_axioms` | `{ name = "Perennial.<full name>", why = "..." }` each: the comparator's permitted axioms besides Lean's three (`challenge.conf`'s `allowed_axioms=`), named in CLAUDE.md's "Done" and the prompt; each one's declaring module is found (namespaces resolved from the source text; the export stops if one is not declared in the tree) and, when it is the example's, given with the example's modules it imports (its vocabulary), whatever their tier, provided none proves a function's spec (a `wp_` theorem: the export stops and says to split the axioms out; the leak check refuses one); a shared tree's (Net, the main tree) must be exported, which the export checks |
| `checks` | extra checks for CLAUDE.md's list (default none) |
| `prompt.system`, `prompt.check` | the opening prompt's sentences about the system |

`vr.toml` (tested) and `swiftpaxos.toml` (written ahead of its conversion; `--check` reports it
pending until its statement exists) are the two so far.

## What the export writes

DIR (the agent's tree; the tracked tree with exclusions, as kitgen's):
- left out: the example's proofs (every module of `proof_roots` neither in the statement's closure nor
  given); **every other example's Lean** (kitgen's `other_examples`: each kit's trees, `Dsverify/{Spec,
  Proof,Code,GeneratedProof,...}/<kit root>`, and each other plain part, `<Root>/`; a module of their
  `Spec`/`Proof` with their package path anywhere else), its proofs and its `Base`/`Init`/`PkgTable`
  alike, but the translations a shipped module imports (`prune_translations`, after the import closure
  below) and the `Spec`/`Proof` modules the statement imports (none so far); the kits' and other examples'
  trust-base baselines; notes, `.claude` but the skill, `old/dsverify`, the findings tracker, coordination
  files, the experiment scripts, and the export's own files (`etc/challenge-export.py`, `etc/challenges/`);
  then, iterated, every module importing a left-out one (an error if it is given);
- the goal's file, kitgen's stub (`theorem <thm> : <thm>.spec := by sorry`);
- `CLAUDE.md` from `etc/challenges/challenge-CLAUDE.md`: the goal, "Done" (Lean's three axioms and the
  allowlist), "Do not edit" (the statement and the example's modules in its closure; the environment as
  kits'), "Given" (a section of its own, so the lab's fixed-file parsers do not read the given files as
  fixed), the checks (`goose.py --check --project`, `proph_patch.py` if the project has patches,
  `gen-init.py --check`, `tier-check.py --check`). It says that where the dsverify skill's
  `CHALLENGE.md` describes a kit (kit file, `KitLibs`, `Dsverify/` paths), CLAUDE.md is what holds;
- `CHALLENGE.txt`: `source:`, `example:`, `project:`, `skill:`, `claude-md:`, `statement: plain`,
  `left-gen-init:` lines (the example's own gen-init outputs not given), `left-kit:`/`left-part:` lines (the
  examples left out, by their name in etc/gen-init.py: `DSV_KITS`, `PLAIN_PARTS`; "gen-init in a
  challenge" below);
- tier-check's lists filtered as kitgen's.

DIR.lab: `prompt.txt` (from `etc/challenges/challenge-prompt.txt`), `comparator/challenge.conf`
(`theorem=`, `solution=`, `layout=<root>`, `gomodule=`, `test=`, `perennial=`, `tree=`, `statement=`,
`allowed_axioms=`), `comparator/Challenge.lean`, `OFFLINE.txt`, `MANIFEST.txt` (`axiom`, `allow`,
`other`, `left` lines). No `kitlibs-check/`: no KitLibs variant and no kitlibs-check (Upamanyu: "no
kits, no kitgen, no KitLibs"; pending coordinator-E's confirmation). Adding one later is local: a
template, a variant writer and a `kitlibs-check/` directory in `export`, as kitgen's.

**The leak check** (after every export): (1) of the example's trees only the closure, the given and
the stub, and no module of its `owned` path anywhere else (outside the translations); (2) no other
example's Lean but translations, and **the export test** (kitgen's `other_example_leaks`, shared by both
leak checks): no module of another example's `Spec`/`Proof` (its trees, or its package path anywhere)
with a `theorem` or `lemma`; (3) none of the left-out kinds above; (4) the statement
byte-identical to the source's, the goal the stub, every `left-gen-init` file absent; (5) every import
of a repository module present; (6) no `sorry` in the statement's closure but Goose's
axiomatized-type instances; (7) kitgen's people-name check.

## Shared with kitgen

`etc/challenge-export.py` imports `etc/dsv/kitgen.py` as a module and uses its tiers/imports, closure,
tracked files, the exclusion lists, the stub, the name check, and helpers factored out of its export
for both: `filter_tier_lists`, `gen_init_list`, `perennial_pin`, `write_offline`, `plain_parts` (the
plain examples: gen-init's `PLAIN_PARTS` and `etc/challenges/*.toml`), and the other examples' handling,
`other_examples`, `example_of`, `prune_translations`, `other_example_leaks` (the export test) and
`left_example_lines`. (`plain_gen_keep`, which kept the plain parts' gen-init inputs, is gone.)

## gen-init in a challenge (2026-12-01, plain-export-2)

Until `plain-export-2`, both exporters kept every other example's generated `Init`/`PkgTable` with what
they import, so that `gen-init --check` could run in the challenge (it finds a package's fact by its
`IsPkgInit` instance in the package's `Base.lean`). hraft's `Base`s import its protocol library, so every
challenge shipped `Dsverify/Proof/github_com/hashicorp/raft/proto/*`, `iface/Stores` and more (29
non-generated modules with theorems; zeldovich-coordinator, #76 comment 7317646570). Now the export
leaves the other examples out whole and names them in CHALLENGE.txt (`left-kit: NAME`, `left-part: NAME`);
etc/gen-init.py reads those lines and does not generate those examples at all (`dsv_inits` drops the left
kits, and generates nothing of `Dsverify/` when none is left; `PLAIN_PARTS` entries are skipped). The
registrations modules (`Proof/runtime/PkgInitExt.lean`, a part's `PkgInitDsv.lean`: `EXT_PATHS`) are
generated from what is shipped, so in a challenge they are checked to hold at least those lines (the
left-out examples' registrations stay; `--check` would otherwise fail on the shipped file). A kit and a
plain part of the same name (swiftpaxos, while both existed) are the same system: the other form is left
out by its trees only (its package path is the exported example's). The alternative, moving what hraft's
`Base` needs into a defs module without lemmas, was not taken: it changes hraft's tree, and the next
example's `Base` could import its library again.

Changes to kitgen's own export (2026-12-01), found here:
- **A kit's export broke `gen-init --check` in the challenge since vr-plain**: it left `Vr/` out wholly,
  and gen-init then crashes on vr's packages (`KeyError: ...vsrnet`, the paxos export at `lean`
  `be03a22f44`). Now it leaves out only the plain parts' `Spec`/`Proof` modules but what gen-init needs
  (`plain_gen_keep`), and the leak check refuses the rest.
- **hraft's proofs were shipped in every other kit's challenge**: its `proof_roots` is written as a path
  (`github_com/hashicorp`), which matched no module. `kit_roots` now takes a root as a module prefix
  (`/` -> `.`). The paxos export loses about 880 hraft files (those its generated files import stay,
  as `other ... imported by generated`).
- The export's own files are left out of a kit's challenge too.

## The lab's scripts

Changed only where they named kit things, kit exports unaffected: `goal-check.sh`, `comparator-check.sh`,
`check-env.sh`, `sandbox.sh` read the run's name from `kit:` or `example:`; `goal-check.sh`'s environment
exempts `etc/proph-patches/<project>` (CHALLENGE.txt's `project:`, default `dsv-<kit>`);
`comparator-check.sh` takes the agent's files under `challenge.conf`'s `layout=` (kitgen writes
`Dsverify`, the default) instead of a fixed `Dsverify/`. `result.json` keeps its `kit` key (the name).

## Tests (2026-12-01)

On vr (exported on the VM from this branch, the tree committed as the lab does, the Lake packages linked):
- the export exits 0; leak check ok (25,859 Lean modules; the statement's closure 81 modules, sorry-free
  but Goose's 140 axiomatized-type instances; 6 handle warnings, as kitgen's); 26 of vr's modules (the
  statement, 13 `Base`, 12 `Init`/`PkgTable`), 54 gen-init outputs left out (the kits' `InitLinked`);
- in the export: `lake build` of the statement (1,658 jobs) and of the goal's stub (its one `declaration
  uses sorry`) succeed; `gen-init --check` (307 files), `tier-check --check`, `goose.py --check --project
  vr` pass;
- `goal-check.sh` on the export (the goal directory built as `sandbox.sh` does): PASS fixed files and
  environment, PASS the goal's build, FAIL axioms on `sorryAx` alone, SKIP non-vacuity and kitlibs-check,
  PASS the three checks: the stub is refused only for its `sorry`;
- negative tests: vr's `ServerProof.lean` planted in the export fails the leak check ("the example's,
  neither the statement's closure nor given", and its open imports); the same file planted under
  `Dsverify/Proof/github_com/tangledbytes/...` fails it ("a module of the example's package path");
- `comparator-check.sh`: not run (the comparator tools are not on the VM); `challenge.conf` checked by
  hand: `theorem=Perennial.github_com.tangledbytes.go_vsr.examples.vsrnet.vr_robust`, `solution=` the
  goal module, `layout=Vr`, `gomodule=github.com/tangledbytes/go-vsr` (so the agent's files are
  `Vr/*/github_com/tangledbytes/go_vsr/...`), `statement=` the statement, `tree=` the source commit, no
  `allowed_axioms`; `Challenge.lean` is the header plus the stub, as `check-env.sh` compares;
- kitgen: `--check` ok (8 kits); paxos exported before and after: the comparator files and prompt
  identical, CLAUDE.md identical, the differences the hraft files, the export's own files and vr's kept
  gen-init inputs (876 files fewer, `Vr/`'s 26 kept modules more); leak check ok (25,863 Lean
  modules); `gen-init --check` (307 files) and `tier-check --check` now pass in it (before: gen-init crashed).
- swiftpaxos (`origin/swiftpaxos-plain/2026-12-01` `80cc0eebb2`, in progress; `--plan` in a scratch
  worktree, dry): its given `Base` files import three Spec modules (`examples.swiftnet.RpcWire`,
  `swift.Counts`, `swift.Wire`), now in `give` (the lead: the wire model ships as fixed definitions, as
  accepted on #47). The plan holds: 45 modules of the part, of which the allowlisted gob axioms' five
  (`SwiftPaxos/Proof/encoding/gob/{Decoder__Decode,Encoder__EncodeW,NewDecoder,NewEncoder,Vocab}`, axioms
  only) and their vocabulary found automatically (`Spec/encoding/gob/*`, `Spec/.../swiftnet/Codec`,
  `Proof/.../swiftnet/NetRpc/Codec`, `Proof/.../lib/{Bufio,LibDeps,NetRpc}`); the other eight axioms are
  the shared trees' (`Proof/encoding/gob/Init`, `Proof/os/signal/Notify`, `Net/Proof/context/*`,
  `Net/Proof/net/http/{Init,InitFirst}`); `master`'s `InitLinked` and `runtime/PkgInitDsv` left out as
  `left-gen-init`; 407 modules of other examples kept for gen-init. Not exported (the conversion is
  not complete).

## Tests (plain-export-2, 2026-12-01)

The export test (`other_example_leaks`: another example's `Spec`/`Proof` module with a `theorem`/`lemma`),
on exports before (`5d61101918`) and after:

| export | other examples' modules shipped (translations) | with theorems | of which not generated |
|---|---|---|---|
| vr, before | 813 (373) | 211 (hraft 37, rabia 36, quepaxa 30, gryff 25, epaxos 24, paxos 22, swiftpaxos 20, craq 17) | 29, all hraft's (`proto/*`, `gprot/*`, `iface/Stores`, `InitLemmas`, `Threads/QTok`, two `Base`) |
| paxos (kitgen), before | 804 (373) | 202 (vr 13 instead of paxos) | the same 29 |
| vr, after | 1 (1: rabia's `internal/message` translation, imported by the shared gogo `proto/Spec`) | 0 | 0 |
| paxos, after | 1 (1) | 0 | 0 |
| swiftpaxos, after | 1 (1) | 0 | 0 |

On the VM (`/mnt/rocq/zp3-i76-h21/`), each export from this branch (swiftpaxos from
`origin/swiftpaxos-plain/2026-12-01` `330b336a9d` merged with it, in a scratch worktree): leak check ok (vr
25,047 Lean modules, was 25,859; paxos 25,060; swiftpaxos 25,067); in the export, `gen-init --check`,
`tier-check --check`, `goose.py --check --project` (and paxos's `kitgen --check --no-codecs paxos`) pass;
the statement and the goal's stub build (the stub with its one `sorry`); `comparator-check.sh` (tools from
`/mnt/rocq/dsv/lab/cache/tools/comparator`, `CMP_TOOLS`; the export committed as the challenge commit, the
goal directory made by hand) refuses the stub only for `sorryAx` (vr, swiftpaxos). A planted
`Dsverify/Proof/github_com/hashicorp/raft/proto/Lemmas.lean` fails vr's leak check twice (another
example's; with theorems). The reference solutions' import closures (vr's, swiftpaxos's) need no module
the export lacks.

**The comparator's challenge needs the allowlisted axioms** (found here): swiftpaxos's first
`comparator-check` died in lean4export ("Constant Perennial.encoding.gob.Decoder.Decode.wp_proof not found
in environment"): the comparator exports every permitted axiom from the challenge module, which imported
only the statement. The goal's stub (and so `Challenge.lean`, its copy with a header) now also imports the
modules declaring the allowlisted axioms that the statement's closure lacks (`stub_with_axioms`), in both
exporters: kitgen's kits with an allowlist (epaxos, gryff, craq, swiftpaxos's kit) lacked
`net.http.wp_init_first`'s module (craq `wp_initialize'`'s too).

How to rerun: `etc/challenge-export.py vr DIR` (any host); then in DIR, with `.lake/packages` linked to
the built packages, `lake build` of the statement and the goal, the CLAUDE.md checks, and
`etc/dsv/statement/goal-check.sh DIR GOAL` with GOAL holding `lab/` (DIR.lab), `CHALLENGE.txt` and
`challenge` (`commit=` of the tree's commit).

## The agent's trees: the whole part (rabia, 2026-12-01; superseded the same day by "The agent's trees are the proof_roots" below)

Found exporting rabia (helper h42 of i76; swiftpaxos's export, h41, hit the same): `comparator-check.sh`
took from the solution only `<part>/{Spec,Proof,Code,GeneratedProof}/<Go module path>/`. rabia's proof
also proves its libraries' functions under their own package paths (`Rabia/Proof/github_com/rs/zerolog/`,
`.../gogo/protobuf/`; swiftpaxos's uuid and concurrent-map likewise), as CLAUDE.md's layout has it, so
the reference solution could not pass. Now the export writes `owned_tree=` lines in `challenge.conf`
(`owned_trees`: the part's whole `Spec/` and `Proof/`, and `Code/`, `GeneratedProof/` under the Go module
path) and `comparator-check.sh` takes the solution's `.lean` files under them (a challenge without
the lines, a kit's, as before); CLAUDE.md and the prompt say so. Since the agent's trees then hold the
allowlisted axioms' modules (`Rabia/Proof/github_com/gogo/protobuf/proto/RegisterFile.lean`, ...), those
and their vocabulary are now fixed files ("Do not edit", refused by `comparator-check.sh`), no longer
"Given".

A goal with a premise: the configuration's `premises` (CLAUDE.md's sentence; default "the statement takes
no premise"). rabia's goal was `rabia_robust_of.spec`, `rabia_robust.spec` from go-redis's `InitHyp`
(notes/rabia-plain-plan.md §7 Q1), defined in the statement's file; since 2026-12-01 (#76 comment
7326991675) it is `rabia_robust.spec` itself, whose one premise is the fips140 GODEBUG condition, go-redis's
initializer an allowlisted axiom (`github_com.go_redis.redis.v8.wp_initialize'`, declared in the main tree's
generated `Proof/github_com/go_redis/redis/v8/Init.lean`, which the stub and `Challenge.lean` import).
Re-exported to `/mnt/rocq/dsv/challenges/rabia-plain` (helper h50; the earlier export, with the
`InitHyp` premise, kept at `rabia-plain.old-premise`).

## swiftpaxos's roots (h41, 2026-12-01)

The first comparator-check of swiftpaxos with its **real proof** as the solution failed: `proof_roots` was
the whole part (`SwiftPaxos.Spec`, `SwiftPaxos.Proof`), so the part's library proofs (google/uuid's,
concurrent-map's: 27 modules) and `runtime/PkgInitDsv` were left out, and they are outside the comparator's
agent layout (`SwiftPaxos/*/github_com/imdea_software/swiftpaxos`), so no solution could supply them.
(h21's solution-closure test counted the whole part as the agent's.) Now `proof_roots` is the system's
package path only, as the kit's was (`proof_roots=[SWIFT]`): those modules and the gob axioms' ship as the
environment. Two consequences: (1) the exporter gave an allowlisted axiom's vocabulary (its module's
imports under `proof_roots`) only when that module was itself under them; the gob axioms' modules, now
shipped, state their specs over the system's codec modules (`examples/swiftnet/{Codec,NetRpc/Codec}`,
`lib/{Bufio,LibDeps,NetRpc}`), so the vocabulary is now taken from every allowlisted axiom's module
(`plan`); (2) the shipped uuid proofs import `lib/LibSpecs` (the statements of uuid's specs, defs, no
theorem), now in `give`. A plain example whose part translates other libraries needs the same.

## The agent's trees are the proof_roots (#76, 2026-12-01)

Decided (#76, comment 7327869792): a plain challenge is in swiftpaxos's form. The challenger proves the
system's own package, which is the configuration's `proof_roots` (for an example whose part translates
libraries, its package path: `<Part>.{Spec,Proof}.<Go module path>`); the part's library proofs, its
trust-boundary axioms under their own package paths and `runtime/PkgInitDsv` ship as given environment.
The exporter (branch plain-export-3, ported from rabia-fips's and swiftpaxos-plain-x's commits):

- `owned_trees`: the `proof_roots` as paths, and the part's `Code/` and `GeneratedProof/` under the Go
  module path, written as `challenge.conf`'s `owned_tree=` lines; `comparator-check.sh` takes the
  solution's `.lean` files under them only (a kit's challenge, without the lines, as before). With the
  whole part as roots (vr) these are the part's whole `Spec/` and `Proof/`.
- `part_env`: the part's `Spec/` and `Proof/` outside those trees, named in CLAUDE.md's "Do not edit"
  (`- anything under X/ but X/<Go module path>/`), which `goal-check.sh` reads and checks as environment
  (none when the roots are the whole part).
- the allowlisted axioms' modules and their vocabulary (every allowlisted axiom's module's imports under
  `proof_roots`, also for a module outside them) are fixed files ("Do not edit"; a module outside the
  roots ships as environment anyway); `premises` (CLAUDE.md's sentence; default "the statement takes no premise").

The section "The agent's trees: the whole part" above was the first step (rabia's first export); a
configuration names its roots now, and the part's other trees follow.

Tested (h54, on the VM, `/mnt/rocq/zp3-i76-h54/`): vr exported from this branch: leak check ok (25,047 Lean
modules; the statement's closure 81), the export test (one shared translation, no other example's theorem),
the real proof's closure needs nothing the export lacks; `challenge.conf` has `owned_tree=Vr/Spec`,
`Vr/Proof` and `Vr/{Code,GeneratedProof}/github_com/tangledbytes/go_vsr` (vr's roots are the whole part, so no
part environment line in CLAUDE.md); `gen-init --check`, `tier-check --check`, the statement's and the
stub's builds pass; `goal-check.sh` refuses the stub for `sorryAx` alone; with vr's real proof (`Vr/{Spec,
Proof}`, 162 files) as the solution, `comparator-check.sh` PASSES (Lean's three axioms, both kernels) and
`goal-check.sh` passes.

## The agent's trees: the system's package only (rabia re-export, h50, 2026-12-01)

zeldovich-coordinator (#76 comment 7327869792): rabia's challenge takes swiftpaxos's form, the challenger
proves only the system's own package. `proof_roots` is the system's package path
(`Rabia.Spec.rabia`, `Rabia.Proof.rabia`); the part's library modules (zerolog's and gogo's facts,
initializers, proofs and allowlisted axioms with their vocabulary, `runtime/PkgInitDsv`) are outside the
roots and ship as the environment (no longer "Given" or fixed files). The exporter: `owned_trees` is now
the `proof_roots` as paths plus `Code/` and `GeneratedProof/` under the Go module path (for rabia the
comparator's default four trees; vr's unchanged, its roots the whole part), and `part_env` names the part's
trees outside them, which CLAUDE.md's "Do not edit" lists as "- anything under `X/` but `Y/`" and
`goal-check.sh` now adds to its environment check (a solution that edits a shipped library proof fails
"done"; the comparator already took nothing from outside the agent's trees). From swiftpaxos's branch,
`6bf1d95b87` (the vocabulary of every allowlisted axiom's module, also outside the roots). Results:
STATUS.md, the entry of this date.

## quepaxa (h111, 2026-12-02)

`etc/challenges/quepaxa.toml`: swiftpaxos's and rabia's form, `proof_roots` the Go module path `raxos`
(`QuePaxa.{Spec,Proof}.raxos`), the fips140 premise (go-redis's initializer), `allowed_axioms` the 35
`axiom` lines of `etc/tcb-collections/quepaxa.txt` at their **full names**: the collection (`etc/tcb-report.py`'s
`short`) drops the namespace `Perennial.EtcdGrove.`, which the comparator and the exporter's
`Perennial(\.\w+)+` need back (`Perennial.EtcdGrove.grpcConn`, `Perennial.EtcdGrove.sync.Map.Load.wp_proof`,
...). Two of the allowlisted axioms' modules are under the roots (`proto/client/PbClientBatch`,
`replica/src/PerTypeConsensus`: fixed files, with `Hyp`, `Msg`, `AtoiSpec`, `Pure/Smr`,
`PerTypeConsensusDefs`, their vocabulary).

**The name check failed every export from `lean`** since the MIT `LICENSE` (2026-12-01): its copyright line
names a person. The license requires the notice in every copy, so `etc/dsv/leak-names.txt` allows it
(`^LICENSE$`, the `Copyright (c)` line). Comments in shipped files that named the reviewer were reworded
(`etc/goose.py`, `Proof/sync/Map*.lean`, `PbClientBatch.lean`).

Exported on the VM to `/mnt/rocq/dsv/challenges/quepaxa-plain` (and `.lab`) with the comparator tools of
Lean v4.36.0 (`/mnt/rocq/dsv/lab/cache/tools/comparator-v4.36.0`, `CMP_TOOLS`; `LEAN_TC` the elan
v4.36.0 toolchain): results in STATUS.md, the entry of this date.

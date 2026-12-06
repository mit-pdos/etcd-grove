# hashicorp raft as a plain top-level example (2026-12-01; etcd-grove#76)

Branch `hraft-plain-h34/2026-12-01` (helper h34 of #76's lead), off `origin/lean` `166b9fdfab`. Template:
vr (`notes/vr-plain-plan.md`, landed: `Vr/`, its "Conventions to revisit"); read beside
`notes/paxos-plain-plan.md` and `notes/swiftpaxos-plain-plan.md` (§4, §8 step A: the part move).

## State (2026-12-01): phase 2 (helper h52, branch `hraft-plain-a/2026-12-01`): see §8

Phase 1 (this plan, h34) left the Go and Lean unchanged; phase 2 (§8) made the move and the statements,
with the decisions of #76 7327862329 (Q1-Q8).

## Phase 1's summary (2026-12-01)

hraft is the example vr copied its form from, so most of #76's target is already met: every statement
quantifies over a deployment passed as a Go value, checked in Go, with no premise on it, and there are no
per-machine commands (gone 2026-11-28, `notes/dsv-hraft.md`, "The deployment value"). **No Go change is
needed for the conversion** (§2 lists optional ones, for the lead). What is left is plumbing and text:
the kit (`etc/dsv/hraft.py`, kitgen's three outputs), the part (`Dsverify/` → `Hraft/`), the statement
files (the trusted definitions still in `Proof/.../TopLevelDefs.lean`), the `_kit` corollaries, the
`TopLevelWitness`es, the `go.BasicIntoValInj` binder, and kit vocabulary. The proof work is small (§5);
the move is large (about 1,700 Lean files, 360k lines, by script).

Decided for the round (#76's lead, `PHASE1-BRIEF.md`; not reopened here): names `<ex>_robust`, `<ex>_dist`,
goose project `<ex>`, collection `<ex>.txt`, part `<Ex>/`; no corollary at the old deployment; no
`go.BasicIntoValInj` binder; common homes for what is shared; existing trust-boundary axioms stay named
axioms; no statement premise of any kind (a premise needs an option list in §7). hraft's names already
fit: `hraft_nocrash_robust`, `hraft_robust`, `hraft_dist`; the antithesis theorem keeps
`hraft_antithesis_robust_nocrash`, `hraft_ant`.

**Coordination**: zeldovich-proving-3 is active on #68 (antithesis H2b just proved
`hraft_antithesis_robust_nocrash`; H3, the crash variant, is next) in the same files. The move (step A,
§5) touches every hraft file, so it should go when #68 has no branch in flight, or #68's branches rebase
across it with the same `sed` (§5); the lead decides (Q8).

## 1. What is already in the target form, per theorem

Three top-level theorems, all proved on `lean`, one collection each beyond the libraries':

| | `hraft_nocrash_robust` | `hraft_robust` | `hraft_antithesis_robust_nocrash` |
|---|---|---|---|
| statement file | `Dsverify/Spec/github_com/hashicorp/raft/examples/hraftnet/TopLevelRobustness.lean` | same file | `Dsverify/Spec/.../examples/antithesis/TopLevelRobustness.lean` |
| proof | `Dsverify/Proof/.../hraftnet/TopLevelRobustness.lean:105` | same, `:207` | `Dsverify/Proof/.../antithesis/TopLevelRobustness.lean:368` |
| deployment as a Go value | **yes**: `hraft_dist.Deployment` (`servers : List Member{rpc, conf}`, `clients : List GoString`), `deploymentLit d` | **yes**, the same | **yes**: `hraft_ant.Deployment{kit, collector, preVote}`, `kit` the hraftnet deployment |
| checked in Go, no premise on `d` | **yes**: `hraftnet.WellFormed` (`deployment.go:51`) first in `Orch`/`Client`/`Server` | **yes**, and `rserver.ServerR` | **yes**: `antithesis.WellFormed` (`antithesis/deployment.go:35`) first in the four entry points |
| `WellFormed` permissive | servers: **yes** (1..255, the code's); clients: **no**, 1..8 is the proof's, the code allows 256 (below) | same | adds `MinServers = 3`: the model's scope, not the code's and, by `git grep`, not used by the proof (below) |
| bounds' origin, stated in the header | steps `2^62`, threads `2^28`: the proof's, said so (`hraftStepBound`, `hraftThreadBound`); the header calls the client bound the code's, which is inexact (below) | same | same (the kit's); the checker's own bound is the program's (`Stream.Bounded`) |
| thread bound | fixed `2^28`: forced (net/rpc's server `2^31`, net/http's first initialization `2^30`, raft's quarter tokens), as paxos's brief allows | same | same |
| premises | none | **one**: every server machine's `/var/lib/hraft` is an empty root of its file system (Q3) | none |
| `go.BasicIntoValInj` binder | **present** (drop: round decision) | present | present |
| package-assumption classes | `hraftnet.Assumptions` | `hraftnet.Assumptions`, `rserver.Assumptions` | `antithesis.Assumptions` |
| trusted definitions in the statement file | **no**: `Proof/.../hraftnet/TopLevelDefs.lean` (structures, `deploymentLit`, three programs, `machines`, `kitDeployment`, both bounds) | **no**: also `TopLevelCrashDefs.lean` (`fsOf`, `hraftDataDir`, `rserverProg`, `crashServers`, `stableMachines`) | **no**: `Proof/.../antithesis/TopLevelDefs.lean` |
| corollaries | `hraft_nocrash_robust_kit` (at `kitDeployment`) | `hraft_robust_kit` | none |
| `TopLevelWitness.lean` | yes (`premise_sat%` (renamed 2026-12-05: `assumption_sat%`) of both, at `kitDeployment`) | yes | yes |
| part | `Dsverify/` | `Dsverify/` | `Dsverify/` |
| kit vocabulary | "the hraft kit" in the header and docstrings; `KitG`, `HK`, `kitPs`, `kitSS`, `kitQ`, `Kit*.lean`; Go `kit.go`, `kit_gen.go`, `KitDeployment()` | same | Go field `Deployment.Kit`, Lean `hraft_ant.Deployment.kit`, "the kit's" throughout the header |
| driver's non-vacuity Go test | `hraftnet/kit_test.go` `TestDeployment` (random deployments, 1-7 servers, 1-8 clients, every operation kind and admin request answered); `examples/dsverify/hraftrobust` (namespaces, crashes) | `hraftrobust` (at `KitDeployment`, crash-kill) | `examples/dsverify/hraftantithesis` (`ANT_RUN=1 ANT_VERIFIED=1`: the real `antithesis.Server`/`Client`/`Collector`, 3 and 5 servers; orchestrator `OrchRun`, `Orch`'s body with test knobs); no `TestWellFormed`/`TestBadDeployment` for `antithesis` (§2) |

**The deployment's bounds, from the Go** (`examples/dsverify/hraft/examples/`):

| check | origin | where |
|---|---|---|
| 1 to `MaxServers` = 255 servers | **the code's**: the orchestrator sends the first configuration's size `n0 ≤ len(Servers)` in one byte (`hraftnet/kit.go:76`), and `rserver` keeps it in a one-byte marker file (`rserver/rserver.go:144`). At least one: `chooseN0` draws from `1..n` (`kit.go:55`) | `hraftnet/deployment.go:26`, `:54` |
| 1 to `MaxClients` = 8 clients | **the proof's**, not the code's. The code's bound is 256: an element is `c<<56 \| seq % 2^56` (`opID`, `kit.go:513`), so clients `0..255` have distinct elements, and with 256 or more two clients' elements collide. 8 is the proof's list bound: `KitQ.lean:197` `regOf_bound` bounds the list by distinct ids, `8 · m · 2^56 ≤ 2^62` (`outBound`), which needs `m ≤ 8`. The workload bounds the list far lower (`MaxOps = 2^20` operations a client, 8 bytes each: `m · 2^23` bytes), which would allow 256 clients but needs the proof to count a client's operations (Q1). (The header's other reason, the frames: with 8 or more clients a read's answer may exceed remote's `2^26`-byte frame, and the read gets no answer and constrains nothing: no panic, no bound.) At least one: vr's choice | `hraftnet/deployment.go:30`, `:54` |
| every address `AddrOk`, distinct | the network model's (`addrOk`); one listener per address (servers' net/rpc and configuration listeners, clients' `remote.ServeClient`) | `deployment.go:57-63`, `:70` |
| (antithesis) at least `MinServers` = 3 servers | **the model's scope** (`HashicorpRaft.tla`: "three or more fixed voters"), not the code's. The proof's `WF` carries it (`antithesis/Defs.lean:40`), but `git grep` finds no use of the conjunct; if none, dropping it widens the theorem to 1 and 2 servers with no proof change, while Antithesis's claim that an accepted stream is a `HashicorpRaft` behaviour is only made for 3 or more (Q2) | `antithesis/deployment.go:30`, `:36` |
| (antithesis) the collector's address `AddrOk`, distinct from the others | the network model's | `antithesis/deployment.go:36-43` |

## 2. The Go change

**None is needed.** Every program already takes the deployment and checks it first; there is no
`cmd/`. The ones below are optional; they are listed for the lead and are none of the system's code
(raft's fork is unchanged). Each would go in step A with the regenerated translation:

1. **Kit vocabulary in file and function names** (as vr and paxos did): `hraftnet/kit.go` →
   `hraftnet.go`, `kit_test.go` → `hraftnet_test.go`, `kit_gen.go` (kitgen's constants) → `consts.go`,
   hand-written, without its "Code generated" line (the constants unchanged; the Lean reads them from
   the translation, so no proof changes); `KitDeployment()` → `ExampleDeployment()` (paxos's name; used
   by `covmachine`, `deployment_test.go`, `hraftrobust`); comments "the kit" → "the driver". The
   translation's declarations do not change (goose translates per package), only its file order may.
2. **`antithesis.Deployment.Kit` → `Cluster`** (Lean `hraft_ant.Deployment.kit` → `cluster`): kit
   vocabulary in a field the statement names. A statement-text change (Q6).
3. **`antithesis/deployment_test.go`**: `TestWellFormed` and `TestBadDeployment` for `antithesis`,
   as hraftnet's (every entry point, `Orch`, `Client`, `Server`, `Collector`, returns at once on a
   malformed deployment or an index that is no machine's). A test only.
4. Only if Q1 says so: `MaxClients` = 256 (the code's). Only if Q2 says so: `MinServers` dropped.

Not changed, and why: `chooseN0` keeps the first configuration a random `1..n` (the servers beyond
`n0` start empty and join through the admin's membership changes: that is raft's own bootstrap, which
the driver exercises; the round's "every server machine runs the system" holds, every server runs
raft); `OrchRun` stays the runner's (`Orch` with test knobs, not in the statement).

## 3. The new statement files (draft)

Both files keep their headers, edited as below; the definitions move into them from `TopLevelDefs.lean`
and `TopLevelCrashDefs.lean` unchanged but for names; then the specs.

### `Hraft/Spec/github_com/hashicorp/raft/examples/hraftnet/TopLevelRobustness.lean`

Header (today's, kept; edits): "The hraft kit, closed" → "**hashicorp raft over Go's net, closed**";
"`deploymentLit d`, `TopLevelDefs.lean`" → "below"; the client bound's reason restated (§1: 1 to 8 clients
is the proof's list bound; the code allows 256) or, if Q1 raises it, "1 to 256 clients, the code's";
"porcupine over `kit.go`'s `Model()`" → "`hraftnet.go`'s"; "`go.BasicIntoValInj`" dropped from the
classes; the paragraph **"At the kit's old deployment"** deleted (no corollaries); "Trusted besides:
the Goose translation of the fork and the kit (`Dsverify/Code/...`)" → "the fork and the driver
(`Hraft/Code/github_com/hashicorp/`)", "`etc/tcb-collections/dsv-hraft.txt`" → "`hraft.txt`"; a closing
paragraph as vr's: "This file holds everything the theorems are stated in beyond the translated Go and
the framework, in reading order: the deployment (...), `deploymentLit`, the machines and their programs,
the bounds, the crash deployment's programs, and the statements." `hraft_robust`'s section keeps its
premise paragraph unless Q3 changes it.

```lean
module

public import GooseLang.Ext.Net.Adequacy
public import GooseLang.Ext.NetFs.Adequacy
public import Hraft.GeneratedProof.github_com.hashicorp.raft.examples.hraftnet
public import Hraft.GeneratedProof.github_com.hashicorp.raft.examples.hraftnet.rserver
public import Robustness.Statement

@[expose] public section
noncomputable section
set_option linter.iris.style.nameCheck false

namespace Perennial
open Iris Iris.BI Net

namespace hraft_dist

/-! ## The deployment, as the programs receive it -/
structure Member where            -- Go's `hraftnet.Member` (docstring as today)
  rpc : GoString
  conf : GoString
structure Deployment where        -- Go's `hraftnet.Deployment` (docstring as today)
  servers : List Member
  clients : List GoString

section programs
variable [GooseExts] [GoGlobalContext]
def deploymentLit (d : Deployment) : Expr := …   -- today's, unchanged
variable [GoSemanticsFunctions]
/-! ## The programs and the machines (servers that never crash) -/
def orchProg (d : Deployment) : Expr := …       -- today's: `hraftnet.initialize' #() ;; Orch(d)`
def clientProg (d : Deployment) (c : Nat) : Expr := …
def serverProg (d : Deployment) (i : Nat) : Expr := …
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) := …
end programs
end hraft_dist

namespace github_com.hashicorp.raft.examples.hraftnet
/-! ## The bounds (the proof's) -/
def hraftStepBound : Nat := 2 ^ 62     -- docstrings as today
def hraftThreadBound : Nat := 2 ^ 28

section fs
attribute [local instance] NetFs.kvraftExts NetFs.kvraftExtsSemantics NetFs.kvraftExts_hasFs
abbrev fsOf (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world
def hraftDataDir : GoString := go!"/var/lib/hraft"
end fs
end github_com.hashicorp.raft.examples.hraftnet

namespace hraft_dist
section programs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]
/-! ## The crash deployment (`hraft_robust`) -/
def rserverProg (d : Deployment) (i : Nat) : Expr := …    -- today's
def crashServers (d : Deployment) (σ : Nat → state) : List (Expr × state) := …
def stableMachines (d : Deployment) (σ : Nat → state) : List (Expr × state) := …
end programs
end hraft_dist

namespace github_com.hashicorp.raft.examples.hraftnet
open hraft_dist (machines crashServers stableMachines)

section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet
/-- See the file header. -/
def hraft_nocrash_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    (d : hraft_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (machines d σ) g hraftThreadBound hraftStepBound
end nocrash

section crash
open NetFs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs
/-- **hraft with servers that crash and restart** (see the file header, `hraft_robust`). -/
def hraft_robust.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [hraftnet_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
    [rserver_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
    (d : hraft_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    (∀ i, i < d.servers.length →
      hraftDataDir ∈ (fsOf (σ (1 + d.clients.length + i))).fs.roots.map (·.1) ∧  -- Q3
      ∀ c, (fsOf (σ (1 + d.clients.length + i))).lookup (joinPath hraftDataDir [c]) = none) →
    Robustness.Robust (crashServers d σ) (stableMachines d σ) g hraftThreadBound hraftStepBound
end crash
end github_com.hashicorp.raft.examples.hraftnet
end Perennial
```

The only changes to the two statements' text: `[go.BasicIntoValInj]` removed; the two `_kit` specs
deleted; `kitDeployment` deleted. The machines, programs, bounds and premise are today's, word for word.
The programs may be written inline in `machines` with GooseLang's coercions, as vr's after review
(`(@! hraftnet.Client) (deploymentLit d) #(W64 c)`), with `orchProg`/`clientProg`/`serverProg` kept as
proof-side abbreviations (`ProgsLinked.lean`, `machines_eq` by `rfl`): the lead's call (Q7).

### `Hraft/Spec/github_com/hashicorp/raft/examples/antithesis/TopLevelRobustness.lean`

Header kept, edits: "the kit's" → "hraftnet's" (or "the cluster's") throughout; "(`hraft_ant.deploymentLit
d`, `TopLevelDefs.lean`)" → "below"; "`go.BasicIntoValInj`" dropped; "the kit's server and client machines'
addresses" → "hraftnet's deployment (`cluster`)"; trusted-besides paths `Hraft/`; if Q2 drops
`MinServers`, the bullet "at least 3 servers" goes and the scope paragraph says the deployment may have 1
or 2 servers, outside the model's scope; plus vr's closing paragraph.

```lean
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.TopLevelRobustness
public import Hraft.GeneratedProof.github_com.hashicorp.raft.examples.antithesis

@[expose] public section
noncomputable section
set_option linter.iris.style.nameCheck false

namespace Perennial
open Iris Iris.BI Net

namespace hraft_ant
structure Deployment where              -- Go's `antithesis.Deployment` (docstring as today)
  cluster : hraft_dist.Deployment       -- today `kit` (Q6)
  collector : GoString
  preVote : Bool

section programs
variable [GooseExts] [GoGlobalContext]
def deploymentLit (d : Deployment) : Expr := …   -- today's (field name `Cluster` if Q6)
variable [GoSemanticsFunctions]
def orchProg (d : Deployment) : Expr := …
def clientProg (d : Deployment) (c : Nat) : Expr := …
def serverProg (d : Deployment) (i : Nat) : Expr := …
def collectorProg (d : Deployment) : Expr := …
def machines (d : Deployment) (σ : Nat → state) : List (Expr × state) := …
end programs
end hraft_ant

namespace github_com.hashicorp.raft.examples.antithesis
section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet
/-- See the file header. -/
def hraft_antithesis_robust_nocrash.spec : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [antithesis_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]
    (d : hraft_ant.Deployment) (σ : Nat → state) (g : GlobalState),
    Robustness.Robust [] (hraft_ant.machines d σ) g
      github_com.hashicorp.raft.examples.hraftnet.hraftThreadBound
      github_com.hashicorp.raft.examples.hraftnet.hraftStepBound
end nocrash
end github_com.hashicorp.raft.examples.antithesis
end Perennial
```

Importing hraftnet's statement file is a Spec-to-Spec import (tier 2): the antithesis deployment
embeds hraftnet's, as in Go. The two statement files are the whole trusted text (with the translation,
`Robust`, the extensions); about 330 and 300 lines.

## 4. What each kit and `Dsverify/` concept becomes, file by file

**One part, `Hraft/`**, for hraftnet, rserver, disk, snapstore, raft's fork and antithesis (with its
checker): one goose project translates them all today and antithesis builds on hraftnet's proofs
(`antithesis/ProgsLinked.lean` imports `hraftnet/BootLinked`, `DeploymentLit`, `InitLinked`; its Link
uses hraftnet's). Two parts would need one to import the other, which the parts' rule ("nothing outside
it imports it") forbids.

| today | becomes |
|---|---|
| `etc/dsv/hraft.py` `GOOSE` (project `dsv-hraft`) | `Project(name="hraft", root="Hraft", …)` in `etc/goose.py`'s `PROJECTS` (vr's, paxos's), its `lean_roots` with `=Hraft` for the fork and `examples/lib/durable`, the rest unchanged (Net's remote, net, net/rpc, net/http, vendor, httpguts, go/token; the main tree's lintest, porcupine, os, …); `packages` and `std_models` unchanged |
| goose.py's `durable` project, its `Part(root="Dsverify", …)` (`etc/goose.py:966`) | `Part(root="Hraft", …)` |
| `etc/dsv/hraft.py` `PKGS`/`PROGRAMS`/`MAIN`/`MAIN_GEN`/`OWN`/`special` (`raft_cfg`, `errs_cfg`, the error and key tables: ~170 lines) | a `PLAIN_PARTS` entry of `etc/gen-init.py` (`Part(name='hraft', root='Hraft', pkgs=…, programs=…, main=…, main_gen=['bufio'], own=(_DURABLE,), special=hraft_special)`), the Python moved as is (`hraft_special` = today's `special`, with `raft_cfg`, `RAFT_ERRS`, …); its `PkgTable` paths under `Hraft/` |
| `Dsverify/Proof/runtime/PkgInitDsv.lean` (net/http's, net/rpc's `ExternalInit`, imported by four `InitLinked.lean`) | the part's own `Hraft/Proof/runtime/PkgInitDsv.lean`, by gen-init's per-part registry (swiftpaxos's branch made `SwiftPaxos/Proof/runtime/PkgInitDsv.lean`: step A reuses that gen-init change once it lands) |
| `etc/dsv/hraft.py` `KITGEN` | gone. Its keys: `go_consts` → `hraftnet/consts.go` hand-written (§2.1; if §2.1 is not taken, `kit_gen.go` hand-maintained with its "generated" line removed); `codecs` (the two `rpc.toml`s) → `etc/gates.sh`'s list of plain examples' rpcgen inputs (swiftpaxos's branch adds it); `boot`/`boots` → `etc/gen-driver-boottable.py` (below); `prompt`, `proof_roots` → the challenge question (Q5) |
| `Proof/.../hraftnet/BootTable.lean`, `rserver/BootTable.lean` (kitgen's, 688 + 723 lines, `KitG`) | `etc/gen-driver-boottable.py` entries `hraft` (pkg `hraftnet`, owned `net.rpc`, `g_off_le`) and `hraft-rserver` (pkg `hraftnet.rserver`, owned `rpctransport`, `net.rpc`, `g_off_le`); the generator already writes a table in its program's namespace. Its structure is `BootG`: `KitG`/`kitG_own`/`kitG_rserver` → `BootG`/`bootG_own`/`bootG_rserver` in the importers (263 + 10 uses, `sed`) |
| `Spec/.../hraftnet/TopLevelRobustness.lean`, `Spec/.../antithesis/TopLevelRobustness.lean` | §3 |
| `Proof/.../hraftnet/TopLevelDefs.lean`, `TopLevelCrashDefs.lean`, `Proof/.../antithesis/TopLevelDefs.lean` | deleted, their definitions in the statement files; their importers (`hraftnet/{DeployDefs,Start,Machines,StartCrash}.lean`, `antithesis/Defs.lean`) import the statement files instead (tier: defs importing a spec, allowed) |
| `kitDeployment`, `kitDeployment_wf` (`DeployDefs.lean:95`), `hraft_nocrash_robust_kit`, `hraft_robust_kit` (spec and proof, `TopLevelRobustness.lean:183`, `:303`) | deleted (round decision: no corollary at the old deployment) |
| `Proof/.../hraftnet/TopLevelWitness.lean` (107), `Proof/.../antithesis/TopLevelWitness.lean` (51) | deleted (CLAUDE.md, "Top-level results and trust": non-vacuity is a Go test) |
| `[go.BasicIntoValInj]` in the three specs | removed; the three proofs take the instance from `sem` (an instance of `go.Semantics`, through `CoreSemantics`'s `basic_into_val_inj`), as vr's: one `haveI` each, the `intro` patterns one name shorter. The 43 proof files with `variable [go.BasicIntoValInj]` are unchanged |
| `etc/dsv/tools/hraft-codec.py` (3397 lines; generates 16 codec proof files, `--check` in `etc/gates.sh:239`) | **kept as an ordinary generator**, moved to `etc/hraft-codec.py` (its output paths `Dsverify/` → `Hraft/`, "the kit's" → "the driver's" in its templates and docstrings; the generated files' marker line follows). It is a proof generator for hraft's two rpcgen codecs, of the kind of `gen-link.py`, not kitgen: nothing in it is kit configuration |
| `etc/dsv/tools/hraft-link.py`, `hraft-kit-link.py`, `hraft-ant-link.py` (behind `etc/gen-link.py --hraft`, `--hraft-snapstore`, `--hraft-kit`, `--hraft-ant`) | moved to `etc/` beside `gen-link.py` (paths `Dsverify/` → `Hraft/`); `--hraft-kit` renamed `--hraftnet` (and `hraft-kit-link.py` → `hraftnet-link.py`); `--hraft-check`'s list `etc/link-lean-first-hraft-check.txt` paths updated |
| `Dsverify/{Code,GeneratedProof,Proof,Spec}/github_com/hashicorp/**` (16 + 21 + 982 + 668 files) | `Hraft/…`, same paths below the root; every `Dsverify.` module name in them → `Hraft.` (`sed` over imports and the few fully qualified names) |
| `Dsverify/{Code,GeneratedProof}/github_com/mit_pdos/**/durable` (bodied `durable`), `Dsverify/{Proof,Spec}/…/durable` (18 files: 13 copies of `WalTester/`'s by `etc/copy-part.py`, `Init.lean` gen-init's) | `Hraft/…`: the copy-part entry's target root `Dsverify` → `Hraft` (`etc/copy-part.py:313`); the bodied `durable` is a genuine variant of the main tree's trusted one (rule 4), as `KvRaft/`'s copy |
| `Dsverify/Proof/github_com/hashicorp/raft/ChanLemmas.lean` (`bag_nonblocking_recv_au`, a copy of paxos's) | a common home (§6) |
| `etc/tcb-collections/dsv-hraft.txt` | renamed `hraft.txt`, roots `^Hraft/Proof/github_com/hashicorp/`; comment names the theorems, no `_kit` |
| `hraft-antithesis.txt`, `hraft-antithesis-nocrash.txt`, `hraft-antithesis-check.txt` | kept (names), roots `^Hraft/…`; `hraft-antithesis.txt`'s and the statement header's names agree (the header cites `hraft-antithesis.txt` for the closed theorem, whose collection is `-nocrash`: fixed in the header) |
| `etc/tier-linking.txt` (15 hraft lines) | module names `Dsverify.` → `Hraft.` |
| `lakefile.toml` | a `lean_lib` `Hraft` (globs `Hraft.+`), in `defaultTargets`; `Dsverify`'s comment drops hraft |
| `etc/gates.sh` | `hraft-codec` path; the rpcgen inputs `examples/dsverify/hraft/examples/{hraftnet,antithesis}/rpc.toml` in the plain examples' list; the `rpc.toml` headers say so (not "kitgen runs it") |
| `etc/dsv/kitgen.py` | no hraft kit (it loads `etc/dsv/*.py`); its challenge export leaves `Hraft/` out as another example's proof (swiftpaxos's branch did this for `SwiftPaxos/`; hraft adds a line) |
| `etc/challenge-export.py:211` (a comment naming hraft's `Base`s) | unchanged (history) or reworded |
| `examples/.../antithesis/check/testdata/LeanDiff.lean` (imports `Dsverify.Proof…check.Tla.Check`; not built, run by `lean-diff.sh`) | import `Hraft.…` |
| Lean kit vocabulary: `Kit.lean`, `KitCodec.lean`, `KitCodecDefs.lean`, `KitProof.lean`, `KitQ.lean`, `KitRead.lean`; `HK`, `kitPs`, `kitSS`, `kitQ`, `kitAPI`, `kitFC`, `kitE`, `kitPre`, `kitTicket`, `kit_*` lemmas (≈ 270 files, mostly docstrings) | renamed by content, as vr's (`Kit.lean` → `ClientSpec.lean` or `Driver.lean`, `KitQ` → `ClientsQ`, `kitPs` → `hraftPs`, …), by one scripted identifier map; docstrings "the kit" → "the driver" / "hraftnet". Cosmetic: can be its own commit after the move, or a follow-up |
| `notes/dsv-hraft.md`, `notes/hraft-antithesis-plan.md` | stay as history; their headers point here. `etc/dsv/README.md` drops hraft from the kit list |

## 5. The Lean work and its size

**Step A, the move** (mechanical; one helper): `git mv Dsverify/{Code,GeneratedProof,Proof,Spec}/
github_com/{hashicorp,mit_pdos} Hraft/…`; `sed 's/\bDsverify\./Hraft./'` over the moved files and their
few outside importers (`LeanDiff.lean`, `etc/tier-linking.txt`, the generators); the Python of §4
(goose.py project and Part, gen-init entry, gen-driver-boottable entries, gen-link flags, the tools'
paths, copy-part target, lakefile, collections, gates); regenerate the translation (`etc/goose.py
--project hraft`: import lines only, plus §2.1's file order if taken), gen-init, the boot tables (`KitG`
→ `BootG`), the Links, `hraft-codec.py`. About 1,700 Lean files (≈ 360k lines) moved, ≈ 300 lines of
Python moved or edited. No proof changes. Risk: none of substance; the rebuild of the hraft tree on the
VM (the largest dsverify example: ≈ 1,000 proof files) is the cost.

**Step B, the statements** (small):

| piece | today | change | estimate |
|---|---|---|---|
| two statement files | 208 + 153 lines, defs in Proof | §3: defs moved in, binder and `_kit` specs out | ≈ 630 lines, mostly moved |
| `TopLevelDefs.lean` ×2, `TopLevelCrashDefs.lean` | 125 + 106 + 68 | deleted; 5 importers re-pointed | −300 |
| `hraftnet/TopLevelRobustness.lean` (proof) | 312, with the two `_kit` theorems | `_kit` theorems out (≈ 40 lines), `bvi` from `sem` (≈ 4 lines × 2) | −35 |
| `antithesis/TopLevelRobustness.lean` (proof) | 376 | `bvi` from `sem`; `kit` → `cluster` if Q6 | ≈ 10 changed |
| `TopLevelWitness.lean` ×2, `kitDeployment_wf` | 158 + 5 | deleted | −165 |
| Q1 = 256 clients (if chosen) | `regOf_bound` by distinct ids, `idsOk`'s `g.nc ≤ 8` (`KitQ.lean:194-215`), the `≤ 8` facts that feed it | bound the list by the committed puts' count: each client's operations ≤ `MaxOps` (remote's per-client operation budget, which `Orch` draws), so `|list| ≤ 8 · nc · 2^20 ≤ 2^62` for `nc ≤ 256`; or keep the ids' bound and make `outBound` `2^67` if the output bound allows | 150-400 lines, the only real proof work |
| Q2 drop `MinServers` (if chosen) | `antithesis/Defs.lean:40` `3 ≤ d.kit.ns` | conjunct removed; Go's check removed; `wp_WellFormed`'s proof (`antithesis/WellFormed.lean`) adjusted | 20-50 lines if nothing uses it |
| kit-vocabulary renames (§4) | | scripted | ≈ 270 files touched, no proof change |

Total: step A ≈ 0 proof lines (a move); step B ≈ 100 lines changed plus the deletions, or 250-550 with
Q1 = 256. Order: step A (after #68's in-flight branches land or with them rebased, Q8), then step B, then
the renames.

Gates for both steps: `etc/goose.py --check`, `etc/gen-init.py --check`, `etc/gen-driver-boottable.py
--check`, `etc/gen-link.py` (the four hraft Links regenerated and compared), `etc/dsv/tools/hraft-codec.py
--check` (moved), `etc/dsv/kitgen.py --check` (eight kits → seven, as vr's), `etc/copy-part.py --check`,
`etc/tier-check.py --check`, `etc/exit-check.py` (it reads the statement files now), `lake build Hraft
Dsverify`, the tcb collections `hraft.txt`, `hraft-antithesis*.txt` (axioms unchanged: Lean's three and
Net's interim `net.http.wp_initialize'`).

## 6. Who imports hraft's Lean, and what it shares

**Nothing outside hraft's tree imports it** (`git grep -E 'Dsverify\.(Proof|Spec|Code|GeneratedProof)
\.github_com\.(hashicorp|mit_pdos)'` outside those directories): only the unbuilt test fixture
`antithesis/check/testdata/LeanDiff.lean`. Its tooling is named in §4 (`gen-link.py`, the tools,
`tier-linking.txt`, `copy-part.py`, `kitgen.py`'s exports).

**What hraft imports from `Dsverify/` outside its own tree**: only `Dsverify.Proof.runtime.PkgInitDsv`
(four `InitLinked.lean`; §4: the part's own). Not `Dsverify/Proof/Bounds.lean` (hraft has its own
bounds), not `Dsverify/Proof/math/rand/*`, not swiftnet's `InitFirst` (it uses the main tree's
`Proof/runtime/PkgInitFirst`).

**Shared pieces and their homes**:

| piece | other users | home |
|---|---|---|
| the bridge `Net.robust_of_distProtoLisRBTT` (`Net/Statement/DistBridgeLis.lean`) and `robust_of_netFsBootT` (`Net/Statement/NetFsBridgeT.lean`) | gryff, swiftpaxos, epaxos, antithesis | already in `Net/` (the epaxos bridge was moved there); nothing to do |
| `bag_nonblocking_recv_au`: `Dsverify/Proof/github_com/hashicorp/raft/ChanLemmas.lean` (a copy of paxos's, with `£ 1`), `Paxos/Proof/github_com/xiang90/paxos/NetProof.lean:91` (with `£ 1`), `Proof/go_etcd_io/etcd/client/v3/WatchApiLemmas.lean:33` (without `£ 1`, stronger) | paxos, client/v3 | one main-tree module (`Proof/sync/chan/BagNonblocking.lean`, say) holding the stronger statement and the `£ 1` corollary; hraft and paxos import it and drop their copies (≈ 3 call sites); later Perennial's `Bag.lean` (`notes/perennial-changes.md` already proposes it) |
| the bodied `examples/lib/durable` (translation and 13 copied proof files) | `WalTester/` (the source), `KvRaft/`, `Dsverify/` (hraft's) | stays a `copy-part` copy in `Hraft/`: a genuine variant of the main tree's trusted `durable` (rule 4). The three parts could share one bodied-`durable` part once the main tree retires its trusted one (`WalTester/`'s note: "temporary") |
| `fsOf` (`TopLevelCrashDefs.lean:31`), also in `KvRaft/…/TopLevelDefs.lean:80` and kvraft_udp's | kvraft | could be one definition beside `NetFs.kvraftExts` (`GooseLang/Ext/NetFs/`); a follow-up, not needed for the conversion: each statement file can keep its one-line `abbrev` |
| `AddrOk`/`decimal` (`hraftnet/deployment.go:70`, `:100`, with their specs and proofs) | copied by etcd/dist (the original), kvraft, vr, paxos: each driver's own Go function and its own proof | unchanged (each is its package's function); a shared Go package for the deployment checks would remove the copies across examples (a cross-example follow-up) |
| `Proof/SliceLit.lean`, `Proof/runtime/PkgInitFirst.lean`, `strconv`, Net's remote, `net`, `net/rpc`, `net/http` | many | already common homes |

## 7. Open questions for Upamanyu (and the lead)

- **Q1. The client bound.** `MaxClients = 8` is the proof's list bound (§1), and the header calls it the
  code's. The code's bound is 256 (`opID`'s top byte). (a) Keep 8 and say in the header that it is the
  proof's (no proof work); (b) raise to 256, the code's, with the list bound proved from the operation
  budget (150-400 lines, §5). Recommended: (b), as #76's rule ("bounds are the code's where it has
  them"), unless the extra proof is not worth it now, then (a) with the header corrected.
- **Q2. `MinServers = 3`** (antithesis): the model's scope, not the code's, and not used by the proof as
  far as `git grep` shows. (a) Keep (the theorem covers what Antithesis's model covers); (b) drop, so
  the theorem also covers 1 and 2 servers (every stream still accepted by the checker; that such a stream
  is a `HashicorpRaft` behaviour is outside Antithesis's claim). Recommended: (b) if the proof indeed
  does not use it, by #76's "as permissive as possible".
- **Q3. `hraft_robust`'s premise** (every server's `/var/lib/hraft` an empty root of its file system):
  the round's "no statement premise of any kind". It is an assumption on the machines' initial state,
  as kvraft's (`kvraft_robust`), not an unproved assumption about code. Options: (a) keep it, the
  environment's initial state, stated in the header (as today); (b) move it into the program: the data
  directory a field of the deployment, and `ServerR` on its first start (no marker file) creating it if
  absent and removing what is in it, so the premise reduces to whatever the file extension needs for
  `MkdirAll` to succeed (a driver change and proof work in `rserver`, est. 300-600 lines; still a
  premise if the file system may lack a writable root); (c) fold it into the file extension's
  initial state (`extsInitLocal`), which would change what `Robust` means for every NetFs theorem.
  Recommended: (a), stated as the one exception, with kvraft's.
- **Q4. The `_kit` corollaries and the witnesses**: deleted, as the round decided (no corollary at the
  old deployment; no `TopLevelWitness.lean`). They were approved statements (zeldovich, 2026-11-28),
  so their removal goes in the packet.
- **Q5. A challenge export of hraft** (kitgen's `KITGEN` has `prompt`, `proof_roots`): vr's options (a)
  none, (b) a kit file holding only the export's keys, (c) the export taking a plain example, (d) export
  from a commit before the change. zeldovich-coordinator decides.
- **Q6. `antithesis.Deployment.Kit`**: rename the Go field and the Lean `kit` to `Cluster`/`cluster`
  (kit vocabulary in a statement), or keep it.
- **Q7. Programs inline in `machines`** (vr's form after review) or named `orchProg`/… in the statement
  file (today's)? Both are `rfl`-equal.
- **Q8. Timing against #68** (lead/coordinator): step A moves every file #68 edits; land it between #68's
  branches, or give #68's open branches the same `sed` and `git mv`.

## 8. Phase 2 (2026-12-01, helper h52 of #76's lead)

Decisions (#76 7327862329, coordinator-E for Upamanyu): Q1 256 clients with the list bound proved from
the operation budget; Q2 drop `MinServers` if unused; Q3 the empty file system kept, written plainly in
`hraft_robust.spec` as the servers' initial state (no intermediate definition, no change to
`Robust`/`extsInitLocal`, no driver change); Q4 `_kit` corollaries and witnesses deleted; Q5 the plain
exporter, `etc/challenges/hraft.toml` later; Q6 `Kit` -> `Cluster`; Q7 programs inline in `machines`.

**Step A (the part `Hraft/`).** `git mv` of `Dsverify/{Code,GeneratedProof,Proof,Spec}/github_com/
{hashicorp,mit_pdos}` (1,706 files) and `Dsverify.` -> `Hraft.` in them; etc/goose.py project `hraft`
(the kit's `GOOSE`) and the durable project's part `Hraft`; gen-init `PLAIN_PARTS` entry `hraft`
(`hraft_special`, the kit file's configuration moved as is); gen-driver-boottable entries `hraft`,
`hraft-rserver` (kitgen's two boot tables; `KitG` -> `BootG`, `kitG_*` -> `bootG_*`; the generator's
tables take `[package_sem : Assumptions]`); copy-part's part `Hraft`; the tools moved to `etc/`
(`hraft-codec.py`, `hraft-link.py`, `hraftnet-link.py` = old `hraft-kit-link.py`, `gen-link.py
--hraftnet` = old `--hraft-kit`, `hraft-ant-link.py`); collections `hraft.txt` (was `dsv-hraft.txt`),
`hraft-antithesis*.txt` re-rooted; tier-linking; gates (codec tool path, the two `rpc.toml` codecs
checked as the plain examples'); lakefile `lean_lib Hraft` in `defaultTargets`; `etc/dsv/hraft.py`
deleted (kitgen: six kits). The translation regenerated identical but for its root.

**Step B.** Go: `kit.go` -> `hraftnet.go`, `kit_test.go` -> `hraftnet_test.go`, `kit_gen.go` ->
`consts.go` (hand-written now), `KitDeployment()` -> `ExampleDeployment()`, `antithesis.Deployment.Kit`
-> `Cluster`, "the kit" -> "the driver" in comments, `MaxClients` 8 -> 256 (tests: `runMaxClients = 8`
for the in-process runs, `wideDeployment`'s clients at `10.2.(c/250).(c%250+1)`). Lean: the statement
files hold their definitions (hraftnet: `Deployment`, `deploymentLit`, `machines`, the bounds,
`crashServers`, `stableMachines`; antithesis: `Deployment` with `cluster`, `deploymentLit`, `machines`),
programs inline; the proof-side names (`orchProg`, ..., `rserverProg`, `fsOf`, `hraftDataDir`) in
`hraftnet/Machines.lean` and `antithesis/Defs.lean` with `machines_eq`-style `rfl` lemmas;
`TopLevelDefs.lean` x2, `TopLevelCrashDefs.lean`, `TopLevelWitness.lean` x2, `kitDeployment(_wf)`,
`hraft_nocrash_robust_kit`, `hraft_robust_kit` deleted; `[go.BasicIntoValInj]` dropped from the three
statements (the instance comes from `go.Semantics`).

**Q1 (256 clients).** The list's bound counted ids `(c, s)` with `s < 2 ^ 56`, which needed `nc <= 8`.
Now every reserved id's count is below `2 ^ 22` (`idTok` carries it; `id_reserve` takes `m < 2 ^ 22`),
from the client's counter, which stays below its address's call budget (`client.lean`'s `sysTok`: `seq
<= m < N`); `client.spec`/`Client.spec`/antithesis `Client.spec` take `N < 2 ^ 22` (was `N + 1 <
2 ^ 56`; the budget is `orchBud = 3 * 2 ^ 20`), `Sys.op.spec` `seq + 1 < 2 ^ 22`. So `regOf_bound`:
`8 * 256 * 2 ^ 22 = 2 ^ 33` bytes at most, within `outBound`.

**Q2 (`MinServers`)**: the proof uses it: `SrvLawsLinked.lean` derives `2 <= srvs.length` from
`3 <= ns` for the AppendEntries/vote/pre-vote reports' laws (`TracerAe`, `TracerApply`, `RxRep`: `hn`).
So, by the decision's condition, `MinServers = 3` stays. Lowering it to 2 would need no proof change;
dropping it needs the one-server case of those laws proved. For the lead.

**Landing prep (2026-12-02, helper h69, branch `hraft-plain-m/2026-12-02`).** lean merged (the shared
lists, `PLAIN_PARTS`, `DRIVERS`, goose's projects, lakefile, tier-linking, gates' codec list, CLAUDE.md:
both sides kept; generated files regenerated). The workload's address check is the shared
`examples/lib/scw`'s (notes/scw.md): `hraftnet.WellFormed` and `antithesis.WellFormed` (the
collector's address) call `scw.AddrOk`; hraftnet's copy of `AddrOk`/`decimal` (byte-identical) and
its specs and proofs deleted; the two `WellFormed` proofs take `scw.AddrOk.spec`, linked to
`EtcdGrove.scw.wp_AddrOk` (`etc/hraftnet-link.py`'s `EXT`); `hraftnet/BootLinked` and
`antithesis/ProgsLinked` run scw's initializer. The kit-named proof identifiers are renamed (`HK` ->
`HCluster`, `kitQ`/`kitFC`/`kitSS`/... -> `clusterQ`/..., `*_of_kit` -> `*_of_cluster`, also in
`etc/hraft-codec.py`); the module names `Kit*.lean` stay. No statement text changed.

/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M0; branch `robust-scaffold/2026-12-09`, not for landing until coordinator-E, and Frans
through 03, have ruled on its texts).** The sealed member-disk interface (`notes/etcd-robust-plan.md` §2.5), as
statements: what theorem A's restatement (`ThmA.lean`) sees of a member's durable state, and nothing else.

The interface is a record of predicates (`MemberDiskI`), each at a generation `L`, over a member's ghost name `γm` and
its abstract durable state `ds : MemberDur` (`robust/Abs.lean`):
- `disk γm L ds`: the member's disk at rest in generation `L` (no server runs on it);
- `proto γm L ds`: the protocol side of the state (raft's durable state and vacancy at `ds`, the member's slice for a
  first start, the image facts for an image);
- `keep γm L`: what a running generation keeps for a crash (the components' crash invariants and tokens);
- `code γm L ds`: the boot program's side, which `NewServer` consumes.

Its laws (`MemberDiskI.Laws`), each a `Prop` the realization proves:
1. `first`: the first generation, from the start's share and the machine's file start resources;
2. `boot`: a booting generation turns its disk and protocol state into `code ∗ keep` (at a program step: the credits
   and `notCrashed`);
3. `crash`: a running generation's `keep` crosses a crash to a disk at rest in the next generation;
4. `newServer`: the one `NewServer` triple over `code` (stated in `NewServerFacade.lean`);
5. `restCrash`: a disk at rest crosses a crash (a crash before (2) ran). **Not in the plan's four** (found by the map of
   theorem A's proof, `logs/m0/thmA-map.md` F2: today's `hR` covers it with the generation slot's unbooted arm).

Deviation from the plan (F1): (2) consumes `proto` with `disk` (today the slot receives raft's state and vacancy at boot),
and (3)/(5) give both back.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberGen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.Abs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (MemberDur)

section iface
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The member-disk interface**: four predicates at a generation, over the member's ghost name and its abstract
durable state, and the built member's row. A realization is a value of this record with its `Laws`.

`builtO` (skeleton batch 3, L8, 2026-12-11; I-F, I-R; `examples/etcd/dist/server/server.go` `MainLogger`: `NewServer`
then `s.Start()`, `etcdserver/server.go:531`): the row `NewServer` builds the member at, by generation `L`, abstract state
`ds`, server, request names, apply environment, logger, network names, member id, lease mode and lessor name
(`MemberDiskI.built`, `NewServerFacade.lean`), which (4) `newServer` gives and (6) `start` consumes. `none` (the default:
a realization that names no row, `I_slot`, `I_comp`) is the plain-mode row `memberBuiltLK true … (2^48-1) false …`; a
crash-aware first start names its own (`Skel.ImgR.IB`: the crash-aware row with the fresh keep's handover inputs at
`Start`). An `Option` rather than a default value, so that the record needs no instance the plain row's definition
takes. -/
structure MemberDiskI (GF : BundledGFunctors) where
  disk : GName → GooseLocalGS GF → MemberDur → IProp GF
  proto : GName → GooseLocalGS GF → MemberDur → IProp GF
  keep : GName → GooseLocalGS GF → IProp GF
  code : GName → GooseLocalGS GF → MemberDur → IProp GF
  builtO : Option (GName → GooseLocalGS GF → MemberDur → Loc → ReqNames → apply.AEnv GF → Loc → NetNames GF → w64 →
    lease.Mode → GName → IProp GF) := none

/-- The namespace of the generation slot (today's `memberCrash.memberGenN`), outside every law's mask. -/
abbrev memberRobustN : Namespace := nroot .@ "etcdMemberRobust"

variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **What a generation of member `id` starts from**, over the interface (in place of `memberGen`'s
`memberFirstL ∨ memberRestart`): the cluster's persistent facts, and the member's disk and protocol state at one
abstract state. One case. At the generation taken at the statement's Go context (`atCtx L`), as the laws are: a
`CrashBootWp` generation's own context is `lctx` only up to `atCtx`. -/
def memberGenR (I : MemberDiskI GF) (C : MemberCl) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩
  iprop(etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
    ∃ (γm : GName) (ds : MemberDur), I.disk γm (atCtx L) ds ∗ I.proto γm (atCtx L) ds)

/-- `memberPc`'s shape over the interface: the generation's start and its empty package state. -/
def memberPcR (I : MemberDiskI GF) (C : MemberCl) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩
  iprop(memberGenR I C L ∗ ownGoState ∅)

/-- **(2) boot**: at a program step of generation `L` (its later credits and `notCrashed`), the disk and protocol
state become the boot program's side and the run's keep. The mask leaves the generation slot's namespace out. Four
credits: today's restart slot takes four (`srvKeepRestart_alloc`), a first start's two; the run's six
(`wp_deploymentLit_lc`) also pay the slot's later and its booted arm's credit. (R3 ruling, 2026-12-09) With the
protobuf package's initialization (persistent; the program's, at the step): today's boot marshals the bootstrap log
(`bootMarshal_of_spec`), as `newServer.law` takes the run's start facts. (F7, 2026-12-09) And the member's start
facts (persistent, the generation slot's `memberGenR` and the run's `memberDistFacts`): the cluster's facts at `C` and
the node's boot fact at `id`, which today's boot (`memberGen`) and keep (`memberClusterFacts`, `memberSlotIds`) hold and
an image's disk does not. -/
abbrev MemberDiskI.boot.law (I : MemberDiskI GF) (C : MemberCl) (id : w64) : Prop :=
  ∀ (L : GooseLocalGS GF) (γm : GName) (ds : MemberDur),
    letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      I.disk γm L ds -∗ I.proto γm L ds -∗ £ 4 -∗ notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ I.code γm L ds ∗ I.keep γm L)

section crash
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

/-- **(F10, #92 2026-12-09) The crash law's later credits**: the adequacy's crash step gives one (`CrashBootWpGT`), and
theorem A''s proof deposits four more in the generation slot's booted arm at the `NewServer` step, from the deployment
literal's pure steps (`wp_deploymentLit_lc10`); the components' crash needs five (the data handles' three,
`dataBody_crash`; raft's durable invariant's one, `rnDurK_crash.law`; the member invariant's one). -/
abbrev crashCredits : Nat := 5

/-- (F10) The supply's guard: the deployment literal's ten credits (`wp_deploymentLit_lc10`, proved for every
deployment) cover the boot's five (one strips `memberGen`'s later, four for (2) `boot`) and the slot's deposit
`crashCredits`. A change to the demand is the one edit above; this fails until the literal's supply follows. -/
theorem crashCredits_supply : 5 + crashCredits = 10 := rfl

/-- **(3) crash**: a running generation's keep, a later credit, its `crashed`, the file extension's crash rest at
the crash premise `Q`, the issue record's crash start and the next generation's file invariant give the member's disk
at rest in the next generation, at some abstract state, with its protocol state, at some ghost name (`γm'`: today's
slot boots every generation with a fresh registry, which its crash law does not relate to the next generation's
image's, `SlotRealize.lean`).

**Why `∃ γm' ds'` unconstrained is sound** (M0 condition C1). Nothing above the facade reads `ds'`: theorem A'
(`ThmA.lean`) only carries `disk ∗ proto` to the next generation's (2) `boot`, and what constrains the state is the
protocol state `proto` must hand over. It holds the member's exclusive `raftState γ.cl id S` (`RaftState.init` at
`.fresh`, the image's `w.S` at `.image w`; `SlotRealize.lean`), and a crash law gets that fragment only from the keep it
consumes. Raft's ghost state gives no way to forge a second one or to move one back:
- `raftState` holds the id's durable shares (`durShares … ½`, its vote/acknowledgement/campaign authorities) whose
  other half is in the id's slot invariant (`slotBody`), so two fragments of one id are contradictory: raft's law
  `raftState_excl` (`Proof/go_etcd_io/raft/v3/RaftStateExcl.lean`, importable; and `raftState_excl_top` at `⊤`);
  hence `proto` at `.fresh` (`raftState … init`) and any other fragment of the id are contradictory;
- a member whose `S` moved past `init` cannot come back `.fresh`: raft's API mints a `raftState` only at the
  allocations (`cluster_alloc*`, `joinAuth_join`, once per id), and its steps move `S` forward (`readyEnter*`,
  `readyCrashEnter`), so a crash law can present `raftState … init` only by forging one, which the sealing of
  `raftState` (`InvNode.lean`, `@[no_expose]`) rules out (a sealing argument, approved by coordinator-E 2026-12-09; as
  a theorem it would need a persistent lower bound on `raftState`, not stated).
No other cluster guarantee needs more in `proto`: raft's safety rests on `raftState` (the votes and acknowledgements a
restart must not forget) and `nodeVacant` (one running node per id), both in `proto`; the KV image's agreement with the
cluster is persistent (`memberRestartFacts`' `kvInv`, `srvRLogLb`, the pure `imageRestAt`), which need no exclusive
resource; the snapshot map and the registry are member-local (the snapshot map at an image stays in the disk, inside
`snapDirKeep`'s invariant). -/
abbrev MemberDiskI.crash.law (I : MemberDiskI GF) (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Fs.Hist) (γm : GName),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC GF := ⟨G, L⟩;
    (⊢ I.keep γm L -∗ £ crashCredits -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), I.disk γm' L' ds' ∗ I.proto γm' L' ds')

/-- **(5) restCrash**: a disk at rest (no server ran on it in generation `L`) crosses a crash, as (3) does. Its disk
and protocol state come under a later, at some ghost name and state: the generation slot holds them from the
generation's start, when no credit is available to strip its later (the run's credits come at a program step,
`wp_deploymentLit_lc`), so the crash handler's one credit is the law's (today's pre-boot case, `memberKeepP`'s
`▷ memberGen`). With the cluster's facts outside the later (`memberGenR`'s, persistent): the slot's crash law
(`memberGenS_crash_law_holds`) takes them unlatered, and they are not timeless (invariants), so the one credit could not
strip them as well (`SlotRealize.lean`). -/
abbrev MemberDiskI.restCrash.law (I : MemberDiskI GF) (C : MemberCl) (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Fs.Hist),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC GF := ⟨G, L⟩;
    (⊢ etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      ▷ (∃ (γm : GName) (ds : MemberDur), I.disk γm (atCtx L) ds ∗ I.proto γm (atCtx L) ds) -∗ £ 1 -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm : GName) (ds' : MemberDur), I.disk γm L' ds' ∗ I.proto γm L' ds')

end crash

end iface

end Robust
end etcd_dist
end EtcdGrove
end Perennial

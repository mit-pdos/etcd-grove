/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4-C; branch `robust-m4-laws/2026-12-09`, not for landing).** The member-disk facade's laws
(2) `boot` and (4) `newServer` at `ds = .image w`, over the two components (the WAL store and the data store), as
lemmas that plug into the component realization of `MemberDiskI` (`I_comp`, written by the scaffold's lead: this file
defines no realization record).

The pieces (`ImgPieces`), at a generation `L` (taken at `atCtx L` by the instantiation, as the facade's laws are), a
member ghost name `γm` and the abstract image `w : DiskImage`:
- at rest (the image arm of `disk`, `diskImageR`): the WAL store's closed form `walI` (to be `walRepC a (made md H |H|)` at
  some component-internal `md`, `H.getLast? = some w.σ`: M4-A; C2: the metadata is component state), the data store's born idle form `dataI` (to be `dataIdleBorn L' c cl
  (some w.D)` with `dataCarry … true`, the received images component state (C2): M4-B), and the member-level image rows `rows`
  (persistent coupling facts that stay at the member: `srvRLogLb`, the image's `imageRestAt`/`mvccImage`, `srvCIPair`,
  `confAt`/`confRowW`, `wal.crashImageR γ.cl w.S w.σ`, `bkTermRow`, `snapRowB2`-like rows, `memberRestartFacts`:
  n2os's (c), what stays member-level). The protocol side `protoI` is the facade's `proto (.image w)` (R1-slot ruling (a)).
- in a running generation: the stores' keeps `walK`/`dataK` (their crash invariants and tokens) and the member's
  `memK` (what the generation's crash law needs beyond the stores: the cluster's and member's facts, the crash token of
  the member-level state), whose `∗` is `keepImageR`;
- the boot program's side (`codeImageR`): the WAL store's client half at the image `walC`, the data store's `dataC`,
  the member's `memC` (raft's durable state and vacancy, the request ids, the KV member, `srvRaftLogInv`, as today's
  `slotCode` minus the custody row).

The hypotheses (`…law : Prop`, in the shape the siblings are asked to prove):
- `walBootImg.law` (M4-A): the WAL's closed form at a generation's start, with a credit and `notCrashed`, allocates the
  store: `walK ∗ walC`.
- `dataBootImg.law` (M4-B): the same for the data store.
- `memBootImg.law` (member-level, the realization's): the image rows, the protocol state and the boot premises give
  `memK ∗ memC` (today's `memberRestartFacts_alloc`, `srvCrashImage_splitK`'s member rows, `idKeyFact_pfxOk`).
- `newServerImg.law` (the `NewServer` step at an image over the components, `hNSC`'s remainder; see NOTES map).

Proved: `restart_boot` ((2) at `.image w`) and `restart_newServer` ((4) at `.image w`) over these. No `sorry` here.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (MemberDur DiskImage)

section pieces
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The image arm's pieces** over the two components (see the header). -/
structure ImgPieces (GF : BundledGFunctors) where
  /-- the WAL store's closed form at the image (M4-A: `∃ md H, walRepC a (made md H |H|)`, `H.getLast? = some w.σ`) -/
  walI : GName → GooseLocalGS GF → DiskImage → IProp GF
  /-- the data store's born idle form at the image (M4-B: `dataIdleBorn … (some w.D)` and `dataCarry … true`) -/
  dataI : GName → GooseLocalGS GF → DiskImage → IProp GF
  /-- the member-level image rows (persistent coupling facts) -/
  rows : GName → GooseLocalGS GF → DiskImage → IProp GF
  /-- the protocol state at the image (the realization's `proto (.image w)`: `raftState … w.S`, the vacancy, the
  registry; R1-slot (a)) -/
  protoI : GName → GooseLocalGS GF → DiskImage → IProp GF
  /-- the stores' and the member's keeps in a running generation -/
  walK : GName → GooseLocalGS GF → IProp GF
  dataK : GName → GooseLocalGS GF → IProp GF
  memK : GName → GooseLocalGS GF → IProp GF
  /-- the boot program's side: the stores' client halves at the image, the member's rows `NewServer` consumes -/
  walC : GName → GooseLocalGS GF → DiskImage → IProp GF
  dataC : GName → GooseLocalGS GF → DiskImage → IProp GF
  memC : GName → GooseLocalGS GF → DiskImage → IProp GF

/-- **The image arm of `disk`**: the WAL's closed form, the data's born idle form, the member's image rows. -/
def diskImageR (P : ImgPieces GF) (γm : GName) (L : GooseLocalGS GF) (w : DiskImage) : IProp GF :=
  iprop(P.walI γm L w ∗ P.dataI γm L w ∗ P.rows γm L w)

/-- **The keep at an image's generation**: the two stores' keeps and the member's. -/
def keepImageR (P : ImgPieces GF) (γm : GName) (L : GooseLocalGS GF) : IProp GF :=
  iprop(P.walK γm L ∗ P.dataK γm L ∗ P.memK γm L)

/-- **The image arm of `code`**: the stores' client halves and the member's rows. -/
def codeImageR (P : ImgPieces GF) (γm : GName) (L : GooseLocalGS GF) (w : DiskImage) : IProp GF :=
  iprop(P.walC γm L w ∗ P.dataC γm L w ∗ P.memC γm L w)

/-- **(M4-A) The WAL store's allocation at an image's boot**: its closed form, a credit and `notCrashed` give the
store's keep (its crash invariant `walStore walStoreN γw (walRep h) tok` and token) and the client's half at the image
(`ghostVar γw ½ (made md H |H|)` with the handle's names). Mask: inside `⊤ \ memberRobustN`. -/
abbrev walBootImg.law (P : ImgPieces GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (γm : GName) (w : DiskImage),
    letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩;
    (⊢ P.walI γm L w -∗ £ 1 -∗ notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ P.walK γm L ∗ P.walC γm L w)

/-- **(M4-B) The data store's allocation at an image's boot**: its born idle form (`dataIdleBorn` at `some w.D`,
`dataCarry … true`), a credit and `notCrashed` give `isDataStore c cl g γt ∗ token γt` (the keep) and the
client's side at `run false` (the closed backend at `w.D`, the payload's half). -/
abbrev dataBootImg.law (P : ImgPieces GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (γm : GName) (w : DiskImage),
    letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩;
    (⊢ P.dataI γm L w -∗ £ 1 -∗ notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ P.dataK γm L ∗ P.dataC γm L w)

/-- **(member-level) The member's boot at an image**: the image rows, the protocol state (`protoI`),
the boot premises (`(2)`'s: the protobuf package's initialization, the cluster's facts, the node's boot fact) and two
credits give the member's keep and its code rows (today: `memberRestartFacts_alloc`, the member rows of
`srvCrashImage_splitK`, `idKeyFact_pfxOk` for `memberSlotIds`, the request ids and KV member). -/
abbrev memBootImg.law [sem : go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (P : ImgPieces GF) (C : MemberCl) (id : w64) : Prop :=
  ∀ (L : GooseLocalGS GF) (γm : GName) (w : DiskImage),
    letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      P.rows γm L w -∗ P.protoI γm L w -∗ £ 2 ={⊤ \ ↑memberRobustN}=∗
      P.memK γm L ∗ P.memC γm L w)

end pieces

/-! ## (2) `boot` at `.image w` -/

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **(2) `boot` at `.image w`**, `boot.law`'s image case over the pieces: the four credits split one to the WAL
store, one to the data store, two to the member; `notCrashed` lent to each store's allocation. -/
theorem restart_boot (P : ImgPieces GF) (C : MemberCl) (id : w64)
    (hW : walBootImg.law P) (hD : dataBootImg.law P) (hM : memBootImg.law P C id) :
    ∀ (L : GooseLocalGS GF) (γm : GName) (w : DiskImage),
      letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩;
      (⊢ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto -∗
        etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
        nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
        diskImageR P γm L w -∗ P.protoI γm L w -∗ £ 4 -∗ notCrashed (hC := L.goose_crashGS)
        ={⊤ \ ↑memberRobustN}=∗
        notCrashed (hC := L.goose_crashGS) ∗ codeImageR P γm L w ∗ keepImageR P γm L) := by
  intro L γm w
  letI hG : HeapGS .hasLC GF := ⟨G, atCtx L⟩
  iintro #Hpp #Hcf #Hnb Hd Hp Hlc4 Hnc
  iunfold diskImageR at Hd
  icases Hd with ⟨Hwi, Hdi, Hrows⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ Hlc4 with ⟨Hl1, Hl3⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hl3 with ⟨Hl1', Hl2⟩
  imod (hW L γm w) $$ Hwi Hl1 Hnc with ⟨Hnc, HwK, HwC⟩
  imod (hD L γm w) $$ Hdi Hl1' Hnc with ⟨Hnc, HdK, HdC⟩
  imod (hM L γm w) $$ Hpp Hcf Hnb Hrows Hp Hl2 with ⟨HmK, HmC⟩
  imodintro
  iframe Hnc
  isplitl [HwC HdC HmC]
  · iunfold codeImageR
    iframe
  · iunfold keepImageR
    iframe

end boot

/-! ## (4) `newServer` at `.image w` -/

section ns

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **`NewServer`'s step at an image over the components** (the remainder of today's `hNSC` arm, M4's (4)): from the
run's start facts (`newServer.law`'s) and the three code pieces, `MainLogger.nsStepC` at keep mode `true`. Its proof
is today's `member_crash_boot` restart arm past the slot's closing (`MemberCrashBoot.lean:845-1180`: `lessorSlot_allocH`,
`auth.namesFresh_alloc`, `envOk_intro`, `cfgOk_intro`, `crashLawFacts_dist`, `memberNet_intro`, the post into
`memberBuiltLK true`) with `NewServer`'s case at a component custody in place of `hNSC`, whose `bootstrap` call goes
through `bootRestart` (the restart branch over M4-A's `bootstrapWALFromSnapshot` and M4-B's open, a premise so that
the law's provers state it once). NOTES.md's map lists each step. -/
abbrev newServerImg.law (P : ImgPieces etcdDistGF) (bootRestart : Prop) (c : ClusterNames) (d : Deployment)
    (boot : List LogEntry) (i : Nat) : Prop :=
  bootRestart →
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (w : DiskImage)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      P.walC γm L w -∗ P.dataC γm L w -∗ P.memC γm L w -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) .none (c.view false))

/-- **(4) `newServer` at `.image w`**, `newServer.law`'s image case over the pieces: `code`'s image arm split into its
three pieces, then `newServerImg.law` at the restart branch `bootRestart`. -/
theorem restart_newServer (P : ImgPieces etcdDistGF) (bootRestart : Prop) (c : ClusterNames) (d : Deployment)
    (boot : List LogEntry) (i : Nat) (hBR : bootRestart) (hNS : newServerImg.law P bootRestart c d boot i) :
    ∀ (L : GooseLocalGS etcdDistGF) (γm : GName) (w : DiskImage)
      (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
      L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      EtcdVerifyOff (GF := etcdDistGF) →
      (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
        zapLoggerOk lg -∗ configRepr cv d i -∗
        memberDistFacts c d boot i -∗
        etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
          (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
        codeImageR P γm L w -∗
        server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
          (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) .none (c.view false)) := by
  intro L γm w cv lg hL hT hV
  iintro #Hpi #Hlg #Hcv #Hdf #Hcf Hc
  iunfold codeImageR at Hc
  icases Hc with ⟨Hw, Hd, Hm⟩
  iapply (hNS hBR L γm w cv lg hL hT hV) $$ Hpi Hlg Hcv Hdf Hcf Hw Hd Hm

end ns

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end

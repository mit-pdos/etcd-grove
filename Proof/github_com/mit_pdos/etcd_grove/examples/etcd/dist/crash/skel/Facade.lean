/- Lean-first (no Rocq counterpart).

**The member-disk interface realized over the developer's invariants at a first start: `I_dev`** (skeleton K2-boot,
etcd-grove-d4 hSC, 2026-12-11; design `notes/crash-dev/design.md` §2, §3, §7 "Realization"). Milestone 1 is boot-only
(`server.MainBootOnly`: `NewServer` and return, no `Save`), so every generation is unborn:
`disk γm L (.image _) := False`; at `.fresh` the disk is the two stores at rest at abstract states `w`, `d` with I-F
(`SkelK.armU`) at a committed-log lower bound, and the member's kept rows.

* `disk γm L .fresh`: the WAL directory at rest at `w` (`walRest`, I-W), the data directory at rest at `d`
  (`dataRest`, I-B), `Clb C` with ⌜`K.armU C w d`⌝ (I-F), the kept rows (`rows`: the member's directories and its raft
  bootstrap facts, fixed per member, `server/config/config.go:300-352`);
* `proto γm L .fresh`: `compProtoF` (I-R: raft's initial durable state, the vacancy, the registry at `γm`);
* `keep γm L`: the cluster's facts, the member invariant `memberInvU` with its crash token, the stores' crash parts
  (`walInvU`, `dataInvU`), the rows;
* `code γm L .fresh`: the stores' handles, the member invariant, the boot thread's share `bootPreU`, the armed vacancy
  `nodeVacantA` (for `StartNode`), the registry, the rows. `keep` and `code` name the stores separately (both `∃`), as
  `I_comp` does; nothing above the facade reads the names.

Laws (1), (2), (3), (5) are proved here (`I_dev_first`, `I_dev_boot`, `I_dev_crash`, `I_dev_restCrash`) over the
hypotheses of `DevLaws` (K3 obligations, each an `abbrev … .law`); law (4), `NewServer`'s step, is a hypothesis
(`DevLaws.newServer`). `memberInvU`'s allocation (`memberInvU_allocU`) and crash (`memberInvU_crash`) are proved.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs MemberDur walAbsCrash)
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.etcd_dist.Robust (MemberDiskI memberRobustN compProtoF memberPcRD memberPcR memberGenR)

/-! ## The member invariant's allocation and crash -/

section member
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **Allocating the member invariant at arm `U`** (I-F; `bootstrap`'s start, `bootstrap.go:52`): the member's halves of
the two abstract states, the committed-log lower bound, the empty receipts' authority and raft's part, at an I-F state. -/
theorem memberInvU_allocU (K : SkelK GF) (RH WH : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName)
    (w : WalAbs) (d : DA) (Cl : List K.P.Ent) (h : K.armU Cl w d) (E : CoPset) :
    ⊢ walAbsU (GF := GF) γw (1 : Qp).half w -∗ dataAbsU γd qQ d -∗ K.Clb Cl -∗
      ghostMapAuth γa 1 (∅ : GMap Nat Unit) -∗ memberRaftU cl id ={E}=∗
      memberInvU K RH WH cl id γw γd γc γt γa := by
  iintro Hw Hd HC Ha Hr
  unfold memberInvU
  iapply inv_alloc
  inext
  ileft
  iexists w, d, Cl
  iframe Hw Hd HC Ha Hr
  ipureintro; exact h

/-- **The member invariant's crash** (I-F, I-B, I-S; design §2-§3): with the generation's `crashed`, the crash
handler's token `γt` and one later credit, the invariant gives up its body (arm `U`'s or arm `R`'s, its receipts
dropped) and is left at its crashed side. A second token is refuted (`token_exclusive`). -/
theorem memberInvU_crash (K : SkelK GF) (RH WH : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName) :
    ⊢ memberInvU K RH WH cl id γw γd γc γt γa -∗ token (GF := GF) γt -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) -∗ £ 1 ={⊤}=∗
      (∃ (w : WalAbs) (d : DA) (Cl : List K.P.Ent), walAbsU γw (1 : Qp).half w ∗ dataAbsU γd qQ d ∗ K.Clb Cl ∗
        ⌜K.armU Cl w d⌝ ∗ memberRaftU cl id) ∨
      (∃ (d : DA) (A : GMap Nat Unit) (Cl : List K.P.Ent), dataAbsU γd (1 : Qp).half d ∗ K.Clb Cl ∗
        ⌜Skel.Model.MOk Cl (K.αd d) A.domList⌝ ∗ WH ∗ (memberRaftU cl id ∨ RH)) := by
  iintro #Hmi Ht #Hcr Hlc
  unfold memberInvU
  imod inv_acc (show (↑memberUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hmi with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (⟨%w, %d, %Cl, Hw, Hd, HC, %hU, -, Hr⟩ | ⟨%d, %A, %Cl, Hd, -, -, HC, %hM, Hwh, -, Hr⟩ | ⟨-, Ht2⟩)
  · imod Hclose $$ [Ht] with -
    · inext; iright; iright; iframe Hcr Ht
    imodintro
    ileft
    iexists w, d, Cl
    iframe Hw Hd HC Hr
    ipureintro; exact hU
  · imod Hclose $$ [Ht] with -
    · inext; iright; iright; iframe Hcr Ht
    imodintro
    iright
    iexists d, A, Cl
    iframe Hd HC Hwh Hr
    ipureintro; exact hM
  · iexfalso; iapply token_exclusive $$ Ht Ht2

/-- **Raft's part of an unborn member through a crash** (I-R; raft's `nodeCrash`, `InvNodeRule.lean:964`): raft's
initial state stays, the arm's crash token gives the vacancy back. The cluster invariant is the cluster's facts'
(`srvRaftLogInv`'s `srvClusterOk`). -/
theorem memberRaftU_crash (C : MemberCl) (id : w64) :
    ⊢ etcdstart.clusterFacts (GF := GF) C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) -∗ memberRaftU C.γ.cl id ={⊤}=∗
      raftState C.γ.cl id RaftState.init ∗ nodeVacant C.γ.cl id := by
  iintro #Hcf #Hcr Hr
  ihave #Hcl : isCluster C.γ.cl srvClusterN $$ []
  · iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨#Hsrl, -⟩
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hok, -⟩
    iunfold srvClusterOk at Hok
    icases Hok with ⟨Hc, -⟩
    iexact Hc
  iunfold memberRaftU at Hr
  icases Hr with ⟨Hrs, %x, Htok⟩
  imod nodeCrash C.γ.cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Htok with Hvac
  imodintro
  iframe Hrs Hvac

end member

/-! ## The realization's parameters -/

/-- **What `I_dev` is built from** (K3 obligations; each field names its developer invariant):
* `K`: K1's model and the maps into it (`SkelK`; I-F, I-B, I-S, I-W);
* `W L`, `D L`: the WAL's and the data directory's store interfaces at generation `L` (`skel/Specs/BootOps.lean`;
  Tasks 1 and 2: I-W, I-F; I-B, I-F);
* `walRest L w`: the WAL directory at rest at abstract state `w` (I-W: `walRepU w` at `L`'s file resources, design §3;
  `wal.go:102-283`, `unsaved.go`);
* `dataRest L d`: the data directory at rest at `d` (I-B: `dataRepU d` at rest, `bootstrap.go:302-345`);
* `rows L`: the member's kept rows (the facade rows review: its directories are fixed functions of `cfg.DataDir`,
  `server/config/config.go:300-352`; its snapshot directory, `:309`; its raft bootstrap log, I-R, raft `bootstrap.go:77`);
* `RH L`: raft's state handed to raft's durable invariant at `StartNode` (I-R; `raft.go`/`node.go` `StartNode`). -/
structure DevP [GooseExts] [GooseSemantics] [GooseInterp] (GF : BundledGFunctors) where
  K : SkelK GF
  W : GooseLocalGS GF → WalUI GF
  D : GooseLocalGS GF → DataUI GF
  walRest : GooseLocalGS GF → WalAbs → IProp GF
  dataRest : GooseLocalGS GF → DA → IProp GF
  rows : GooseLocalGS GF → IProp GF
  RH : GooseLocalGS GF → IProp GF

/-- **The data directory a first start finds** (I-B; `bootstrap.go:302-345` on an empty data directory): no backend,
nothing pending, no received image, no rename. -/
def DA.fresh [GooseExts] : DA := ⟨.none, .none, ∅, .none⟩

/-- **What a crash does to the data directory at a boot stage's payload** (I-B, I-F; shape S2 at milestone 1: the store's
abstract state `d` is frozen at the open and the backend's payload is the boot stage, by the open's certificate,
`bootCert.law`; `tx.go:615-624`, `bootstrap.go:322-345`): the received images are kept, no rename is in flight
(`OpenSnapshotBackend` never runs at boot), and every backend the crash leaves is a boot stage (a commit of the payload)
or one the frozen state holds. -/
def dataCrashP [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) (d d' : DA) : Prop :=
  (K.αd d').snaps = (K.αd d).snaps ∧ (K.αd d').ren = .none ∧
    ∀ D, Skel.Model.durOut K.P (K.αd d') D → Skel.Model.bootStage K.P D ∨ Skel.Model.durOut K.P (K.αd d) D

/-! ## The realization -/

section real

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **The disk** (I-W, I-B, I-F; design §7 "Realization"): at `.fresh`, the two stores at rest at an I-F state at a
committed-log lower bound, and the kept rows; an image is impossible at milestone 1 (no `Save`). -/
def devDisk (P : DevP etcdDistGF) (γm : GName) (L : GooseLocalGS etcdDistGF) : MemberDur → IProp etcdDistGF
  | .fresh => iprop(∃ (w : WalAbs) (d : DA) (Cl : List P.K.P.Ent), P.walRest (atCtx L) w ∗
      P.dataRest (atCtx L) d ∗ P.K.Clb Cl ∗ ⌜P.K.armU Cl w d⌝ ∗ P.rows (atCtx L))
  | .image _ => iprop(False)

/-- **The protocol state** (I-R): `compProtoF` at `.fresh` (raft's initial durable state, the vacancy, the registry). -/
def devProto (C : MemberCl) (id : w64) (γm : GName) (L : GooseLocalGS etcdDistGF) : MemberDur → IProp etcdDistGF
  | .fresh => compProtoF (hG := ⟨G, atCtx L⟩) C id γm
  | .image _ => iprop(False)

/-- **The keep** (I-F, I-W, I-B, I-R): what the run keeps for a crash: the cluster's facts, the member invariant and its
crash token, the stores' crash parts, the rows. -/
def devKeep (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (γm : GName) (L : GooseLocalGS etcdDistGF) :
    IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen ∗
    ∃ γw γd γc γt γa : GName,
      memberInvU P.K (P.RH (atCtx L)) ((P.W (atCtx L)).walHandedU γw) C.γ.cl id γw γd γc γt γa ∗
      token (GF := etcdDistGF) γt ∗ (P.W (atCtx L)).walInvU γw ∗ (P.D (atCtx L)).dataInvU γd ∗ P.rows (atCtx L))

/-- **The boot program's side** (I-F, I-R; `bootstrap.go:52-158`, `newRaftNode` → `StartNode`): the stores' handles,
the member invariant, the boot thread's share at the data's state, the armed vacancy, the registry, the rows. -/
def devCode (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (γm : GName) (L : GooseLocalGS etcdDistGF) :
    MemberDur → IProp etcdDistGF
  | .fresh =>
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    iprop(∃ (γw γd γc γt γa : GName) (x : CrashNames) (d : DA),
      (P.W (atCtx L)).isWalStoreU γw ∗ (P.D (atCtx L)).isDataStoreU γd ∗
      memberInvU P.K (P.RH (atCtx L)) ((P.W (atCtx L)).walHandedU γw) C.γ.cl id γw γd γc γt γa ∗
      bootPreU γd γc d ∗ nodeVacantA C.γ.cl id x ∗ ghostMapAuth γm 1 (∅ : GMap Loc MemStorNamesRec) ∗
      P.rows (atCtx L))
  | .image _ => iprop(False)

/-- **The developer's realization of the member-disk interface** at member `id` of the cluster `C`. -/
abbrev I_dev (C : MemberCl) (id : w64) (P : DevP etcdDistGF) : MemberDiskI etcdDistGF where
  disk γm L ds := devDisk P γm L ds
  proto γm L ds := devProto C id γm L ds
  keep := devKeep C id P
  code := devCode C id P

end real

/-! ## The hypotheses (K3 obligations) -/

section hyps

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [G : GooseGlobalGS .hasLC etcdDistGF]

/-- (K3) The kept rows are persistent facts (the member's directories and raft bootstrap facts). -/
abbrev rows_persistent.law (P : DevP etcdDistGF) : Prop := ∀ L, Persistent (P.rows L)

/-- (K3, Tasks 1-2) **The stores' allocation at boot** (I-W, I-B; design §3 "the unborn representation"): the two
directories at rest give the stores (their invariants over the abstract states, the handles, the crash parts) and the
client's halves of the abstract states. -/
abbrev storesU_alloc.law (P : DevP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (d : DA),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ P.walRest (atCtx L) w -∗ P.dataRest (atCtx L) d ={⊤ \ ↑memberRobustN}=∗
      ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ (P.W (atCtx L)).isWalStoreU γw ∗ (P.W (atCtx L)).walInvU γw ∗
        dataAbsU γd (1 : Qp).half d ∗ (P.D (atCtx L)).isDataStoreU γd ∗ (P.D (atCtx L)).dataInvU γd)

/-- (K3, Tasks 1-2) **The disk's crash before the WAL's creation** (I-W, I-B; `diskU_crash.law`'s first conjunct pair):
the stores' crash parts with the member's halves (the WAL's at `w`, a share of the data's at `d`), the rows, four
later credits and the generation's crash resources give the next generation's directories at rest at `w'`, `d'`, one
conjunct per store: `walAbsCrash w w'` (the WAL's, `wal.go:1521-1533`) and `dataCrashP d d'` (the data's, S2). -/
abbrev diskU_crashU.law (P : DevP etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (w : WalAbs) (d : DA),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ (P.W (atCtx L)).walInvU γw -∗ (P.D (atCtx L)).dataInvU γd -∗ P.rows (atCtx L) -∗
      walAbsU γw (1 : Qp).half w -∗ dataAbsU γd q d -∗ £ 4 -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (w' : WalAbs) (d' : DA), ⌜walAbsCrash w w' ∧ dataCrashP P.K d d'⌝ ∗ P.walRest (atCtx L') w' ∗
        P.dataRest (atCtx L') d' ∗ P.rows (atCtx L'))

/-- (K3, Tasks 1-2) **The disk's crash after the WAL's creation** (I-W, I-B; `diskU_crash.law`'s second pair): as
`diskU_crashU.law`, with the WAL store's mark `walHandedU` in place of the WAL's half: the created WAL survives as
`made md [] 0` (milestone 1: no `Save`; `Create`'s commit after the parent's fsync, `wal.go:269-283`). -/
abbrev diskU_crashR.law (P : DevP etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (d : DA),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ (P.W (atCtx L)).walInvU γw -∗ (P.D (atCtx L)).dataInvU γd -∗ P.rows (atCtx L) -∗
      (P.W (atCtx L)).walHandedU γw -∗ dataAbsU γd q d -∗ £ 4 -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA), ⌜dataCrashP P.K d d'⌝ ∗
        P.walRest (atCtx L') (.made md [] 0) ∗ P.dataRest (atCtx L') d' ∗ P.rows (atCtx L'))

/-- (K3, Tasks 1-2) **The disk at rest through a crash** (I-W, I-B; a crash before the boot opened the stores): the
directories at rest and the rows give the next generation's, at crash successors. -/
abbrev restU_crash.law (P : DevP etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) : Prop :=
  ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (w : WalAbs) (d : DA),
    L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ P.walRest (atCtx L) w -∗ P.dataRest (atCtx L) d -∗ P.rows (atCtx L) -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (w' : WalAbs) (d' : DA), ⌜walAbsCrash w w' ∧ dataCrashP P.K d d'⌝ ∗ P.walRest (atCtx L') w' ∗
        P.dataRest (atCtx L') d' ∗ P.rows (atCtx L'))

/-- (K2-restart / K3) **Raft's handed state through a crash at milestone 1** (I-R; no `Save`, so raft's durable state is
still the initial one; `rnDurK_crash.law` with the node's crash token): the cluster's facts, `crashed` and the handover
give raft's initial state and the vacancy. -/
abbrev RH_crash.law (C : MemberCl) (id : w64) (P : DevP etcdDistGF) : Prop :=
  ∀ L : GooseLocalGS etcdDistGF,
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗ crashed (hC := L.goose_crashGS) -∗
      P.RH (atCtx L) ={⊤}=∗ raftState C.γ.cl id RaftState.init ∗ nodeVacant C.γ.cl id)

/-- (K1, through the maps) **I-F through a crash before the WAL's creation** (I-F; K1's `IF_crash` at S2's payload:
`IF`, `bootStage_img`, `walAbsCrashG` of an unborn WAL): arm `U`'s pure part carries to the crash successors. -/
abbrev IF_crashU.law [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) : Prop :=
  ∀ Cl w w' d d', K.armU Cl w d → walAbsCrash w w' → dataCrashP K d d' → K.armU Cl w' d'

/-- (K1, through the maps) **I-F after the WAL's creation, through a crash** (I-F, I-B; K1: `MOk`'s `DataOk`,
`bootStage_img`, `IF` at an unsaved WAL): arm `R`'s slice predicate gives I-F at the created WAL (`made md [] 0`)
beside the crash successor of the data. -/
abbrev IF_crashR.law [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) : Prop :=
  ∀ Cl (A : List Nat) d d' md, Skel.Model.MOk Cl (K.αd d) A → dataCrashP K d d' → K.armU Cl (.made md [] 0) d'

/-- (K1, through the maps) **I-F at a first start** (I-F; K1's `IF_empty`, with `αw none = none` and `αd` of the empty
directory empty): no WAL beside an empty data directory, at the empty committed log. -/
abbrev IF_first.law [GooseExts] {GF : BundledGFunctors} (K : SkelK GF) : Prop := K.armU [] .none DA.fresh

/-- (K3) **A first start's disk and protocol state from the start's share** (I-R, I-W, I-B;
`memberFirst_of_share.law`'s shape, `MemberCrashBoot.lean`, proved today for the slot as
`memberFirst_of_share_law_holds`: the cluster's facts, the address facts, raft's initial state and the vacancy; and the
stores' first representation on the machine's empty directories, `ServerStart`): the start's share of member `i` and
its machine's file start resources give them, with the empty committed log's lower bound. -/
abbrev firstU.law [sem : go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [π : NetProtoGS] (P : DevP etcdDistGF) (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) :
    Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ memberShareD c .none d (distPs d) (distCtxs d) boot i -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen ∗
      memberDistFacts c d boot i ∗ P.walRest (atCtx L) .none ∗ P.dataRest (atCtx L) DA.fresh ∗ P.rows (atCtx L) ∗
      P.K.Clb [] ∗ raftState (memberClD c d boot).γ.cl (memberIdD d i) RaftState.init ∗
      nodeVacant (memberClD c d boot).γ.cl (memberIdD d i))

end hyps

/-! ## The laws -/

section laws

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **(2) boot at `.fresh`** (I-F, I-R; `bootstrap.go:52`): the stores allocated from the directories at rest
(`storesU_alloc.law`), the data's half split into the member invariant's and the boot thread's quarters, the tokens and
the receipts' authority allocated, the vacancy armed (raft's `nodeVacant_arm`: the arm's vacancy to the code for
`StartNode`, its crash token to the member invariant), and the member invariant allocated at arm `U`
(`memberInvU_allocU`). -/
theorem I_dev_boot_fresh (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (hrows : rows_persistent.law P)
    (halloc : storesU_alloc.law P) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_dev C id P).disk γm L .fresh -∗ (I_dev C id P).proto γm L .fresh -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (I_dev C id P).code γm L .fresh ∗ (I_dev C id P).keep γm L) := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI := hrows (atCtx L)
  simp only [devDisk, devProto, devCode, devKeep]
  iintro #Hpp #Hcf #Hnb ⟨%w, %d, %Cl, Hw, Hd, HC, %hU, #Hrows⟩ Hp Hlc Hnc
  iunfold compProtoF at Hp
  icases Hp with ⟨Hrs, Hvac, Hreg⟩
  imod halloc L w d $$ Hw Hd with ⟨%γw, %γd, Hwa, Hws, Hwi, Hda, Hds, Hdi⟩
  icases (dataAbsU_half_quarters γd d).1 $$ Hda with ⟨Hd1, Hd2⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γc, Hc⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γt, Ht⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := Nat) (V := Unit)) with ⟨%γa, Ha⟩
  imod nodeVacant_arm C.γ.cl id (⊤ \ ↑memberRobustN) $$ Hvac with ⟨%x, HvA, Htok⟩
  imod memberInvU_allocU P.K (P.RH (atCtx L)) ((P.W (atCtx L)).walHandedU γw) C.γ.cl id γw γd γc γt γa w d Cl hU
      (⊤ \ ↑memberRobustN) $$ Hwa Hd1 HC Ha [Hrs Htok] with #Hmi
  · iunfold memberRaftU; iframe Hrs; iexists x; iexact Htok
  imodintro
  iframe Hnc
  isplitl [Hws Hds Hd2 Hc HvA Hreg]
  · iexists γw, γd, γc, γt, γa, x, d
    iframe Hws Hds Hmi HvA Hreg Hrows
    iunfold bootPreU; iframe Hd2 Hc
  · iframe Hcf
    iexists γw, γd, γc, γt, γa
    iframe Hmi Ht Hwi Hdi Hrows

/-- **(2) boot**, by the abstract state's case (an image's disk is `False` at milestone 1). -/
theorem I_dev_boot (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (hrows : rows_persistent.law P)
    (halloc : storesU_alloc.law P) : MemberDiskI.boot.law (I_dev C id P) C id := by
  intro L γm ds
  cases ds with
  | fresh => exact I_dev_boot_fresh C id P hrows halloc L γm
  | image w =>
    simp only [devDisk]
    iintro - - - Hf
    iexfalso; iexact Hf

/-- **(3) crash** (I-F, I-W, I-B, I-R; design §2-§3): the member invariant's crash (`memberInvU_crash`, one credit)
gives its body, and by its arm:
* arm `U` (before `Create`'s commit): the disk's crash with the WAL's half (`diskU_crashU.law`, four credits), I-F
  carried by `IF_crashU.law`; raft's part through `nodeCrash` (`memberRaftU_crash`);
* arm `R` (after it): the disk's crash with the WAL store's mark (`diskU_crashR.law`: the WAL survives created), I-F at
  the created WAL from the slice predicate (`IF_crashR.law`); raft's part, or its handover (`RH_crash.law`).
The next generation's disk is at `.fresh`, its protocol state `compProtoF` with a new registry. -/
theorem I_dev_crash_at (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (hrows : rows_persistent.law P)
    (hcU : diskU_crashU.law P etcdCQ) (hcR : diskU_crashR.law P etcdCQ) (hIU : IF_crashU.law P.K)
    (hIR : IF_crashR.law P.K) (hRH : RH_crash.law C id P)
    (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γm : GName)
    (hL : L.goose_go_local_context = lctx) (hL' : L'.goose_go_local_context = lctx) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ (I_dev C id P).keep γm L -∗ £ Robust.crashCredits -∗ crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm' : GName) (ds' : MemberDur), (I_dev C id P).disk γm' L' ds' ∗ (I_dev C id P).proto γm' L' ds') := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  haveI := hrows (atCtx L)
  simp only [devKeep]
  iintro ⟨#Hcf, %γw, %γd, %γc, %γt, %γa, #Hmi, Ht, Hwi, Hdi, #Hrows⟩ Hlc #Hcr Hrest Hid Hos
  icases (lc_split (n := 1) (m := 4)).1 $$ Hlc with ⟨Hl1, Hl4⟩
  imod memberInvU_crash (hG := ⟨G, atCtx L⟩) P.K _ _ C.γ.cl id γw γd γc γt γa $$ Hmi Ht Hcr Hl1
    with (⟨%w, %d, %Cl, Hw, Hd, HC, %hU, Hr⟩ | ⟨%d, %A, %Cl, Hd, HC, %hM, Hwh, Hr⟩)
  · imod hcU L L' V' γw γd qQ w d hL hL' $$ Hwi Hdi Hrows Hw Hd Hl4 Hcr Hrest Hid Hos
      with ⟨%w', %d', %hc, Hw', Hd', Hrows'⟩
    imod memberRaftU_crash (hG := ⟨G, atCtx L⟩) C id $$ Hcf Hcr Hr with ⟨Hrs, Hvac⟩
    imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := Loc) (V := MemStorNamesRec)) with ⟨%γm', Hreg⟩
    imodintro
    iexists γm', MemberDur.fresh
    simp only [devDisk, devProto]
    isplitl [Hw' Hd' HC Hrows']
    · iexists w', d', Cl
      iframe Hw' Hd' HC Hrows'
      ipureintro; exact hIU Cl w w' d d' hU hc.1 hc.2
    · iunfold compProtoF; iframe Hrs Hvac Hreg
  · imod hcR L L' V' γw γd (1 : Qp).half d hL hL' $$ Hwi Hdi Hrows Hwh Hd Hl4 Hcr Hrest Hid Hos
      with ⟨%md, %d', %hc, Hw', Hd', Hrows'⟩
    ihave Hraft : |={⊤}=> raftState C.γ.cl id RaftState.init ∗ nodeVacant C.γ.cl id $$ [Hr]
    · icases Hr with (Hr | Hr)
      · iapply memberRaftU_crash (hG := ⟨G, atCtx L⟩) C id $$ Hcf Hcr Hr
      · iapply hRH L $$ Hcf Hcr Hr
    imod Hraft with ⟨Hrs, Hvac⟩
    imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := Loc) (V := MemStorNamesRec)) with ⟨%γm', Hreg⟩
    imodintro
    iexists γm', MemberDur.fresh
    simp only [devDisk, devProto]
    isplitl [Hw' Hd' HC Hrows']
    · iexists (.made md [] 0), d', Cl
      iframe Hw' Hd' HC Hrows'
      ipureintro; exact hIR Cl A.domList d d' md hM hc
    · iunfold compProtoF; iframe Hrs Hvac Hreg

theorem I_dev_crash (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (hrows : rows_persistent.law P)
    (hcU : diskU_crashU.law P etcdCQ) (hcR : diskU_crashR.law P etcdCQ) (hIU : IF_crashU.law P.K)
    (hIR : IF_crashR.law P.K) (hRH : RH_crash.law C id P) :
    MemberDiskI.crash.law (I_dev C id P) etcdCQ := by
  intro L L' V' γm hL hL'
  exact I_dev_crash_at C id P hrows hcU hcR hIU hIR hRH L L' V' γm hL hL'

/-- **(5) restCrash** (I-W, I-B, I-F): the disk at rest under a later (one credit), at `.fresh` (an image's disk is
`False`): the directories at rest cross the crash (`restU_crash.law`), I-F carried (`IF_crashU.law`), the protocol
state unchanged at the same registry. -/
theorem I_dev_restCrash_at (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (hrows : rows_persistent.law P)
    (hrest : restU_crash.law P etcdCQ) (hIU : IF_crashU.law P.K)
    (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist)
    (hL : L.goose_go_local_context = lctx) (hL' : L'.goose_go_local_context = lctx) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      ▷ (∃ (γm : GName) (ds : MemberDur), (I_dev C id P).disk γm (atCtx L) ds ∗
        (I_dev C id P).proto γm (atCtx L) ds) -∗ £ 1 -∗
      crashed (hC := L.goose_crashGS) -∗
      Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
      Fs.osInv (L := L') ={⊤}=∗
      ∃ (γm : GName) (ds' : MemberDur), (I_dev C id P).disk γm L' ds' ∗ (I_dev C id P).proto γm L' ds') := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  haveI := hrows (atCtx L)
  iintro #Hcf Hb Hlc #Hcr Hrest Hid Hos
  imod lc_fupd_elim_later $$ Hlc Hb with ⟨%γm, %ds, Hd, Hp⟩
  cases ds with
  | image w =>
    simp only [devDisk]
    iexfalso; iexact Hd
  | fresh =>
    simp only [devDisk, devProto]
    icases Hd with ⟨%w, %d, %Cl, Hw, Hd, HC, %hU, #Hrows⟩
    imod hrest L L' V' w d hL hL' $$ Hw Hd Hrows Hcr Hrest Hid Hos with ⟨%w', %d', %hc, Hw', Hd', Hrows'⟩
    imodintro
    iexists γm, MemberDur.fresh
    isplitl [Hw' Hd' HC Hrows']
    · iexists w', d', Cl
      iframe Hw' Hd' HC Hrows'
      ipureintro; exact hIU Cl w w' d d' hU hc.1 hc.2
    · iunfold compProtoF at Hp
      iunfold compProtoF
      iexact Hp

theorem I_dev_restCrash (C : MemberCl) (id : w64) (P : DevP etcdDistGF) (hrows : rows_persistent.law P)
    (hrest : restU_crash.law P etcdCQ) (hIU : IF_crashU.law P.K) :
    MemberDiskI.restCrash.law (I_dev C id P) C etcdCQ := by
  intro L L' V' hL hL'
  exact I_dev_restCrash_at C id P hrows hrest hIU L L' V' hL hL'

/-- **(1) first** (I-F, I-R): the start's share gives the first generation (`firstU.law`): its disk at `.fresh` (no WAL,
the empty data directory, `IF_first.law`, at the empty committed log) and its protocol state with a new registry. -/
theorem I_dev_first (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (P : DevP etcdDistGF)
    (hrows : rows_persistent.law P) (hF : firstU.law P c d bl i) (hIF0 : IF_first.law P.K) :
    MemberDiskI.first.law (I_dev (memberClD c d bl) (memberIdD d i) P) c d bl i := by
  intro L m σ hL hm hS
  haveI := hrows (atCtx L)
  iintro Hsh Hfs Hgs
  imod hF L m σ hL hm hS $$ Hsh Hfs with ⟨#Hcf, #Hdf, Hw, Hd, #Hrows, HC, Hrs, Hvac⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := Loc) (V := MemStorNamesRec)) with ⟨%γm, Hreg⟩
  imodintro
  iunfold memberPcRD
  iunfold memberPcR
  iunfold memberGenR
  iframe Hdf Hgs Hcf
  iexists γm, MemberDur.fresh
  simp only [devDisk, devProto]
  isplitl [Hw Hd HC]
  · iexists .none, DA.fresh, []
    iframe Hw Hd HC Hrows
    ipureintro; exact hIF0
  · iunfold compProtoF; iframe Hrs Hvac Hreg

/-- **The hypotheses of `I_dev`'s laws** for member `i` (the K3 list's rows; each a `.law` above), with (4) `NewServer`'s
step as a hypothesis (Task 4: `NewServer`'s constructors over the stores, `newRaftNode`/`StartNode` from the armed
vacancy, `bootstrap`'s fresh walk over `BootFreshWalk`'s triples). -/
structure DevLaws (P : DevP etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : Prop where
  rows : rows_persistent.law P
  first : firstU.law P c d bl i
  ifFirst : IF_first.law P.K
  alloc : storesU_alloc.law P
  crashU : diskU_crashU.law P etcdCQ
  crashR : diskU_crashR.law P etcdCQ
  rest : restU_crash.law P etcdCQ
  ifCrashU : IF_crashU.law P.K
  ifCrashR : IF_crashR.law P.K
  rh : RH_crash.law (memberClD c d bl) (memberIdD d i) P
  newServer : MemberDiskI.newServer.law (I_dev (memberClD c d bl) (memberIdD d i) P) c d bl i

/-- **`I_dev` realizes the member-disk interface** for member `i`: (1), (2), (3), (5) proved, (4) the hypothesis. -/
theorem I_dev_laws (P : DevP etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (h : DevLaws P c d bl i) : MemberDiskI.Laws (I_dev (memberClD c d bl) (memberIdD d i) P) c d bl i where
  first := I_dev_first c d bl i P h.rows h.first h.ifFirst
  boot := I_dev_boot _ _ P h.rows h.alloc
  crash := I_dev_crash _ _ P h.rows h.crashU h.crashR h.ifCrashU h.ifCrashR h.rh
  restCrash := I_dev_restCrash _ _ P h.rows h.rest h.ifCrashU
  newServer := h.newServer

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial

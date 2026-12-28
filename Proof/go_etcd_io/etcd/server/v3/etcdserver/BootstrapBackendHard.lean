/- Lean-first (no Rocq counterpart).

**Self-contained `recoverSnapshot` and `bootstrapBackend(cfg, true)` for a torn/hard-stop first-start WAL
with an existing non-pre-`Create` backend (`bh` stage 1)** (I-W, I-B, I-F; 2026-12-13):

When `bootstrapBackend(cfg, true)` runs beside a torn/hard-stop blank WAL (`WalU.walHardU`, where
`wal.ValidSnapshotEntries` returns newest pair `(0, 0)` or errors) and `db` already exists at `D0` with
`metaIs D0 m0`:
* `ci.SetBackend` / `ci.ConsistentIndex` / `ci.UnsafeSave` never advance past `m0`, never write `raftTerm`,
  and never touch `key`, `sched`, `fin`, `leasePrimaryClaim`, or `mvcc.restBuckets`.
* No `ApplyNames`, `consInv`, `applyRetired`, `metaUnlocked.law`, or snapshot-recovery branch is needed:
  - `bhCiN` holds `ciIdx γci (W64 0) ∨ ciIdx γci m0.1`;
  - `bhHkcN` holds `∃ d, hkcOwn γB d ∗ ⌜hkMetaIs d m0⌝` (giving `hkcLaw` and locked `metaReadTx` directly);
  - `bhPinN` holds `(dghostVar γsw 1 false ∗ bFresh γB) ∨ (dghostVar γsw □ true ∗ token γonce ∗ bViewC ∗ fkCl ∗ rbOwn)`,
    refuting hooks before `OpenBackend` returns via `hook_bFresh_false` and pinning `obsInX` to `hardEqData`
    on every subsequent commit.

The same over a pre-image backend (W02 case 1, `bootstrapBackend.wp_proofHardPre`, at the end of the file).

Proof tier: proves `recoverSnapshot.wp_proofHard` (at either `beExist`), `bootstrapBackend.wp_proofHard` and
`bootstrapBackend.wp_proofHardPre` over their callees' specs. -/
module

public import Spec.errors.ErrOf
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackendPlain
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.ValidSnapshotEntriesTorn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.newestSnapshotEntry
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCallees
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__String
public import Spec.google_golang_org.protobuf.proto.CloneWalCs
public import Spec.google_golang_org.protobuf.proto.SizeSnapshot
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaViewBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFirstExistSelDefs
-- the guarded readers' private lemmas (`rtUR_heldG`, `rt_svRangePG`), for the pre-image boot below
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.NewConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.storage.NewBackendHooks
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.CreateMetaBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__BackendPath
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.Validate
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 600000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts]

/-- Namespaces for the private hard-WAL backend invariants (all pairwise disjoint and disjoint from
`ciN`, `bN`, `cmtN`, `etcdBackendDb`). -/
abbrev bhCiN : Namespace := nroot.@"bhCi"
abbrev bhPinN : Namespace := nroot.@"bhPin"
abbrev bhHkcN : Namespace := nroot.@"bhHkc"

theorem bhCiN_sub_ci : (↑bhCiN : CoPset) ⊆ ⊤ \ ↑ciN := by
  intro q hq
  refine LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => ?_⟩
  exact ndot_ne_disjoint nroot (by decide : ("bhCi" : String) ≠ "cindex") q ⟨hq, h⟩

theorem bhHkcN_sub_hkcMask : (↑bhHkcN : CoPset) ⊆ hkcMask := by
  intro q hq
  unfold hkcMask
  refine LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => ?_⟩, fun h => ?_⟩
  · exact ndot_ne_disjoint nroot (by decide : ("bhHkc" : String) ≠ "etcdBackendDb") q ⟨hq, h⟩
  · have hb : q ∈ (↑(nroot.@"backend") : CoPset) := nclose_subseteq (nroot.@"backend") "cmt" q h
    exact ndot_ne_disjoint nroot (by decide : ("bhHkc" : String) ≠ "backend") q ⟨hq, hb⟩

theorem bhPinN_sub_cmt (path : GoString) : (↑bhPinN : CoPset) ⊆ (⊤ \ ↑(dbNs path)) \ ↑cmtN := by
  intro q hq
  refine LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => ?_⟩, fun h => ?_⟩
  · have hd : q ∈ (↑(nroot.@"etcdBackendDb") : CoPset) := nclose_subseteq _ _ q h
    exact ndot_ne_disjoint nroot (by decide : ("bhPin" : String) ≠ "etcdBackendDb") q ⟨hq, hd⟩
  · have hb : q ∈ (↑(nroot.@"backend") : CoPset) := nclose_subseteq (nroot.@"backend") "cmt" q h
    exact ndot_ne_disjoint nroot (by decide : ("bhPin" : String) ≠ "backend") q ⟨hq, hb⟩

theorem bhHkcN_sub_ci : (↑bhHkcN : CoPset) ⊆ ⊤ \ ↑ciN := by
  intro q hq
  refine LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun h => ?_⟩
  exact ndot_ne_disjoint nroot (by decide : ("bhHkc" : String) ≠ "cindex") q ⟨hq, h⟩

/-- The six data-equality facts every commit during hard-WAL `bootstrapBackend(cfg, true)` preserves relative to the
opened existing database `D0` at `m0`. -/
def hardEqData (P : BParams) (D0 S : Data) (m0 : MetaCI) : Prop :=
  (∀ k, dget S mvcc.keyName k = dget D0 mvcc.keyName k) ∧
  fkVals S = fkVals D0 ∧
  rbData P S = rbData P D0 ∧
  metaIs S m0 ∧
  metaRaftTermOf S = metaRaftTermOf D0 ∧
  dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes =
    dget D0 go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes ∧
  -- (#102 item 11 stage 2, 2026-12-22) the backend's well-formed values, at the commit point (`obsInX`'s)
  (P.VK = true → backend.hvWfD P S)

end defs

section helpers
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [sch_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [st_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ci_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

private def hardPinInv (γB : BNames) (P : BParams) (D0 : Data) (γsw γonce : GName) : IProp GF :=
  inv bhPinN
    iprop((dghostVar γsw (DFrac.own 1) false ∗ bFresh γB) ∨
      (dghostVar γsw DFrac.discard true ∗ token γonce ∗
       ghostVar γB.view (1 : Qp).half (vData P (D0, ⟨∅, W64 0⟩)) ∗
       fkdOwn γB (fkVals D0) ∗ dlsOwn γB ∅ ∗ rbOwn γB (rbData P D0)))

private instance hardPinInv_persistent (γB : BNames) (P : BParams) (D0 : Data) (γsw γonce : GName) :
    Persistent (hardPinInv (GF := GF) γB P D0 γsw γonce) := by
  unfold hardPinInv; infer_instance

private def hardPk (γB : BNames) (P : BParams) (D0 : Data) (m0 : MetaCI) : IProp GF :=
  iprop((∃ S : Data, hkOwn γB (hkData P S) ∗
      ⌜metaIs S m0 ∧ metaRaftTermOf S = metaRaftTermOf D0 ∧
        dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes =
          dget D0 go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes⌝) ∗
    (∃ γsw γonce : GName, hardPinInv γB P D0 γsw γonce))

private def hardHk (γB : BNames) (P : BParams) (D0 : Data) : Data → IProp GF :=
  fun _ => iprop((∃ γsw γonce : GName, hardPinInv γB P D0 γsw γonce ∗ dghostVar γsw DFrac.discard true) ∗
    (∃ path : GoString, ⌜γB.db.ns = dbNs path⌝))

private instance hardHk_persistent (γB : BNames) (P : BParams) (D0 S : Data) :
    Persistent (hardHk (GF := GF) γB P D0 S) := by
  unfold hardHk; infer_instance

private def hardView (γB : BNames) (m0 : MetaCI) (m : MetaCI) : IProp GF :=
  iprop(⌜m = m0⌝ ∗ ∃ d : GMap (GoString × GoString) GoString, hkcOwn γB d ∗ ⌜hkMetaIs d m0⌝)

private def hardHkcInv (γB : BNames) (m0 : MetaCI) : IProp GF :=
  inv bhHkcN iprop(∃ d : GMap (GoString × GoString) GoString, hkcOwn γB d ∗ ⌜hkMetaIs d m0⌝)

private instance hardHkcInv_persistent (γB : BNames) (m0 : MetaCI) :
    Persistent (hardHkcInv (GF := GF) γB m0) := by
  unfold hardHkcInv; infer_instance

private theorem hardHkcLaw (γB : BNames) (P : BParams) (hP : ciKeys P) (D0 : Data) (m0 : MetaCI) :
    hardHkcInv (GF := GF) γB m0 ⊢ hkcLaw γB P iprop(True) (hardPk γB P D0 m0) := by
  iintro #Hinv
  iunfold hkcLaw
  iintro !> %C %S %X %R Hc Ho HR -
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold hardPk at HPk
  icases HPk with ⟨⟨%S', Hh', %hm'⟩, #Hp⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hmS : metaIs S m0 := metaIs_of_hkData hP heq.symm hm'.1
  have hkm : hkMetaIs (hkData P S) m0 := hkMetaIs_of_metaIs hP hmS
  iunfold hardHkcInv at Hinv
  imod inv_acc bhHkcN_sub_hkcMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with ⟨%d, Hd0, -⟩
  iunfold hkcOwn at Hc Hd0
  imod ghostVar_update_halves (hkData P S) γB.hkc _ _ $$ Hc Hd0 with ⟨Hc, Hd0⟩
  imod Hclose $$ [Hd0] with -
  · inext; iexists (hkData P S); iunfold hkcOwn; iframe Hd0; ipureintro; exact hkm
  imodintro
  iframe HR
  isplitl [Hc]; · iunfold hkcOwn; iexact Hc
  iunfold obsInX
  iframe HW Hv Hd Hr Hf
  isplitr [Hh]
  · iunfold hardPk
    iframe Hp
    iexists S'
    iunfold hkOwn
    iframe Hh'
    ipureintro; exact hm'
  · iunfold hkOwn; iexact Hh

private theorem hardView_open (γB : BNames) (m0 : MetaCI) :
    hardHkcInv (GF := GF) γB m0 ⊢
      □ (|={⊤, ⊤ \ ↑bhHkcN}=> ∃ m : MetaCI, hardView γB m0 m ∗ ⌜m.1 = m0.1⌝ ∗
        (hardView γB m0 m ={⊤ \ ↑bhHkcN, ⊤}=∗ True)) := by
  iintro #Hinv !>
  iunfold hardHkcInv at Hinv
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  imodintro
  iexists m0
  isplitl [Hi]
  · iunfold hardView; iframe Hi; ipureintro; rfl
  isplitr; · ipureintro; rfl
  iintro Hv
  iunfold hardView at Hv
  icases Hv with ⟨-, Hi⟩
  imod Hclose $$ [Hi] with -
  · inext; iexact Hi
  imodintro; itrivial

private theorem hardView_metaViewOpen (γB : BNames) (m0 : MetaCI) :
    hardHkcInv (GF := GF) γB m0 ⊢ metaViewOpen (⊤ \ ↑bhHkcN) (hardView γB m0) := by
  iintro #Hinv
  iunfold metaViewOpen
  iintro !>
  iunfold hardHkcInv at Hinv
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with Hi
  imodintro
  iexists m0
  isplitl [Hi]
  · iunfold hardView; iframe Hi; ipureintro; rfl
  iintro Hv
  iunfold hardView at Hv
  icases Hv with ⟨-, Hi⟩
  imod Hclose $$ [Hi] with -
  · inext; iexact Hi
  imodintro; itrivial

private theorem rt_hardView (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γB : BNames) (P : BParams) (hci : ciKeys P) (m0 : MetaCI)
    (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (kn : GoString) (sel : MetaCI → w64) (hks : keySel kn sel) (Acc : MetaCI → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γB P W Pk b (fun _ => iprop(True)) ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩ kn sel
        (⊤ \ ↑bhHkcN) (hardView γB m0) Acc (mvcc.rtTok γB P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeSpec
  iintro %bk %key %Φ #HM #Hkey Ht HAU
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (mvcc.rtUR_held hUR γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil kn []
      DFrac.discard DFrac.discard (W64 0) (by simp) (Or.inl (by simp [rangeLimit])) hci.1 (fun _ => iprop(True)))
      $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  icases rtHeldN_fkRd γB P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %HhR := fkRd_hkRdV γB P rv $$ Hfk
  unfold readAU
  imod HAU with ⟨%m, Hv, Hcl⟩
  iunfold hardView at Hv
  icases Hv with ⟨%em, %d, Hd, %hkm⟩
  subst em
  icases rtHeldN_hkc γB P b rtx rv d $$ [$Hh $Hd] with ⟨Hh, Hd, %ed⟩
  subst ed
  have hv := vOf_meta_sel hci hks HhR hkm
  imod Hcl $$ [Hd] with HΨ
  · iunfold hardView; isplitr; · ipureintro; rfl
    iexists (hkData P rv.1); iframe Hd; ipureintro; exact hkm
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI kn (W64 0) hci.1 HrW, hv]
  unfold encMeta
  by_cases h0 : sel m = W64 0
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hvs⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh Ho]
    · simp only [metaValsA, ↓reduceIte]; iexact Hvs
    · iunfold mvcc.rtTok; iframe
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs kn (u64Be (sel m)) $$ Hout with ⟨%ksl, %vsl, -, -, #Hvs, #Hrv1⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh Ho]
    · simp only [metaValsA, h0, ↓reduceIte]
      iexists vsl
      iframe Hvs
      imodintro; imodintro
      iintro ⟨HA, Ht⟩
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read γB P b rtx rv qo vsl (u64Be (sel m)) $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hback⟩
      iexists dq
      iframe Hs
      iintro Hs
      icases Hback $$ Hs with ⟨Hh, Ho⟩
      iframe HA
      iunfold mvcc.rtTok; iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

private theorem hardMetaBackend (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γB : BNames) (P : BParams) (hci : ciKeys P) (m0 : MetaCI) (W Pk : IProp GF) (b : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γB P W Pk b (fun _ => iprop(True)) ⊢
      isMetaBackend (rsbBe b) (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P b) iprop(False) := by
  iintro ⟨#Hbpkg, #Hschpkg, #Hb⟩
  iunfold isMetaBackend
  iexists #b
  isplitr; · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT γB P W Pk (fun _ => iprop(True)) b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  isplitr
  · iunfold metaReadTx
    iintro !> %Φ' !> HRT HΦ'
    iunfold metaSlot at HRT
    icases HRT with ⟨Hrd, Ho⟩
    wp_apply (hRL γB P W Pk (fun _ => iprop(True)) b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
    iunfold rtHeld at Hh
    icases Hh with ⟨%nm, Hh⟩
    iapply HΦ'
    iexists (mvcc.rtTok γB P b rtx nm rv rdOpen)
    isplitl [Hh Ho]; · iunfold mvcc.rtTok; iframe
    isplitr
    · iunfold metaReader
      isplitr
      · iintro !>
        iapply rt_hardView hUR hID hName hSafe γB P hci m0 W Pk b rt rtx rv rdOpen _ Prod.fst
          (Or.inl ⟨rfl, rfl⟩) (fun _ => iprop(True)) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
      · iintro !>
        iapply rt_hardView hUR hID hName hSafe γB P hci m0 W Pk b rt rtx rv rdOpen _ Prod.snd
          (Or.inr ⟨rfl, rfl⟩) (fun _ => iprop(True)) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    isplitr
    · iintro !>
      iapply rt_svRangeP hUR hID hName hSafe γB P hci W Pk b rt rtx rv rdOpen (fun _ => iprop(True))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · iintro !> %Φ'' !> Ht HΦ''
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      ihave Hh := rtHeld_intro γB P b rtx rv $$ Hh
      wp_apply (hRU γB P W Pk (fun _ => iprop(True)) b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
      iapply HΦ''
      iunfold metaSlot; iframe Hrd Ho
  isplitr
  · iunfold metaReader
    isplitr
    · iintro !>; unfold metaRangeSpec; iintro %_ %_ %_ _ _ H _; iexfalso; iexact H
    · iintro !>; unfold metaRangeSpec; iintro %_ %_ %_ _ _ H _; iexfalso; iexact H
  · ipureintro; rfl

private theorem hard_save_run
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (P : BParams) (hP : ciKeys P) (hH : storage.hooksParams P)
    (hCl : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (D0 : Data) (m0 : MetaCI) (cil : Loc) (γci : CINames)
    (γB : BNames) (b t : Loc) (st0 : BSess) (stop0 : Bool) (m0u u0 : Nat)
    (γsw γonce : GName) (path : GoString) (hns : γB.db.ns = dbNs path) :
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)) ∗
      inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci m0.1) ∗
      isBackend γB P iprop(True) (hardPk γB P D0 m0) b (fun _ => iprop(True)) ∗
      bF go!"batchTx" b ↦□ t ∗
      hardPinInv γB P D0 γsw γonce ∗
      dghostVar γsw DFrac.discard true) ⊢
      {{ batchLocked γB P b st0 ∗ hardPk γB P D0 m0 ∗ iprop(True) ∗
          (fun _ => iprop(True)) (rbData P st0.S) ∗ ⌜hookPre P st0⌝ ∗ payIn γB st0 stop0 m0u u0 }}
        (App (Val #(methods (go.GoType.PointerType cindex.consistentIndex.ty) go!"UnsafeSave" #cil))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γB P b st' ∗ hardPk γB P D0 m0 ∗ iprop(True) ∗
          (fun _ => iprop(True)) (rbData P st'.S) ∗ □ hardHk γB P D0 st'.S ∗
          payIn γB st0 stop0 m0u u0 ∗ ⌜hookSaveStep P st0 st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hbpkg, #Hsch, #Hcpkg, #Hci, #HciInv, #Hb, #Ht, #Hpin, #Hsw⟩ %Φs ⟨Hl0, HPk0, -, -, %Hpre0, Hpay0⟩ HΦs
  iunfold hardPk at HPk0
  icases HPk0 with ⟨⟨%S1, Hhk1, %hm1⟩, #Hp1⟩
  icases batchLocked_hk γB P b st0 (hkData P S1) $$ [$Hl0 $Hhk1] with ⟨Hl0, Hhk1, %heq1⟩
  have hmS : metaIs st0.S m0 := metaIs_of_hkData hP heq1 hm1.1
  have hrtS : metaRaftTermOf st0.S = metaRaftTermOf D0 := by
    rw [← hm1.2.1]; exact metaRaftTermOf_of_hkData hP heq1
  have hclS : dget st0.S go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes =
      dget D0 go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes := by
    have h1 : (hkData P st0.S).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) =
        (hkData P S1).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) := by rw [← heq1]
    simp only [hkData_lookup, hCl, ↓reduceIte] at h1
    exact h1.trans hm1.2.2
  ihave Hhk1' : hkOwn (GF := GF) γB (hkData P st0.S) $$ [Hhk1]
  · rw [← heq1]; iexact Hhk1
  iapply fupd_wp
  imod token_alloc (GF := GF) with ⟨%γi, Hti⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  imod token_alloc (GF := GF) with ⟨%γr, Htr⟩
  imodintro
  ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γB P iprop(True) (hardPk γB P D0 m0)
    b t st0 γi γt γr (metaRaftTermOf D0) hP Hpre0 (Pb := fun _ => iprop(True))
    $$ [$Hbpkg $Hsch $Hb $Ht]
  ihave #Hrw := hookTM_rtWriter hPut hID hName hSafe γB P iprop(True) (hardPk γB P D0 m0)
    b t st0 γi γt γr hP Hpre0 (Pb := fun _ => iprop(True))
    $$ [$Hbpkg $Hsch $Hb $Ht]
  ihave HTM0 : hookTM γB P b st0 γi γt γr m0 (metaRaftTermOf D0) $$ [Hl0 Hhk1']
  · iunfold hookTM
    iexists st0, false, false, false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hl0 Hhk1'
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨hmS, by trivial, by trivial, hookRun_refl P st0, fun _ _ _ => True.intro⟩
  iapply (hSave cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝))
      (btIface t) (hookTM γB P b st0 γi γt γr) (token γi) (token γt) (token γr)
      m0 (metaRaftTermOf D0))
      $$ [$Hcpkg $Hci $HTM0 $Hti $Htt $Htr]
  imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx, Hcl⟩
  imod Hidx with (Hidx | Hidx)
  · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
    imodintro
    iexists (W64 0)
    iframe Hidx
    iintro Hidx
    imod Hmc with -
    imod Hcl $$ [Hidx] with -
    · inext; ileft; iexact Hidx
    imodintro
    isplitr; · ipureintro; intro h; exact absurd rfl h
    -- (r16, 471405c3075) the writers come with the linearization point, at a nonzero index
    isplitr; · iintro !> %_; iframe Hw Hrw
    iintro %tv %rtv - - HTM
    iunfold hookTM at HTM
    icases HTM with ⟨%st1, %ui, %ut, %ur, Hl1, Hhk1, -, -, -, %Hmf⟩
    obtain ⟨hma, hrt1, hcl1, hrun1, hz1⟩ := Hmf
    have hsz := hookTM_saveAtZero st0 st1 m0 (W64 0) tv rtv hmS hma (by rw [hrtS]; exact hz1)
    have hma' : metaAfterSave m0 (W64 0) tv = m0 := by simp [metaAfterSave]
    have hrt' : rtAfterSave (metaRaftTermOf D0) (W64 0) rtv = metaRaftTermOf D0 := by simp [rtAfterSave]
    rw [hma'] at hma; rw [hrt'] at hrt1
    iapply HΦs
    iexists st1
    iframe Hl1 Hpay0
    isplitl [Hhk1]
    · iunfold hardPk
      iframe Hp1
      iexists st1.S
      iframe Hhk1
      ipureintro; exact ⟨hma, hrt1, hcl1.trans hclS⟩
    isplitr
    · imodintro; iunfold hardHk
      isplitr; · iexists γsw, γonce; iframe Hpin Hsw
      iexists path; ipureintro; exact hns
    ipureintro; exact hookSaveStep_of_run hH ⟨hrun1, hsz⟩
  · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
    imodintro
    iexists m0.1
    iframe Hidx
    iintro Hidx
    imod Hmc with -
    imod Hcl $$ [Hidx] with -
    · inext; iright; iexact Hidx
    imodintro
    isplitr; · ipureintro; intro _; exact Int.le_refl _
    -- (r16, 471405c3075) the writers come with the linearization point, at a nonzero index
    isplitr; · iintro !> %_; iframe Hw Hrw
    iintro %tv %rtv (%h0 | %hp) - HTM
    · iunfold hookTM at HTM
      icases HTM with ⟨%st1, %ui, %ut, %ur, Hl1, Hhk1, -, -, -, %Hmf⟩
      obtain ⟨hma, hrt1, hcl1, hrun1, hz1⟩ := Hmf
      have hsz := hookTM_saveAtZero st0 st1 m0 m0.1 tv rtv hmS hma (by rw [hrtS]; exact hz1)
      have hma' : metaAfterSave m0 m0.1 tv = m0 := by simp [metaAfterSave, h0]
      have hrt' : rtAfterSave (metaRaftTermOf D0) m0.1 rtv = metaRaftTermOf D0 := by simp [rtAfterSave, h0]
      rw [hma'] at hma; rw [hrt'] at hrt1
      iapply HΦs
      iexists st1
      iframe Hl1 Hpay0
      isplitl [Hhk1]
      · iunfold hardPk
        iframe Hp1
        iexists st1.S
        iframe Hhk1
        ipureintro; exact ⟨hma, hrt1, hcl1.trans hclS⟩
      isplitr
      · imodintro; iunfold hardHk
        isplitr; · iexists γsw, γonce; iframe Hpin Hsw
        iexists path; ipureintro; exact hns
      ipureintro; exact hookSaveStep_of_run hH ⟨hrun1, hsz⟩
    · obtain ⟨-, rfl, rfl⟩ := hp
      iunfold hookTM at HTM
      icases HTM with ⟨%st1, %ui, %ut, %ur, Hl1, Hhk1, -, -, -, %Hmf⟩
      obtain ⟨hma, hrt1, hcl1, hrun1, hz1⟩ := Hmf
      have hsz := hookTM_saveAtZero st0 st1 m0 m0.1 m0.2 (W64 0) hmS hma (by rw [hrtS]; exact hz1)
      have hma' : metaAfterSave m0 m0.1 m0.2 = m0 := by
        rcases m0 with ⟨m0i, m0t⟩
        unfold metaAfterSave; split <;> (try split) <;> simp_all
      have hrt' : rtAfterSave (metaRaftTermOf D0) m0.1 (W64 0) = metaRaftTermOf D0 := by
        simp [rtAfterSave]
      rw [hma'] at hma; rw [hrt'] at hrt1
      iapply HΦs
      iexists st1
      iframe Hl1 Hpay0
      isplitl [Hhk1]
      · iunfold hardPk
        iframe Hp1
        iexists st1.S
        iframe Hhk1
        ipureintro; exact ⟨hma, hrt1, hcl1.trans hclS⟩
      isplitr
      · imodintro; iunfold hardHk
        isplitr; · iexists γsw, γonce; iframe Hpin Hsw
        iexists path; ipureintro; exact hns
      ipureintro; exact hookSaveStep_of_run hH ⟨hrun1, hsz⟩

private theorem hardHooksOk
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (P : BParams) (hP : ciKeys P) (hH : storage.hooksParams P)
    (hCl : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (D0 : Data) (m0 : MetaCI) (bh cil lgh : Loc) (γci : CINames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩ lgh ∗
      isCI cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)) ∗
      inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci m0.1) ⊢
      hooksOk P (fun _ => iprop(True)) (fun γB => hardPk γB P D0 m0)
        (storage.hooksIface bh) (fun _ _ => iprop(True)) (fun γB => hardHk γB P D0) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #HciInv⟩
  iunfold hooksOk
  iintro !> %γB %b %t #Hb #Ht
  ihave #Hns : iprop(▷ ∃ path : GoString, ⌜γB.db.ns = dbNs path⌝) $$ []
  · inext
    ihave ⟨-, Hns⟩ := isBackend_cmtInvE γB P iprop(True) (hardPk γB P D0 m0) b (fun _ => iprop(True)) $$ Hb
    iexact Hns
  unfold hooksSpec
  iright
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr; · ipureintro; exact ⟨rfl, Or.inl (by unfold go_etcd_io.etcd.server.v3.storage.BackendHooks.ty; rfl)⟩
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, HPk, -, %Hpre, Hpay⟩ HΦ
  -- Extract the persistent pin invariant from `hardPk`, and refute the pre-return `bFresh` arm immediately.
  iunfold hardPk at HPk
  icases HPk with ⟨⟨%S0, Hhk, %hm0⟩, ⟨%γsw, %γonce, #Hpin⟩⟩
  iapply fupd_wp
  imod Hns with ⟨%path, %hns⟩
  iunfold hardPinInv at Hpin
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hpin with ⟨Hp, Hclose⟩
  icases Hp with (⟨-, Hbf⟩ | ⟨Hsw, Hrest⟩)
  · ihave Hf : iprop(▷ False) $$ [Hl Hpay Hbf]
    · inext; iapply hook_bFresh_false γB γB P b st stop m u rfl rfl $$ [$Hl $Hpay $Hbf]
    imod Hf with Hf
    iexfalso; iexact Hf
  imod Hsw with #Hsw
  imod Hclose $$ [Hrest] with -
  · iright; isplitr; · inext; iexact Hsw
    iexact Hrest
  imodintro
  iapply wp_fupd
  -- Run `OnPreCommitUnsafe` with `saveReq` discharging `ci.UnsafeSave`.
  wp_apply (hOn γB P iprop(True) (hardPk γB P D0 m0) (fun _ => iprop(True)) (fun _ => iprop(True))
      (hardHk γB P D0) b t bh ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩ lgh st
      iprop(True) iprop(True) stop m u hH)
      $$ [$Hspkg $Hbpkg $Hsch $Hh $Hb $Ht $Hl $Hpay Hhk]
  · isplitr [Hhk]
    · inext
      iunfold saveReq
      iintro !> %st0 %stop0 %m0u %u0
      iapply (hard_save_run hSave hPut hUR hID hName hSafe P hP hH hCl D0 m0 cil γci γB b t st0 stop0 m0u u0
        γsw γonce path hns) $$ [$Hbpkg $Hsch $Hcpkg $Hci $HciInv $Hb $Ht $Hsw]
      iunfold hardPinInv; iexact Hpin
    · isplitl [Hhk]
      · iunfold hardPk
        isplitl [Hhk]
        · iexists S0; iframe Hhk; ipureintro; exact hm0
        · iexists γsw, γonce; iunfold hardPinInv; iexact Hpin
      · ipureintro; exact Hpre
  iintro ⟨%st', Hl', HPk', -, -, ⟨%st1, #Hhk1, -⟩, Hpay', %Hstep⟩
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl' HPk' Hpay'
  isplitr
  · imodintro; iExactEq Hhk1; rfl
  ipureintro; exact Hstep

/-- Combine `obsInX` + `hardHk` + `hardPinInv` at the commit mask to extract exact `hardEqData`. -/
private theorem hard_obsInX_eq (γB : BNames) (P : BParams) (hP : ciKeys P) (hSB : P.SB mvcc.keyName = true)
    (hHB : P.HB mvcc.keyName = false)
    (hCl : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (D0 S : Data) (m0 : MetaCI) (X : VData) :
    obsInX (GF := GF) γB P iprop(True) (hardPk γB P D0 m0) S X -∗ □ hardHk γB P D0 S
      ={(⊤ \ ↑γB.db.ns) \ ↑cmtN}=∗
      obsInX γB P iprop(True) (hardPk γB P D0 m0) S X ∗ ⌜hardEqData P D0 S m0⌝ := by
  iintro Ho #Hh
  iunfold hardHk at Hh
  icases Hh with ⟨⟨%γsw, %γonce, #Hpin, #Hsw⟩, ⟨%path, %hns⟩⟩
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf, %hwfS⟩
  iunfold hardPk at HPk
  icases HPk with ⟨⟨%S', Hh', %hm'⟩, #Hp⟩
  iunfold hkOwn at Hh Hh'
  ihave %ehk := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hmS : metaIs S m0 := metaIs_of_hkData hP ehk.symm hm'.1
  have hrtS : metaRaftTermOf S = metaRaftTermOf D0 := by
    rw [← hm'.2.1]; exact metaRaftTermOf_of_hkData hP ehk.symm
  have hclS : dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes =
      dget D0 go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes := by
    have h1 : (hkData P S).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) =
        (hkData P S').lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) := by rw [ehk]
    simp only [hkData_lookup, hCl, ↓reduceIte] at h1
    exact h1.trans hm'.2.2
  rw [hns]
  iunfold hardPinInv at Hpin
  imod inv_acc (bhPinN_sub_cmt path) $$ Hpin with ⟨Hinv, Hclose⟩
  icases Hinv with (⟨Hsw0, -⟩ | ⟨-, Hto, Hvw0, Hfkd, Hdls0, Hrb⟩)
  · imod Hsw0 with Hsw0
    iexfalso
    ihave %hc := dghostVar_agree γsw _ _ _ _ $$ Hsw0 Hsw
    exact absurd hc (by decide)
  imod Hto with Hto
  imod Hvw0 with Hvw0
  imod Hfkd with Hfkd
  imod Hdls0 with Hdls0
  imod Hrb with Hrb
  -- `rbData P S = rbData P D0`
  icases rbOwn_agree γB (rbData P S) (rbData P D0) $$ [$Hr $Hrb] with ⟨Hr, Hrb, %erb⟩
  -- `fkVals S = fkVals D0` and `X = ∅`
  iunfold fkdOwn at Hf Hfkd
  ihave %efk := ghostVar_agree γB.fkd _ _ _ _ $$ Hf Hfkd
  iunfold dlsOwn at Hd Hdls0
  ihave %eX := ghostVar_agree γB.dls _ _ _ _ $$ Hd Hdls0
  subst eX
  -- `dget S mvcc.keyName k = dget D0 mvcc.keyName k`
  iunfold viewAtD at Hv
  icases Hv with ⟨%L, Hvq, %hdl⟩
  iunfold viewQ at Hvq
  icases Hvq with ⟨Hvw1, #Hth⟩
  ihave #Hth0 := Hth
  ihave %eL := ghostVar_agree γB.view _ _ _ _ $$ Hvw1 Hvw0
  subst eL
  iunfold thinV at Hth
  icases Hth with ⟨%hth, -⟩
  have hkey : ∀ k, dget S mvcc.keyName k = dget D0 mvcc.keyName k := by
    intro k
    have hS : (sData P S).lookup (mvcc.keyName, k) = dget S mvcc.keyName k := by
      simp only [sData, vData, hHB, vOf, ovB]
      cases P.BT.lookup mvcc.keyName <;> simp [bkOf, lastVal]
    have hD : (vData P (D0, ⟨∅, W64 0⟩)).lookup (mvcc.keyName, k) = dget D0 mvcc.keyName k := by
      simp only [vData, hHB, vOf, ovB]
      cases P.BT.lookup mvcc.keyName <;> simp [bkOf, lastVal]
    rw [← hS, ← hD]
    cases hs : (sData P S).lookup (mvcc.keyName, k) with
    | some v => exact (hth (mvcc.keyName, k) v hs).symm
    | none =>
      cases hd : (vData P (D0, ⟨∅, W64 0⟩)).lookup (mvcc.keyName, k) with
      | none => rfl
      | some v =>
        have hne := hdl.1 (mvcc.keyName, k) hSB hHB (by rw [hd]; simp) hs
        simp at hne
  imod Hclose $$ [Hto Hvw0 Hfkd Hdls0 Hrb] with -
  · inext; iright
    iframe Hsw Hto Hvw0
    isplitl [Hfkd]; · iunfold fkdOwn; iexact Hfkd
    isplitl [Hdls0]; · iunfold dlsOwn; iexact Hdls0
    iexact Hrb
  imodintro
  isplitr []
  rotate_left
  · ipureintro; exact ⟨hkey, efk, erb, hmS, hrtS, hclS, hwfS⟩
  · iunfold obsInX
    isplitr; · itrivial
    isplitr [Hvw1 Hd Hh Hr Hf]
    · iunfold hardPk
      iframe Hp
      iexists S'
      iunfold hkOwn
      iframe Hh'
      ipureintro; exact hm'
    isplitl [Hvw1]
    · iunfold viewAtD
      iexists (vData P (D0, ⟨∅, W64 0⟩))
      isplitl [Hvw1]; · iunfold viewQ; iframe Hvw1 Hth0
      ipureintro; exact hdl
    isplitl [Hd]; · iunfold dlsOwn; iexact Hd
    isplitl [Hh]; · iunfold hkOwn; iexact Hh
    isplitl [Hr]; · iexact Hr
    isplitl [Hf]; · iunfold fkdOwn; iexact Hf
    ipureintro; exact hwfS

end helpers

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

private instance hard_walSnapsAt_persistent (ps : List Loc) (snaps : List (w64 × w64)) :
    Persistent (walSnapsAt (GF := GF) ps snaps) := by unfold walSnapsAt; infer_instance

private theorem hard_walSnapsAt_lookup (ps : List Loc) (snaps : List (w64 × w64)) (k : Nat) (p : Loc)
    (hp : ps[k]? = some p) :
    walSnapsAt (GF := GF) ps snaps ⊢ walSnapIdTerm p (snaps.getD k (W64 0, W64 0)) := by
  unfold walSnapsAt
  iintro #H
  ihave %hl := BigSepL2.bigSepL2_length $$ H
  have hk : k < snaps.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hp).1
  ihave Hk := BigSepL2.bigSepL2_lookup hp (List.getElem?_eq_getElem hk) $$ H
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  iexact Hk

private theorem hard_wp_ci_reset
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (cil : Loc) (γci : CINames) (m0 : MetaCI) (b0 be : GoInterface) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)) ∗
        inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci m0.1) ∗
        ciOwner cil b0 ∗ ciRaftTerm γci (W64 0)) -∗
      (ciOwner cil be ∗ ciRaftTerm γci (W64 0) -∗ Φ #()) -∗
      WP (App (Val (cil @!! go.GoType.PointerType cindex.consistentIndex.ty @!! go!"SetBackend")) (Val #be))
        {{ Φ }} := by
  iintro %Φ ⟨#Hcpkg, #Hci, #HciInv, Hown, Hrt⟩ HΦ
  iapply (hSB cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)) b0 be (W64 0))
    $$ [$Hcpkg $Hci $Hown $Hrt]
  imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx, Hcl⟩
  imod Hidx with (Hidx | Hidx)
  · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
    imodintro; iexists (W64 0); iframe Hidx
    iintro Hidx
    imod Hmc with -
    imod Hcl $$ [Hidx] with -
    · inext; ileft; iexact Hidx
    imodintro; iintro Hown Hrt; iapply HΦ; iframe Hown Hrt
  · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
    imodintro; iexists m0.1; iframe Hidx
    iintro Hidx
    imod Hmc with -
    imod Hcl $$ [Hidx] with -
    · inext; ileft; iexact Hidx
    imodintro; iintro Hown Hrt; iapply HΦ; iframe Hown Hrt

private theorem hard_readAU (γB : BNames) (m0 : MetaCI) (Ψ : MetaCI → IProp GF) :
    hardHkcInv (GF := GF) γB m0 ∗ Ψ m0 ⊢ readAU (⊤ \ ↑bhHkcN) (hardView γB m0) Ψ := by
  iintro ⟨#HhkcInv, HΨ⟩
  unfold readAU
  iunfold hardHkcInv at HhkcInv
  imod inv_acc CoPset.subseteq_top $$ HhkcInv with ⟨Hv, Hclv⟩
  imod Hv with Hv
  imodintro
  iexists m0
  isplitl [Hv]
  · iunfold hardView; iframe Hv; ipureintro; rfl
  iintro Hv
  iunfold hardView at Hv
  icases Hv with ⟨-, Hv⟩
  imod Hclv $$ [Hv] with -
  · inext; iexact Hv
  imodintro; iexact HΨ

private theorem hard_readCIAU (γB : BNames) (m0 : MetaCI) (Ψ : MetaCI → IProp GF) :
    hardHkcInv (GF := GF) γB m0 ∗ (if m0.1 = W64 0 then Ψ (W64 0, W64 0) else Ψ m0) ⊢
      readCIAU (⊤ \ ↑bhHkcN) (hardView γB m0) Ψ := by
  iintro ⟨#HhkcInv, HΨ⟩
  unfold readCIAU
  iapply (hard_readAU γB m0 (fun m =>
    if m.1 = W64 0 then Ψ (W64 0, W64 0) else readAU (⊤ \ ↑bhHkcN) (hardView γB m0) (fun m' => Ψ (m.1, m'.2))))
  iframe HhkcInv
  by_cases h0 : m0.1 = W64 0
  · isimp only [h0, ↓reduceIte] at HΨ; simp only [h0, ↓reduceIte]; iexact HΨ
  · isimp only [h0, ↓reduceIte] at HΨ; simp only [h0, ↓reduceIte]
    iapply (hard_readAU γB m0 (fun m' => Ψ (m0.1, m'.2)))
    iframe HhkcInv HΨ

private theorem hard_wp_ci_get
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (cil : Loc) (γci : CINames) (γB : BNames) (P : BParams) (b : Loc) (m0 : MetaCI) :
    ⊢ ∀ Φ : val → IProp GF,
      (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        isCI cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)) ∗
        inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci m0.1) ∗
        hardHkcInv γB m0 ∗
        isMetaBackend (rsbBe b) (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P b) iprop(False) ∗
        ciOwner cil (rsbBe b) ∗ ciRaftTerm γci (W64 0) ∗ metaSlot γB P b) -∗
      (ciOwner cil (rsbBe b) ∗ ciRaftTerm γci (W64 0) ∗ metaSlot γB P b -∗ Φ #m0.1) -∗
      WP (App (Val (cil @!! go.GoType.PointerType cindex.consistentIndex.ty @!! go!"ConsistentIndex")) (Val #()))
        {{ Φ }} := by
  iintro %Φ ⟨#Hcpkg, #Hci, #HciInv, #HhkcInv, #Hmb, Hown, Hrt, Hsl⟩ HΦ
  iapply (hCIg cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)) (rsbBe b) (W64 0)
      (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P b) iprop(False))
    $$ [$Hcpkg $Hci $Hown $Hrt $Hmb $Hsl]
  imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx, Hcl⟩
  imod Hidx with (Hidx | Hidx)
  · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
    imodintro; iexists (W64 0); iframe Hidx
    iintro Hidx
    imod Hmc with -
    imod Hcl $$ [Hidx] with -
    · inext; ileft; iexact Hidx
    imodintro
    simp only [↓reduceIte]
    iapply (hard_readCIAU γB m0)
    iframe HhkcInv
    by_cases h0 : m0.1 = W64 0
    · simp only [h0, ↓reduceIte]
      isplitr; · ileft; ipureintro; trivial
      imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx2, Hcl2⟩
      imod Hidx2 with (Hidx2 | Hidx2)
      · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc2
        imodintro; iexists (W64 0); iframe Hidx2
        iintro Hidx2; imod Hmc2 with -
        imod Hcl2 $$ [Hidx2] with -
        · inext; ileft; iexact Hidx2
        imodintro; iintro Hown Hrt Hsl; rw [← h0]; iapply HΦ; iframe Hown Hrt Hsl
      · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc2
        imodintro; iexists m0.1; isplitl [Hidx2]; · rw [h0]; iexact Hidx2
        iintro Hidx2; imod Hmc2 with -
        imod Hcl2 $$ [Hidx2] with -
        · inext; ileft; iexact Hidx2
        imodintro; iintro Hown Hrt Hsl; rw [← h0]; iapply HΦ; iframe Hown Hrt Hsl
    · simp only [h0, ↓reduceIte]
      isplitr; · iright; imodintro; ipureintro; exact ⟨trivial, trivial, trivial⟩
      imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx2, Hcl2⟩
      imod Hidx2 with (Hidx2 | Hidx2)
      · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc2
        imodintro; iexists (W64 0); iframe Hidx2
        iintro Hidx2; imod Hmc2 with -
        imod Hcl2 $$ [Hidx2] with -
        · inext; iright; iexact Hidx2
        imodintro; iintro Hown Hrt Hsl; iapply HΦ; iframe Hown Hrt Hsl
      · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc2
        imodintro; iexists m0.1; iframe Hidx2
        iintro Hidx2; imod Hmc2 with -
        imod Hcl2 $$ [Hidx2] with -
        · inext; iright; iexact Hidx2
        imodintro; iintro Hown Hrt Hsl; iapply HΦ; iframe Hown Hrt Hsl
  · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
    imodintro; iexists m0.1; iframe Hidx
    iintro Hidx
    imod Hmc with -
    imod Hcl $$ [Hidx] with -
    · inext; iright; iexact Hidx
    imodintro
    by_cases h0 : m0.1 = W64 0
    · simp only [h0, ↓reduceIte]
      iapply (hard_readCIAU γB m0)
      iframe HhkcInv
      simp only [h0, ↓reduceIte]
      isplitr; · ileft; ipureintro; trivial
      imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx2, Hcl2⟩
      imod Hidx2 with (Hidx2 | Hidx2)
      · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc2
        imodintro; iexists (W64 0); iframe Hidx2
        iintro Hidx2; imod Hmc2 with -
        imod Hcl2 $$ [Hidx2] with -
        · inext; ileft; iexact Hidx2
        imodintro; iintro Hown Hrt Hsl; rw [← h0]; iapply HΦ; iframe Hown Hrt Hsl
      · imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc2
        imodintro; iexists m0.1; isplitl [Hidx2]; · rw [h0]; iexact Hidx2
        iintro Hidx2; imod Hmc2 with -
        imod Hcl2 $$ [Hidx2] with -
        · inext; ileft; iexact Hidx2
        imodintro; iintro Hown Hrt Hsl; rw [← h0]; iapply HΦ; iframe Hown Hrt Hsl
    · simp only [h0, ↓reduceIte]
      iintro Hown Hrt Hsl; iapply HΦ; iframe Hown Hrt Hsl

/-- **`wal.ValidSnapshotEntries(lg, dir)` at a WAL whose newest valid snapshot is the empty one** (`(0, 0)`): the triple the
torn first start's proofs take, with `Er` of the error (`Spec/errors/ErrOf.lean`; p2-su-err, 2026-12-24). -/
abbrev vseZeroErr (Er : GoInterface → IProp GF) (lg : Loc) (dir : GoString) (WPre WPost : IProp GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗ WPre }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        WPost ∗ (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}

/-- At `errNe`: from the triple of `err ≠ nil`. -/
theorem vseZeroErr_errNe {lg : Loc} {dir : GoString} {WPre WPost : IProp GF}
    (h : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗ WPre }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) :
    vseZeroErr errNe lg dir WPre WPost := by
  iintro %Φ Hpre HΦ
  wp_apply h $$ Hpre as %sl %err ⟨H1, Hr⟩
  iapply HΦ
  iframe H1
  cases err with
  | ok ei => ileft; ipureintro; intro h; cases h
  | nil =>
    icases Hr with (%h | H)
    · exact absurd rfl h
    · iright; iframe H; ipureintro; rfl

/-- From `errNe`, the triple of `err ≠ nil`. -/
theorem vseZero_of_err {lg : Loc} {dir : GoString} {WPre WPost : IProp GF}
    (h : vseZeroErr errNe lg dir WPre WPost) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗ WPre }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }} := by
  iintro %Φ Hpre HΦ
  wp_apply h $$ Hpre as %sl %err ⟨H1, Hr⟩
  iapply HΦ
  iframe H1
  icases Hr with (H | ⟨-, H⟩)
  · ileft; iexact H
  · iright; iexact H

set_option maxHeartbeats 1600000 in
/-- Skip-only proof of `recoverSnapshot` (at either `beExist`; `false` at `m0.1 = 0`) and `ValidSnapshotEntries` returns newest pair `(0, 0)`
(or errors). -/
private theorem recoverSnapshot.wp_proofHard (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF)
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : vseZeroErr Er cfg.Logger' cfg.DedicatedWALDir' WPre WPost)
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (bo hk cil : Loc) (γci : CINames) (γB : BNames) (P : BParams) (m0 : MetaCI)
    (hdd : cfg.DataDir'.length < 2 ^ 60) (hdne : cfg.DedicatedWALDir' ≠ [])
    (beE : Bool) (hbe0 : beE = false → m0.1 = W64 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        WPre ∗ isCI cil γci (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)) ∗
        inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci m0.1) ∗
        hardHkcInv γB m0 ∗
        isMetaBackend (rsbBe bo) (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P bo) iprop(False) ∗
        ciOwner cil (rsbBe bo) ∗ ciRaftTerm γci (W64 0) ∗ metaSlot γB P bo }}
      (App (App (App (App (App (Val (@! recoverSnapshot)) (Val #cfg)) (Val #(rsbBe bo))) (Val #beE))
        (Val #hk)) (Val #(ciIface cil)))
    {{ (sn : Loc) (be err : GoInterface), RET (PairV (PairV #sn #be) #err);
        WPost ∗ metaSlot γB P bo ∗
        ((Er err ∗ ⌜be = rsbBe bo⌝) ∨
         (⌜err = GoInterface.nil ∧ be = rsbBe bo⌝ ∗
          ∃ co : Option CSC, ownSnapCC sn (DFrac.own 1) ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩)) }} := by
  wp_start as ⟨#Hzlg, HWpre, #Hci, #HciInv, #HhkcInv, #Hmb, Hown, Hrt, Hsl⟩
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hrpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_auto_lc 1
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' hdne) $$ [$Hcfgpkg $DedicatedWALDirF] as -
  wp_apply hVSE $$ [HWpre] as %sl %err ⟨HWpost, Hr⟩
  · iframe HWpre; iframe #
  cases err with
  | ok ti =>
    wp_auto
    iapply HΦ
    iframe HWpost Hsl
    ileft
    icases Hr with (He | ⟨%h, -⟩)
    · iframe He; ipureintro; rfl
    · cases h
  | nil =>
  icases Hr with (He | ⟨-, %ps, %snaps, #HslS, #Hsn, %hp⟩)
  · ihave %hne := hA.ne _ $$ He
    exact absurd rfl hne
  obtain ⟨hsne, hsnp⟩ := hp
  ihave %hl : ⌜ps.length = snaps.length⌝ $$ []
  · unfold walSnapsAt; iapply BigSepL2.bigSepL2_length $$ Hsn
  ihave %Hsll := ownSlice_len $$ HslS
  have hlpos : 0 < ps.length := by rw [hl]; exact List.length_pos_iff.2 hsne
  try wp_auto
  wp_if_destruct
  rotate_left
  · exfalso; apply Hif; word
  wp_apply (hNSE sl ps snaps) $$ [HslS Hsn]
  · iframe #
  try wp_auto
  have hmx := newestSnapIdx_max snaps hsne
  have hpair := newestSnapIdx_pair snaps hsne
  rw [hsnp] at hpair
  injection hpair with hpair
  generalize hf : newestSnapIdx snaps = f at hmx hpair ⊢
  have hfl : f < ps.length := by omega
  obtain ⟨y, hy⟩ : ∃ y, ps[f]? = some y := ⟨_, List.getElem?_eq_getElem hfl⟩
  ihave #Hy : walSnapIdTerm (GF := GF) y (W64 0, W64 0) $$ []
  · rw [hpair]; iapply hard_walSnapsAt_lookup ps snaps f y hy $$ Hsn
  have hf0 : 0 ≤ sint.Z (W64 (f : Int)) := by word
  have hfs : (sint.Z (W64 (f : Int))).toNat = f := by word
  have hfb : 0 ≤ sint.Z (W64 (f : Int)) ∧ sint.Z (W64 (f : Int)) < sint.Z sl.len := by
    obtain ⟨h1, h2⟩ := Hsll; constructor <;> word
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [HslS] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGT y (W64 0, W64 0)) $$ [Hy]
  · iexact Hy
  try wp_auto
  irename «$v0» => HTc
  generalize «$v0_ptr» = ptT
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [HslS] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  wp_apply (hGI y (W64 0, W64 0)) $$ [Hy]
  · iexact Hy
  try wp_auto
  irename «$v1» => HIc
  generalize «$v1_ptr» = ptI
  irename «$v0» => Hmd
  generalize «$v0_ptr» = pm
  irename «$r0» => Hsnp
  generalize «$r0_ptr» = sn
  ipersist HTc
  ipersist HIc
  ihave %Hpmn := typedPointsto_not_null $$ Hmd
  ihave %Hsnn := typedPointsto_not_null $$ Hsnp
  icases typedPointsto_split _ _ _ $$ Hmd with Hmd
  icases typedPointsto_split _ _ _ $$ Hsnp with Hsnp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hmd with ⟨mstate, mCS, mIdx, mTerm, muf, msc, -⟩
  icases Hsnp with ⟨sstate, sData, sMeta, suf, ssc, -⟩
  ihave #Hy' := Hy
  iunfold walSnapIdTerm at Hy'
  icases Hy' with ⟨%c, #Hroc, %hc⟩
  iunfold walSnapRoC at Hroc
  icases Hroc with ⟨%rpi, %rpt, %rpc, %hyn, #HyI, #HyIc, #HyT, #HyTc, #HyC, #HyCc, #Hyh⟩
  ihave %hpcn := walCsOptRoC_null rpc c.confState $$ HyCc
  try wp_auto
  simp only [hfb, _root_.and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
    sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [HslS] as -
  · iframe #; ipureintro; rw [hfs]; exact hy
  try wp_auto
  wp_join iprop(∃ (pcs : Loc) (co : Option CSC),
      pm.[raftpb.SnapshotMetadata, go!"ConfState"] ↦ pcs ∗ csOptCC pcs (DFrac.own 1) co ∗
      walSnaps_ptr ↦ sl ∗ idx_ptr ↦ W64 (f : Int) ∗ snapshot_ptr ↦ sn ∗
      sn.[raftpb.Snapshot, go!"Metadata"] ↦ pm) with [mCS walSnaps idx snapshot sMeta]
    as ⟨%pcs, %co, mCS, Hcs, walSnaps, idx, snapshot, sMeta⟩
  · iexists null, none
    iframe
    simp only [csOptCC]
    try (ipureintro; trivial)
  · try wp_auto
    try simp only [hfb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty)
      sl (sint.Z (W64 (f : Int))) ps DFrac.discard y hf0) $$ [HslS] as -
    · iframe #; ipureintro; rw [hfs]; exact hy
    try wp_auto
    obtain ⟨cs0, hcs0⟩ : ∃ cs0, c.confState = some cs0 := by
      cases h : c.confState with
      | none => exact absurd (hpcn.2 h) Hif
      | some cs0 => exact ⟨cs0, rfl⟩
    ihave #Hcs0 : walCsRoC (GF := GF) rpc cs0 $$ []
    · have e : walCsOptRoC (GF := GF) rpc (some cs0) = walCsRoC rpc cs0 := rfl
      rw [← e, ← hcs0]; iexact HyCc
    wp_apply (hClone rpc cs0) $$ [Hcs0] as %p' Hp'
    · iframe #
    try wp_auto
    wp_join_done
    iexists p', some cs0.csc
    iframe
    simp only [csOptCC]
    ileft; iexact Hp'
  ihave Hnil1 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.SnapshotMetadata pm _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [mstate msc muf Hnil1] with #Hpbm
  · iframe
  ihave Hsm : smOptCC (GF := GF) pm (DFrac.own 1) (some (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC))
      $$ [mCS Hcs mIdx mTerm]
  · simp only [smOptCC, smPtsCC, optCell]
    iexists pcs, ptI, ptT
    isplitr; · ipureintro; exact Hpmn
    iframe; iframe #
  ihave Hnil2 : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc raftpb.Snapshot sn _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [sstate ssc suf Hnil2] with #Hpbs
  · iframe
  wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
  wp_apply hU64 as %f1 -
  try (· iframe #)
  ihave Hsa : ownSnapCC (GF := GF) sn (DFrac.own 1)
      (⟨none, some (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC), []⟩ : SnapC) $$ [sData sMeta Hsm]
  · simp only [ownSnapCC, bytesCC, smOptCC]
    iexists slice.nil, pm
    isplitr; · ipureintro; exact Hsnn
    iframe; iframe #
    try (ipureintro; rfl)
  try wp_auto
  wp_apply hSize $$ [$Hppkg $Hsa] as %n Hsa
  wp_apply hInt as %f2 -
  try (· iframe #)
  isimp only [ownSnapCC, bytesCC, smOptCC, smPtsCC] at Hsa
  icases Hsa with ⟨%ds', %pm', %-, sData, %Hds', sMeta, ⟨%pc', %pi', %pt', %Hpmn', HC', Hc', HI', #cI', HT', #cT', #Hpb'⟩, -⟩
  try wp_auto
  wp_apply hCSS $$ [$Hrpb $Hc'] as %str Hc'
  wp_apply hStr as %f3 -
  try (· iframe #)
  try wp_auto
  wp_apply hInt as %f4 -
  try (· iframe #)
  wp_apply wp_slice_literal
  isplitr; · ipureintro; rfl
  iintro %fsl -
  try wp_auto
  wp_apply hInfo
  try (· iframe #)
  try wp_auto
  wp_if_destruct
  · exfalso; simp_all
  ihave Hsm : smOptCC (GF := GF) pm' (DFrac.own 1) (some (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC))
      $$ [HC' Hc' HI' HT']
  · simp only [smOptCC, smPtsCC]
    iexists pc', pi', pt'
    isplitr; · ipureintro; exact Hpmn'
    iframe; iframe #
  ihave #Hvo := hardView_open γB m0 $$ HhkcInv
  cases beE
  rotate_left
  wp_apply (storage.RecoverSnapshotBackend.spec_plain hRSB cfg bo sn pm' hk (DFrac.own 1) (DFrac.own 1)
      (SnapMetaC.model (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC))
      (some (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC)) true m0.1
      (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P bo) iprop(False)
      γB P iprop(True) iprop(True) iprop(True) iprop(True) none
      P ∅ (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) γB.db iprop(True) iprop(True) iprop(True)
      hdd rfl)
    $$ [sMeta Hsm Hsl] as %be' %err' ⟨sMeta, Hsm, Hr⟩
  · simp only [↓reduceIte]
    iframe sMeta Hsm Hsl; iframe #
    iintro %hlt - -
    exfalso
    have h0 : (SnapMetaC.model (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC)).Index' = W64 0 := rfl
    rw [h0] at hlt
    word
  icases Hr with (⟨⟨-, %hbe', %herr'⟩, Hsl, -⟩ | ⟨%hlt, -⟩)
  rotate_left
  · exfalso
    word
  rotate_right
  subst hbe' herr'
  try wp_auto
  wp_apply (hard_wp_ci_reset hSB cil γci m0 (rsbBe bo) (rsbBe bo)) $$ [Hown Hrt] as ⟨Hown, Hrt⟩
  · iframe Hown Hrt; iframe #
  try wp_auto
  wp_apply (hard_wp_ci_get hCIg cil γci γB P bo m0) $$ [Hown Hrt Hsl] as ⟨Hown, Hrt, Hsl⟩
  · iframe Hown Hrt Hsl; iframe #
  try wp_auto
  wp_apply hMGI $$ [$Hrpb $Hsm] as Hsm
  ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
      ⟨none, some ⟨co', some (W64 0), some (W64 0), []⟩, []⟩) $$ [sData sMeta Hsm]
  · iexists co
    iunfold ownSnapCC
    iexists ds', pm'
    isplitr; · ipureintro; exact Hsnn
    iframe sData sMeta Hsm Hpbs
    simp only [bytesCC]
    ipureintro; exact Hds'
  try rw [show ((Option.map SnapMetaC.model (some (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC))).getD metaZero).Index' = W64 0 from rfl]
  try wp_auto
  have hc : ¬ (uint.Z m0.1 < uint.Z (W64 0)) := by word
  rw [show decide (uint.Z m0.1 < uint.Z (W64 0)) = false from decide_eq_false hc]
  try wp_auto
  iapply HΦ
  iframe HWpost Hsl
  iright
  iframe Hsnap
  ipureintro; exact ⟨rfl, rfl⟩
  -- `beExist = false` (W02 case 1, no `db` file): no consistent-index read, the recovery skipped at `c = 0`.
  wp_apply (storage.RecoverSnapshotBackend.spec_plain hRSB cfg bo sn pm' hk (DFrac.own 1) (DFrac.own 1)
      (SnapMetaC.model (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC))
      (some (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC)) false m0.1
      (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P bo) iprop(False)
      γB P iprop(True) iprop(True) iprop(True) iprop(True) none
      P ∅ (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) γB.db iprop(True) iprop(True) iprop(True)
      hdd rfl)
    $$ [sMeta Hsm] as %be' %err' ⟨sMeta, Hsm, Hr⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iframe sMeta Hsm; iframe #
    isplitr; · ipureintro; exact hbe0 rfl
    iintro %hlt - -
    exfalso
    have h0 : (SnapMetaC.model (⟨co, some (W64 0), some (W64 0), []⟩ : SnapMetaC)).Index' = W64 0 := rfl
    rw [h0] at hlt
    word
  icases Hr with (⟨⟨-, %hbe', %herr'⟩, -, -⟩ | ⟨%hlt, -⟩)
  rotate_left
  · exfalso
    word
  subst hbe' herr'
  try wp_auto
  wp_apply (hard_wp_ci_reset hSB cil γci m0 (rsbBe bo) (rsbBe bo)) $$ [Hown Hrt] as ⟨Hown, Hrt⟩
  · iframe Hown Hrt; iframe #
  try wp_auto
  ihave Hsnap : iprop(∃ co' : Option CSC, ownSnapCC sn (DFrac.own 1)
      ⟨none, some ⟨co', some (W64 0), some (W64 0), []⟩, []⟩) $$ [sData sMeta Hsm]
  · iexists co
    iunfold ownSnapCC
    iexists ds', pm'
    isplitr; · ipureintro; exact Hsnn
    iframe sData sMeta Hsm Hpbs
    simp only [bytesCC]
    ipureintro; exact Hds'
  iapply HΦ
  iframe HWpost Hsl
  iright
  iframe Hsnap
  ipureintro; exact ⟨rfl, rfl⟩

open Classical in
/-- Self-contained spec of `bootstrapBackend(cfg, true)` for a torn/hard-stop first-start WAL with an existing
backend `D0` at `m0` (`beExist = true`, newest WAL snapshot `(0, 0)`). -/
abbrev bootstrapBackend.specHard (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (D0 : Data) (m0 : MetaCI) (Fx : IProp GF)
    (KB IC : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (Out : Data → IProp GF) (gic gout γt gq : GName)
    (Qu0 Qc0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF),
    cfg.DataDir'.length < 2 ^ 60 → cfg.DedicatedWALDir' ≠ [] →
    bootCfgOk cfg → storage.dbOpensOk → metaIs D0 m0 ∧ mvcc.svKeyOk D0 →
    ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ ⌜b = true⌝ }}) →
    let md0 : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl (fun _ _ => inferInstance);
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        WPre ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qu0 Qc0 P W Pk md0) ∗
        □ (∀ (Dl Dn S : Data), ⌜hardEqData (bootP (storage.openLimit cfg)) D0 S m0 ∧
            hardEqData (bootP (storage.openLimit cfg)) D0 Dn m0⌝ -∗
            KB Dl Dn -∗ |==> KB (if S = Dn then Dl else Dn) S) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ WPost ∗
          ∃ (bk : bootstrappedBackend) (co : Option CSC),
            bkl ↦ bk ∗ ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩) }}

open Classical in
/-- `specHard` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `specHard` (p2-su-err). -/
abbrev bootstrapBackend.specHardErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (D0 : Data) (m0 : MetaCI) (Fx : IProp GF)
    (KB IC : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (Out : Data → IProp GF) (gic gout γt gq : GName)
    (Qu0 Qc0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF),
    cfg.DataDir'.length < 2 ^ 60 → cfg.DedicatedWALDir' ≠ [] →
    bootCfgOk cfg → storage.dbOpensOk → metaIs D0 m0 ∧ mvcc.svKeyOk D0 →
    ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ ⌜b = true⌝ }}) →
    let md0 : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl (fun _ _ => inferInstance);
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        WPre ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qu0 Qc0 P W Pk md0) ∗
        □ (∀ (Dl Dn S : Data), ⌜hardEqData (bootP (storage.openLimit cfg)) D0 S m0 ∧
            hardEqData (bootP (storage.openLimit cfg)) D0 Dn m0⌝ -∗
            KB Dl Dn -∗ |==> KB (if S = Dn then Dl else Dn) S) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        Er err ∨
        (⌜err = GoInterface.nil⌝ ∗ WPost ∗
          ∃ (bk : bootstrappedBackend) (co : Option CSC),
            bkl ↦ bk ∗ ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩) }}

open Classical in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- `bootstrapBackend.wp_proofHard` for any predicate of the error (p2-su-err). -/
theorem bootstrapBackend.wp_proofHardErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hRUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : vseZeroErr Er cfg.Logger' cfg.DedicatedWALDir' WPre WPost)
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hPSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.specErr Er (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specHardErr Er (GF := GF) (hG := hG) cfg WPre WPost := by
  intro _ _ _ D0 m0 Fx KB IC _ Out gic gout γt gq Qu0 Qc0 hdd hdne hcfg hdbo ⟨hm0, hsv0⟩ hExH md0
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, HWpre, Hfile, HnewF, #Hcmt⟩
  wp_auto
  wp_apply (lc := 2) wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hExH $$ [$Hfupkg $Hfile] as %beE ⟨Hfile, %hbeE⟩
  subst hbeE
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_apply (hNCI GoInterface.nil (fun k t rt => iprop(⌜k = m0.1 ∧ t = m0.2 ∧ rt = W64 0⌝)))
    $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  imod inv_alloc bhCiN ⊤ iprop(ciIdx γci (W64 0) ∨ ciIdx γci m0.1) $$ [Hidx] with #HciInv
  · inext; ileft; iexact Hidx
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨_, hciK, hhP, hWf, _⟩ :=
    bootKB_P (Classical.ofNonempty) null Classical.ofNonempty (storage.openLimit cfg) hlim0 hlim1
  let P := bootP (storage.openLimit cfg)
  have hPSB : P.SB mvcc.keyName = true := by simp [P, bootP]
  have hPHB : P.HB mvcc.keyName = false := by simp [P, bootP]
  have hclP : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    simp [P, bootP, BParams.hk]; decide
  ihave #Hhooks := hardHooksOk hOn hSave hPut hUR hID hName hSafe P hciK hhP hclP D0 m0 bh cil cfg.Logger' γci
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI $HciInv]
  -- `storage.OpenBackend(cfg, beHooks)` with `K` carrying `(hardHkcInv, hardPinInv, token γonce)`
  let K : BNames → IProp GF := fun γB =>
    iprop(hardHkcInv γB m0 ∗ ∃ γsw γonce : GName, hardPinInv γB P D0 γsw γonce ∗ token γonce)
  wp_apply (hOB cfg (storage.hooksIface bh) P D0 (fun _ => iprop(True)) (fun γB => hardPk γB P D0 m0)
      K md0 Qu0 Qc0 (fun _ _ => iprop(True)) (fun γB => hardHk γB P D0))
      $$ [Hfile HnewF Hlc1] as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfile HnewF Hlc1]
    · iapply HnewF $$ Hfile Hlc1
    iunfold storage.openPreR
    iframe Hfg Hhooks Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhc, Hbf⟩
    imod dghostVar_alloc (GF := GF) false with ⟨%γsw, Hsw0⟩
    imod token_alloc (GF := GF) with ⟨%γonce, Hto⟩
    imod inv_alloc bhPinN ⊤
      iprop((dghostVar γsw (DFrac.own 1) false ∗ bFresh γ) ∨
       (dghostVar γsw DFrac.discard true ∗ token γonce ∗
        ghostVar γ.view (1 : Qp).half (vData P (D0, ⟨∅, W64 0⟩)) ∗
        fkdOwn γ (fkVals D0) ∗ dlsOwn γ ∅ ∗ rbOwn γ (rbData P D0)))
      $$ [Hsw0 Hbf] with #Hpin
    · inext; ileft; iframe Hsw0 Hbf
    have hkm0 : hkMetaIs (hkData P D0) m0 := hkMetaIs_of_metaIs hciK hm0
    imod inv_alloc bhHkcN ⊤ iprop(∃ d : GMap (GoString × GoString) GoString, hkcOwn γ d ∗ ⌜hkMetaIs d m0⌝)
      $$ [Hhc] with #HhkcInv0
    · inext; iexists (hkData P D0); iframe Hhc; ipureintro; exact hkm0
    ihave #HhkcInv : hardHkcInv (GF := GF) γ m0 $$ []
    · iunfold hardHkcInv; iexact HhkcInv0
    ihave #HhkcL := hardHkcLaw γ P hciK D0 m0 $$ HhkcInv
    imodintro
    isplitr; · itrivial
    isplitl [Hhk]
    · iunfold hardPk
      isplitl [Hhk]
      · iexists D0; iframe Hhk; ipureintro; exact ⟨hm0, rfl, rfl⟩
      · iexists γsw, γonce; iunfold hardPinInv; iexact Hpin
    isplitl [Hto]
    · dsimp only [K]; iframe HhkcInv; iexists γsw, γonce; iframe Hto; iunfold hardPinInv; iexact Hpin
    isplitr
    · simp only [md0, BModeF.at, kbIcMR]
      iexists (fun D => iprop(⌜hardEqData P D0 D m0⌝))
      isplitr; · ipureintro; intro _; infer_instance
      isplitr; · ipureintro; exact ⟨fun _ => rfl, rfl, rfl, hm0, rfl, rfl, (bootP_WfAt hWf hm0 hsv0).2⟩
      iintro !> -
      iapply cmtLastLawRLC_of_cmtLastLawR
      iunfold cmtLastLawR
      iintro !> %Dl %Dn %S %X HK %hDn Ho - #Hh
      imod hard_obsInX_eq γ P hciK hPSB hPHB hclP D0 S m0 X $$ Ho Hh with ⟨Ho, %heq⟩
      ihave Hstep := Hcmt $$ %Dl %Dn %S
      imod Hstep $$ [] HK with HK
      · ipureintro; exact ⟨heq, hDn⟩
      imodintro
      iframe HK Ho
      ipureintro; exact heq
    isplitr; · itrivial
    iexact HhkcL
  (try wp_auto)
  iunfold backend.newPostKM at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HK, HnV, -, HnRB, HnRd, -, HnFk, -, -, -⟩
  icases HK with ⟨#HhkcInv, %γsw, %γonce, #Hpin, Hto⟩
  iunfold bViewC at HnV
  icases HnV with ⟨Hvw0, -, -⟩
  iunfold fkCl at HnFk
  icases HnFk with ⟨-, Hfkd0, Hdls0, -⟩
  iapply fupd_wp
  iunfold hardPinInv at Hpin
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hpin with ⟨Hp, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc2 Hp with (⟨Hsw, Hbf⟩ | ⟨-, Hto2, -⟩)
  rotate_left
  · iexfalso; iapply token_exclusive γonce $$ Hto Hto2
  imod dghostVar_update (GF := GF) true γsw false $$ Hsw with Hsw
  imod dghostVar_persist (GF := GF) γsw 1 true $$ Hsw with #HswP
  imod Hclose $$ [Hto Hvw0 Hfkd0 Hdls0 HnRB] with -
  · inext; iright; iframe HswP Hto Hvw0 Hfkd0 Hdls0 HnRB
  imodintro
  iunfold backend.bFresh at Hbf
  icases Hbf with ⟨Hnwb, Hnop⟩
  icases bOpen_halves γB 1 $$ Hnop with ⟨HoA, HoB⟩
  have hwb1 : 1 ≤ backend.wbInit := by unfold backend.wbInit; omega
  icases toks_take γB.wb backend.wbInit 1 hwb1 $$ Hnwb with ⟨-, Hwb1⟩
  ihave #HnB := backend.isBackendS_isBackend γB P iprop(True) (hardPk γB P D0 m0) (hardPk γB P D0 m0)
    iprop(True) b (fun _ => iprop(True)) $$ HnBS
  ihave #Hmb := hardMetaBackend hRT hRL hRU hRUR hID hName hSafe γB P hciK m0 iprop(True)
    (hardPk γB P D0 m0) b $$ [$Hbpkg $Hschpkg $HnB]
  wp_apply (hard_wp_ci_reset hSB cil γci m0 GoInterface.nil (rsbBe b))
    $$ [$Hcipkg $HisCI $HciInv $Hown $Hrt] as ⟨Hown, Hrt⟩
  (try wp_auto)
  wp_apply (hBT γB P iprop(True) (hardPk γB P D0 m0) (fun _ => iprop(True)) b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB γB P iprop(True) (hardPk γB P D0 m0) (fun _ => iprop(True)) b t (1 : Qp).half hciK.1
      hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨-, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB P b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  wp_apply (hard_wp_ci_get hCIg cil γci γB P b m0)
    $$ [$Hcipkg $HisCI $HciInv $HhkcInv $Hmb $Hown $Hrt $Hsl] as ⟨Hown, Hrt, Hsl⟩
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr; · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  ihave #HesPkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  wp_apply (recoverSnapshot.wp_proofHard Er cfg WPre WPost hWALDir hVSE hNSE hGT hGI hClone hMGI hPSize hCSS
      hU64 hInt hStr hInfo hRSB hSB hCIg b bh cil γci γB P m0 hdd hdne true (fun h => by cases h))
    $$ [$HesPkg $Hzlg $HWpre $HisCI $HciInv $HhkcInv $Hmb $Hown $Hrt $Hsl]
    as %sn %be' %err' ⟨HWpost, Hsl, Hr⟩
  (try wp_auto)
  icases Hr with (⟨He, %Hbe'⟩ | ⟨⟨%Herr, %Hbe'⟩, %co, Hsn⟩)
  · subst Hbe'
    ihave %Herr := hA.ne _ $$ He
    cases err' with
    | nil => exact absurd rfl Herr
    | ok ei =>
    (try wp_auto)
    iunfold metaSlot at Hsl
    icases Hsl with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    ihave #Hcr := backend.commitReq_true (GF := GF) γB P (hardPk γB P D0 m0) (hardPk γB P D0 m0)
      iprop(True) b (Pr := fun _ => iprop(True)) (Hk := hardHk γB P D0)
    wp_apply (hClose γB P iprop(True) (hardPk γB P D0 m0) (hardPk γB P D0 m0) iprop(True)
        (fun _ => iprop(True)) (hardHk γB P D0) b iprop(True) iprop(True) (md0.at io).tagOf)
      $$ [Hop1] as %ec -
    · iframe HnBS HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    iexact He
  · subst Herr Hbe'
    (try wp_auto)
    ihave #HmSz := backend.metricsInv_of_isBackend γB P iprop(True) (hardPk γB P D0 m0) b
      (fun _ => iprop(True)) $$ HnB
    wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
    wp_apply (hSIU γB P iprop(True) (hardPk γB P D0 m0) (fun _ => iprop(True)) b) $$ [$Hbpkg $HnB] as %s2 -
    (try wp_auto)
    wp_apply hI64 as %f1 -
    wp_apply hHB as %str1 -
    wp_apply hStr as %f2 -
    wp_apply hI64 as %f3 -
    wp_apply hHB as %str2 -
    wp_apply hStr as %f4 -
    wp_apply wp_slice_literal
    isplitr; · ipureintro; rfl
    iintro %fsl2 -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    iunfold isMetaBackend at Hmb
    icases Hmb with ⟨%bi, %Hbi, #HRTx⟩
    cases Hbi
    wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
    wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P b))
      $$ [$Hschpkg $Hzlg $Hrtx $Hsl] as %ev ⟨Hsl, Hev⟩
    · iapply hardView_metaViewOpen γB m0 $$ HhkcInv
    (try wp_auto)
    cases ev with
    | ok ei =>
      (try wp_auto)
      wp_apply hZE as %fe -
      wp_apply wp_slice_literal
      isplitr; · ipureintro; rfl
      iintro %fsl3 -
      wp_auto
      wp_apply hErr
      · iexact Hzlg
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      ihave #Hcr2 := backend.commitReq_true (GF := GF) γB P (hardPk γB P D0 m0) (hardPk γB P D0 m0)
        iprop(True) b (Pr := fun _ => iprop(True)) (Hk := hardHk γB P D0)
      wp_apply (hClose γB P iprop(True) (hardPk γB P D0 m0) (hardPk γB P D0 m0) iprop(True)
          (fun _ => iprop(True)) (hardHk γB P D0) b iprop(True) iprop(True) (md0.at io).tagOf)
        $$ [Hop1] as %ec2 -
      · iframe HnBS HnSC Hop1 Hcr2
      (try wp_auto)
      iapply HΦ
      ileft
      iapply errOrNil_ne Er _ (by simp) $$ Hev
    | nil =>
      (try wp_auto)
      iapply HΦ
      iright
      isplitr; · ipureintro; rfl
      iframe HWpost
      iexists _, co
      iframe «$r0» Hsn

open Classical in
/-- Self-contained proof of `bootstrapBackend(cfg, true)` for a torn/hard-stop first-start WAL with an existing
backend `D0` at `m0` (`beExist = true`, newest WAL snapshot `(0, 0)`). -/
theorem bootstrapBackend.wp_proofHard
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.spec (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.spec (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.spec (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hRUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ WPre }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
        (Val #cfg.DedicatedWALDir'))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }})
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hPSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specHard (GF := GF) (hG := hG) cfg WPre WPost :=
  bootstrapBackend.wp_proofHardErr errNe cfg WPre WPost hBP hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hPut hUR hID hName hSafe hRT hRL hRU hRUR hWALDir (vseZeroErr_errNe hVSE) hNSE hGT hGI hClone hMGI hPSize hCSS hInt hRSB hSize hSIU hHB hI64 hStr (schema.Validate.specErr_errNe hVal) hErr hZE hClose

end proofs


/-! ### **`bootstrapBackend(cfg, true)` for a torn/hard-stop first-start WAL over a pre-image backend, guarded** (I-B, I-F, I-W;
ledger "W02 hard-stop pre-image: a self-contained boot"; codex-1 #92 7700686168, 7700710647).

`walU_backendHard_FDB`'s case 1: the backend is a pre-image (`bkImage.bkPreImage`: `∅`, or the meta bucket created
empty), the WAL's newest snapshot pair `(0, 0)`. The code's commits keep a pre-image: `CreateMetaBucket` creates the
empty meta bucket, and the pre-commit hook's save is inert at a zero consistent index (`schema/cindex.go:70`) and writes
no configuration (`SetConfState` is not called). The backend is opened under the private gate
`G S := ⌜bkPreImage S⌝` (the guarded backend specs, `specInG` & co.), never released.

Step 1 (the hook): `bkPreHooksOkG`, the guarded hook contract at the gate, from the guarded hook
`OnPreCommitUnsafe.specG` at `R := False` and the zero save `bkPreSave_run`; its certificate `Hk S` is `⌜bkPreImage S⌝`,
so that every commit (the timer's included) receives the pre-image directly; `bkPreCmtLaw`, the commit consumer.
Step 2: `bootstrapBackend.specHardPre`/`wp_proofHardPre`, `wp_proofHard`'s walk over the guarded specs, at either
`Exist` result (case 1 has a `db` file or none). -/

section hardPre
open go_etcd_io.etcd.server.v3.etcdserver.cindex
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [sch_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [st_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ci_sem : go_etcd_io.etcd.server.v3.etcdserver.cindex.Assumptions]

/-- The hooks' resource at a pre-image boot: the hook keys of some data holding no consistent index, term, raft
term or claim key. -/
def bkPrePk (γB : BNames) (P : BParams) : IProp GF :=
  iprop(∃ S : Data, hkOwn γB (hkData P S) ∗
    ⌜metaIs S (W64 0, W64 0) ∧ metaRaftTermOf S = none ∧
      dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = none⌝)

/-- The indexer save's certificate: the save left no consistent index. -/
def bkPreSaveHk (S : Data) : IProp GF :=
  iprop(⌜dget S go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = none⌝)

/-- **The indexer's save at a zero consistent index** (`hard_save_run` at `m0 = (0, 0)`, without the backend): the
save's writers are demanded only at a nonzero index, which the index invariant excludes. -/
theorem bkPreSave_run
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (P : BParams) (hP : ciKeys P) (hH : storage.hooksParams P)
    (hCl : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (cil : Loc) (γci : CINames) (γB : BNames) (b t : Loc) (st0 : BSess) (stop0 : Bool) (m0u u0 : Nat) :
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isCI cil γci (fun k t rt => iprop(⌜k = W64 0 ∧ t = W64 0 ∧ rt = W64 0⌝)) ∗
      inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci (W64 0))) ⊢
      {{ batchLocked γB P b st0 ∗ bkPrePk γB P ∗ iprop(True) ∗
          (fun _ => iprop(True)) (rbData P st0.S) ∗ ⌜hookPre P st0⌝ ∗ payIn γB st0 stop0 m0u u0 }}
        (App (Val #(methods (go.GoType.PointerType cindex.consistentIndex.ty) go!"UnsafeSave" #cil))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γB P b st' ∗ bkPrePk γB P ∗ iprop(True) ∗
          (fun _ => iprop(True)) (rbData P st'.S) ∗ □ bkPreSaveHk st'.S ∗
          payIn γB st0 stop0 m0u u0 ∗ ⌜hookSaveStep P st0 st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hcpkg, #Hci, #HciInv⟩ %Φs ⟨Hl0, HPk0, -, -, %Hpre0, Hpay0⟩ HΦs
  iunfold bkPrePk at HPk0
  icases HPk0 with ⟨%S1, Hhk1, %hm1⟩
  icases batchLocked_hk γB P b st0 (hkData P S1) $$ [$Hl0 $Hhk1] with ⟨Hl0, Hhk1, %heq1⟩
  have hmS : metaIs st0.S (W64 0, W64 0) := metaIs_of_hkData hP heq1 hm1.1
  have hrtS : metaRaftTermOf st0.S = none := by
    rw [← hm1.2.1]; exact metaRaftTermOf_of_hkData hP heq1
  have hclS : dget st0.S go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = none := by
    have h1 : (hkData P st0.S).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) =
        (hkData P S1).lookup (go_etcd_io.etcd.server.v3.storage.schema.metaName,
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) := by rw [← heq1]
    simp only [hkData_lookup, hCl, ↓reduceIte] at h1
    exact h1.trans hm1.2.2
  ihave Hhk1' : hkOwn (GF := GF) γB (hkData P st0.S) $$ [Hhk1]
  · rw [← heq1]; iexact Hhk1
  iapply fupd_wp
  imod token_alloc (GF := GF) with ⟨%γi, Hti⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htt⟩
  imod token_alloc (GF := GF) with ⟨%γr, Htr⟩
  imodintro
  ihave HTM0 : hookTM γB P b st0 γi γt γr (W64 0, W64 0) none $$ [Hl0 Hhk1']
  · iunfold hookTM
    iexists st0, false, false, false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hl0 Hhk1'
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨hmS, hrtS, trivial, hookRun_refl P st0, fun _ _ _ => trivial⟩
  iapply (hSave cil γci (fun k t rt => iprop(⌜k = W64 0 ∧ t = W64 0 ∧ rt = W64 0⌝))
      (btIface t) (hookTM γB P b st0 γi γt γr) (token γi) (token γt) (token γr)
      (W64 0, W64 0) none)
      $$ [$Hcpkg $Hci $HTM0 $Hti $Htt $Htr]
  imod inv_acc bhCiN_sub_ci $$ HciInv with ⟨Hidx, Hcl⟩
  ihave Hidx' : iprop(▷ ciIdx γci (W64 0)) $$ [Hidx]
  · inext; icases Hidx with (H | H) <;> iexact H
  imod Hidx' with Hidx
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ _ from LawfulSet.empty_subset)) with Hmc
  imodintro
  iexists (W64 0)
  iframe Hidx
  iintro Hidx
  imod Hmc with -
  imod Hcl $$ [Hidx] with -
  · inext; ileft; iexact Hidx
  imodintro
  isplitr; · ipureintro; intro h; exact absurd rfl h
  isplitr; · iintro !> %h; exact absurd rfl h
  iintro %tv %rtv - - HTM
  iunfold hookTM at HTM
  icases HTM with ⟨%st1, %ui, %ut, %ur, Hl1, Hhk1, -, -, -, %Hmf⟩
  obtain ⟨hma, hrt1, hcl1, hrun1, hz1⟩ := Hmf
  have hma' : metaAfterSave (W64 0, W64 0) (W64 0) tv = (W64 0, W64 0) := by simp [metaAfterSave]
  have hrt' : rtAfterSave none (W64 0) rtv = none := by simp [rtAfterSave]
  rw [hma'] at hma hz1; rw [hrt'] at hrt1 hz1
  have heqS : st1.S = st0.S := hz1 rfl rfl rfl
  have hsz : storage.saveAtZero st0 st1 := fun _ _ _ => heqS
  iapply HΦs
  iexists st1
  iframe Hl1 Hpay0
  isplitl [Hhk1]
  · iunfold bkPrePk
    iexists st1.S
    iframe Hhk1
    ipureintro; exact ⟨hma, hrt1, hcl1.trans hclS⟩
  isplitr
  · imodintro; iunfold bkPreSaveHk; ipureintro; rw [hma.1]; rfl
  ipureintro; exact hookSaveStep_of_run hH ⟨hrun1, hsz⟩

/-- The gate and the commit certificate of the pre-image boot: the data is a pre-image. -/
abbrev bkPreGate (S : Data) : IProp GF := iprop(⌜bkImage.bkPreImage S⌝)

/-- **The guarded hook contract at the pre-image gate** (codex-1 #92 7700710647): `OnPreCommitUnsafe.specG` at
`R := False` (the dirty-backend premise is vacuous, so the hook's data is the save's, `st' = st1`), with the zero save
`bkPreSave_run` (its certificate: no consistent index on `st1`). The save is inert there (`saveAtZero` with the gate's
absent term keys), so the hook leaves the data as it found it: the gate holds after, and the commit certificate is the
pre-image. -/
theorem bkPreHooksOkG
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specG (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (P : BParams) (hP : ciKeys P) (hH : storage.hooksParams P)
    (hCl : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (bh cil lgh : Loc) (γci : CINames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooksG iprop(False) bh ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩ lgh ∗
      isCI cil γci (fun k t rt => iprop(⌜k = W64 0 ∧ t = W64 0 ∧ rt = W64 0⌝)) ∗
      inv bhCiN iprop(ciIdx γci (W64 0) ∨ ciIdx γci (W64 0)) ⊢
      hooksOkG (fun _ => bkPreGate) P (fun _ => iprop(True)) (fun γB => bkPrePk γB P)
        (storage.hooksIface bh) (fun _ _ => iprop(True)) (fun _ => bkPreGate) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #HciInv⟩
  iunfold hooksOkG
  iintro !> %γB %b %t #Hb #Ht
  unfold hooksSpecHG
  iright
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr; · ipureintro; exact ⟨rfl, Or.inl (by unfold go_etcd_io.etcd.server.v3.storage.BackendHooks.ty; rfl)⟩
  iintro !> %st %stop %m %u %Φ !> ⟨HG, Hl, HPk, -, %Hpre, Hpay⟩ HΦ
  icases HG with %HG
  iapply (hOn iprop(False) γB P iprop(True) (bkPrePk γB P) (fun _ => iprop(True)) (fun _ => iprop(True))
      bkPreSaveHk b t bh ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩ lgh st
      iprop(True) iprop(True) stop m u hH) $$ [Hl HPk Hpay]
  · iframe Hspkg Hbpkg Hsch Hh Ht Hl HPk Hpay
    isplitr
    · inext
      iunfold saveReq
      iintro !> %st0 %stop0 %m0u %u0
      iapply (bkPreSave_run hSave P hP hH hCl cil γci γB b t st0 stop0 m0u u0) $$ [$Hcpkg $Hci $HciInv]
    isplitr
    · inext; iintro !> #HF; iexfalso; iexact HF
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, HPk, -, -, ⟨%st1, #HHs, %hz, Hd, %Hst1⟩, Hpay, %Hst⟩
  icases Hd with (%he | #HF)
  · subst he
    iunfold bkPreSaveHk at HHs
    icases HHs with %hci
    have hS : st'.S = st.S :=
      hz hci (bkPreImage_dgetSel HG _ _) (bkPreImage_dgetSel HG _ _)
    iapply HΦ
    iexists st'
    iframe Hl HPk Hpay
    isplitr; · ipureintro; rw [hS]; exact HG
    isplitr; · imodintro; ipureintro; rw [hS]; exact HG
    ipureintro; exact Hst
  · iexfalso; iexact HF

open Classical in
/-- **The commit consumer at the pre-image gate**: the commit receives the pre-image from the hook's certificate
(`□ bkPreGate S`, the timer's commit included), and the last image is a pre-image (seeded from `D0`), so the caller's
step on pre-images (`kbStageB_pre_step`) is the commit law, at every boot count. -/
theorem bkPreCmtLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) :
    □ (∀ (Dl Dn S : Data), ⌜bkImage.bkPreImage S ∧ bkImage.bkPreImage Dn⌝ -∗
        KB Dl Dn -∗ |==> KB (if S = Dn then Dl else Dn) S) ⊢
      cmtLastLawR γ P W Pk Pr KB bkPreGate bkPreGate := by
  iintro #Hstep
  iunfold cmtLastLawR
  iintro !> %Dl %Dn %S %X HK %hDn Ho HPr %hS
  imod Hstep $$ %Dl %Dn %S [] HK with HK
  · ipureintro; exact ⟨hS, hDn⟩
  imodintro
  iframe HK Ho HPr
  ipureintro; exact hS

/-- `rt_hardView` over the guarded reader (`UnsafeRange.specG`, MetaSnapLaw's `rtUR_heldG`). -/
private theorem rt_hardViewG (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γB : BNames) (P : BParams) (hci : ciKeys P) (m0 : MetaCI)
    (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (kn : GoString) (sel : MetaCI → w64) (hks : keySel kn sel) (Acc : MetaCI → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG G γB P W Pk b (fun _ => iprop(True)) ∗ bF go!"readTx" b ↦□ rt ⊢
      metaRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩ kn sel
        (⊤ \ ↑bhHkcN) (hardView γB m0) Acc (mvcc.rtTok γB P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  unfold metaRangeSpec
  iintro %bk %key %Φ #HM #Hkey Ht HAU
  iunfold mvcc.rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (rtUR_heldG hUR G γB P W Pk b rt rtx rv qo bk mvcc.metaBI key slice.nil kn []
      DFrac.discard DFrac.discard (W64 0) (by simp) (Or.inl (by simp [rangeLimit])) hci.1 (fun _ => iprop(True)))
      $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil] as %ks %vs ⟨Hh, Ho, -, -, Hout⟩
  icases rtHeldN_wf γB P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  icases rtHeldN_fkRd γB P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  ihave %HhR := fkRd_hkRdV γB P rv $$ Hfk
  unfold readAU
  imod HAU with ⟨%m, Hv, Hcl⟩
  iunfold hardView at Hv
  icases Hv with ⟨%em, %d, Hd, %hkm⟩
  subst em
  icases rtHeldN_hkc γB P b rtx rv d $$ [$Hh $Hd] with ⟨Hh, Hd, %ed⟩
  subst ed
  have hv := vOf_meta_sel hci hks HhR hkm
  imod Hcl $$ [Hd] with HΨ
  · iunfold hardView; isplitr; · ipureintro; rfl
    iexists (hkData P rv.1); iframe Hd; ipureintro; exact hkm
  irevert Hout
  rw [rtRange_single P rv mvcc.metaBI kn (W64 0) hci.1 HrW, hv]
  unfold encMeta
  by_cases h0 : sel m = W64 0
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨-, #Hvs⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh Ho]
    · simp only [metaValsA, ↓reduceIte]; iexact Hvs
    · iunfold mvcc.rtTok; iframe
  · simp only [h0, ↓reduceIte]
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs kn (u64Be (sel m)) $$ Hout with ⟨%ksl, %vsl, -, -, #Hvs, #Hrv1⟩
    iapply HΨ $$ %ks %vs
    isplitr [Hh Ho]
    · simp only [metaValsA, h0, ↓reduceIte]
      iexists vsl
      iframe Hvs
      imodintro; imodintro
      iintro ⟨HA, Ht⟩
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      icases rtHeldN_read γB P b rtx rv qo vsl (u64Be (sel m)) $$ [$Hh $Ho $Hrv1] with ⟨%dq, Hs, Hback⟩
      iexists dq
      iframe Hs
      iintro Hs
      icases Hback $$ Hs with ⟨Hh, Ho⟩
      iframe HA
      iunfold mvcc.rtTok; iframe Hh Ho
    · iunfold mvcc.rtTok; iframe

/-- `hardMetaBackend` over the guarded backend. -/
private theorem hardMetaBackendG (hRT : backend.backend.ReadTx.specG (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.specG (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.specG (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (G : Data → IProp GF) (γB : BNames) (P : BParams) (hci : ciKeys P) (m0 : MetaCI) (W Pk : IProp GF) (b : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG G γB P W Pk b (fun _ => iprop(True)) ⊢
      isMetaBackend (rsbBe b) (⊤ \ ↑bhHkcN) (hardView γB m0) (metaSlot γB P b) iprop(False) := by
  iintro ⟨#Hbpkg, #Hschpkg, #Hb⟩
  iunfold isMetaBackend
  iexists #b
  isplitr; · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply (hRT G γB P W Pk (fun _ => iprop(True)) b) $$ [$Hbpkg $Hb] as %rt #Hrtf
  iapply HΦ
  isplitr
  · iunfold metaReadTx
    iintro !> %Φ' !> HRT HΦ'
    iunfold metaSlot at HRT
    icases HRT with ⟨Hrd, Ho⟩
    wp_apply (hRL G γB P W Pk (fun _ => iprop(True)) b rt rdOpen) $$ [$Hbpkg $Hb $Hrtf $Hrd $Ho]
      as ⟨%rtx, %rv, Hh, Ho⟩
    iunfold rtHeld at Hh
    icases Hh with ⟨%nm, Hh⟩
    iapply HΦ'
    iexists (mvcc.rtTok γB P b rtx nm rv rdOpen)
    isplitl [Hh Ho]; · iunfold mvcc.rtTok; iframe
    isplitr
    · iunfold metaReader
      isplitr
      · iintro !>
        iapply rt_hardViewG hUR hID hName hSafe G γB P hci m0 W Pk b rt rtx rv rdOpen _ Prod.fst
          (Or.inl ⟨rfl, rfl⟩) (fun _ => iprop(True)) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
      · iintro !>
        iapply rt_hardViewG hUR hID hName hSafe G γB P hci m0 W Pk b rt rtx rv rdOpen _ Prod.snd
          (Or.inr ⟨rfl, rfl⟩) (fun _ => iprop(True)) $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    isplitr
    · iintro !>
      iapply rt_svRangePG hUR hID hName hSafe G γB P hci W Pk b rt rtx rv rdOpen (fun _ => iprop(True))
        $$ [$Hbpkg $Hschpkg $Hb $Hrtf]
    · iintro !> %Φ'' !> Ht HΦ''
      iunfold mvcc.rtTok at Ht
      icases Ht with ⟨Hh, Ho⟩
      ihave Hh := rtHeld_intro γB P b rtx rv $$ Hh
      wp_apply (hRU G γB P W Pk (fun _ => iprop(True)) b rt rtx rv) $$ [$Hbpkg $Hb $Hrtf $Hh] as Hrd
      iapply HΦ''
      iunfold metaSlot; iframe Hrd Ho
  isplitr
  · iunfold metaReader
    isplitr
    · iintro !>; unfold metaRangeSpec; iintro %_ %_ %_ _ _ H _; iexfalso; iexact H
    · iintro !>; unfold metaRangeSpec; iintro %_ %_ %_ _ _ H _; iexfalso; iexact H
  · ipureintro; rfl

/-- `CreateMetaBucket` keeps a pre-image: it creates the empty meta bucket. -/
theorem bkPreImage_create {st : BSess} (h : bkImage.bkPreImage st.S) :
    bkImage.bkPreImage (st.create mvcc.metaBI).S := by
  unfold BSess.create; simp only [mvcc.metaBI]
  rcases h with he | he
  · rw [he]; exact Or.inr (by simp)
  · rw [he]; exact Or.inr (by simp)

end hardPre

section hardPreProof
open go_etcd_io.etcd.server.v3.etcdserver.cindex
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- `hardHkcLaw` at the pre-image's hooks resource `bkPrePk`. -/
private theorem bkPreHkcLaw (γB : BNames) (P : BParams) (hP : ciKeys P) :
    hardHkcInv (GF := GF) γB (W64 0, W64 0) ⊢ hkcLaw γB P iprop(True) (bkPrePk γB P) := by
  iintro #Hinv
  iunfold hkcLaw
  iintro !> %C %S %X %R Hc Ho HR -
  iunfold obsInX at Ho
  icases Ho with ⟨HW, HPk, Hv, Hd, Hh, Hr, Hf⟩
  iunfold bkPrePk at HPk
  icases HPk with ⟨%S', Hh', %hm'⟩
  iunfold hkOwn at Hh Hh'
  ihave %heq := ghostVar_agree γB.hkd _ _ _ _ $$ Hh Hh'
  have hmS : metaIs S (W64 0, W64 0) := metaIs_of_hkData hP heq.symm hm'.1
  have hkm : hkMetaIs (hkData P S) (W64 0, W64 0) := hkMetaIs_of_metaIs hP hmS
  iunfold hardHkcInv at Hinv
  imod inv_acc bhHkcN_sub_hkcMask $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with ⟨%d, Hd0, -⟩
  iunfold hkcOwn at Hc Hd0
  imod ghostVar_update_halves (hkData P S) γB.hkc _ _ $$ Hc Hd0 with ⟨Hc, Hd0⟩
  imod Hclose $$ [Hd0] with -
  · inext; iexists (hkData P S); iunfold hkcOwn; iframe Hd0; ipureintro; exact hkm
  imodintro
  iframe HR
  isplitl [Hc]; · iunfold hkcOwn; iexact Hc
  iunfold obsInX
  iframe HW Hv Hd Hr Hf
  isplitr [Hh]
  · iunfold bkPrePk
    iexists S'
    iunfold hkOwn
    iframe Hh'
    ipureintro; exact hm'
  · iunfold hkOwn; iexact Hh

open Fs in
/-- `syncBackendDir` keeps the open's output (copy of `BootstrapBackendFirstSel`'s private
`firstSel_wp_syncBackendDir_out`, `bootstrapBackend.lean`'s `wp_syncBackendDir_out`, both in proof-tier modules). -/
private theorem hardPre_wp_syncBackendDir_out (hSBD : syncBackendDir.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : cfg.DataDir'.length < 2 ^ 60)
    {γ : BNames} {P : BParams} {W Pk : BNames → IProp GF} {nf : Bool}
    {Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF} {i0 : Fs.Ino} {md : BModeF HasLC.hasLC GF}
    {Pr : BNames → GMap GoString BktData → IProp GF} {Hk : BNames → Data → IProp GF} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.syncBackendDir)) (Val #cfg))
    {{ RET #GoInterface.nil; storage.openOutM (config.backendPathOf cfg.DataDir') γ P W Pk nf Qo i0 md Pr Hk }} := by
  iintro %Φ ⟨#Hpkg, Hout⟩ HΦ
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · cases md with
    | plain =>
      isimp only [storage.openOutM, backend.bPath, onFs_none hfs] at Hout
      icases Hout with ⟨Hf, -⟩; iexfalso; iexact Hf
    | crash KB IC Out gic gout γt gq hc1 hc2 =>
      isimp only [storage.openOutM, onFs_none hfs] at Hout
      icases Hout with ⟨-, -, Hf, -⟩; iexfalso; iexact Hf
  obtain ⟨Sio, hino, hpS, hs1, hs2⟩ := nex.ok
  have hne : Fs.FsNoErrOn (· = config.snapDirOf cfg.DataDir') := ⟨Sio, hino, hs1, hs2, fun p _ => hpS p⟩
  imod osLogLb_0 with #Hlb
  cases md with
  | plain =>
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF] at Hout
    icases Hout with ⟨⟨%i, Hbi, %R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hn⟩, Hopt⟩
    obtain ⟨hpath, hb, hi, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, backend.bPath, onFs_some hfs, backend.nameAtF]
    iframe Hopt; iexists i; iframe Hbi
    iexists R, config.snapDirOf cfg.DataDir', b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hn; ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  | crash KB IC Out gic gout γt gq hc1 hc2 =>
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF] at Hout
    icases Hout with ⟨Hck, Hqo, ⟨%j, %b, %R, %d, %dq, %qc, %hp, #Hinv, #Hsh, Hp, Hcp⟩, Hino⟩
    obtain ⟨hpath, hb, hfit⟩ := hp
    have hd := snap.backendPath_dir hb hpath; subst hd
    have hfd : Fs.PathFits (config.snapDirOf cfg.DataDir') :=
      Fs.pathFits_of_child (by rw [← hpath]; exact hfit)
    wp_apply (hSBD cfg R j dq qc 0 hdd hne hfd) $$ [$Hpkg $Hinv $Hsh $Hp $Hcp $Hlb] as ⟨Hp, Hcp, -⟩
    iapply HΦ
    isimp only [storage.openOutM, onFs_some hfs, backend.nameDirF]
    iframe Hck Hqo Hino
    iexists j, b, R, config.snapDirOf cfg.DataDir', dq, qc
    iframe Hinv Hsh Hp Hcp; ipureintro; exact ⟨hpath, hb, hfit⟩

open Classical in
/-- **`bootstrapBackend(cfg, true)` for a torn/hard-stop first-start WAL over a pre-image backend** (W02 case 1;
newest WAL snapshot `(0, 0)`). `bootstrapBackend.specHard` with the pre-image `D0` (`bkImage.bkPreImage`) in place of
an existing backend at `m0`: either `Exist` result, and the caller's commit step only on pre-images (`kbStageB`'s
at `n = 0` too: the code's commits keep a pre-image). -/
abbrev bootstrapBackend.specHardPre (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (D0 : Data) (Fx : IProp GF) (XE : Bool → IProp GF)
    (KB IC : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (Out : Data → IProp GF) (gic gout γt gq : GName)
    (Qu0 Qc0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF),
    cfg.DataDir'.length < 2 ^ 60 → cfg.DedicatedWALDir' ≠ [] →
    bootCfgOk cfg → storage.dbOpensOk → bkImage.bkPreImage D0 →
    ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ XE b }}) →
    let md0 : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl (fun _ _ => inferInstance);
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        WPre ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qu0 Qc0 P W Pk md0) ∗
        □ (∀ (Dl Dn S : Data), ⌜bkImage.bkPreImage S ∧ bkImage.bkPreImage Dn⌝ -∗
            KB Dl Dn -∗ |==> KB (if S = Dn then Dl else Dn) S) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ WPost ∗
          ∃ (bk : bootstrappedBackend) (co : Option CSC),
            bkl ↦ bk ∗ ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩) }}

open Classical in
/-- `specHardPre` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `specHardPre` (p2-su-err). -/
abbrev bootstrapBackend.specHardPreErr (Er : GoInterface → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] [go.BasicIntoValInj]
    (D0 : Data) (Fx : IProp GF) (XE : Bool → IProp GF)
    (KB IC : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (Out : Data → IProp GF) (gic gout γt gq : GName)
    (Qu0 Qc0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF),
    cfg.DataDir'.length < 2 ^ 60 → cfg.DedicatedWALDir' ≠ [] →
    bootCfgOk cfg → storage.dbOpensOk → bkImage.bkPreImage D0 →
    ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; Fx ∗ XE b }}) →
    let md0 : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl (fun _ _ => inferInstance);
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        WPre ∗ Fx ∗
        (Fx -∗ £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qu0 Qc0 P W Pk md0) ∗
        □ (∀ (Dl Dn S : Data), ⌜bkImage.bkPreImage S ∧ bkImage.bkPreImage Dn⌝ -∗
            KB Dl Dn -∗ |==> KB (if S = Dn then Dl else Dn) S) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        Er err ∨
        (⌜err = GoInterface.nil⌝ ∗ WPost ∗
          ∃ (bk : bootstrappedBackend) (co : Option CSC),
            bkl ↦ bk ∗ ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩) }}

open Classical in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- `bootstrapBackend.wp_proofHardPre` for any predicate of the error (p2-su-err). -/
theorem bootstrapBackend.wp_proofHardPreErr (Er : GoInterface → IProp GF) [hA : ErrAny Er]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInG (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specG (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.specG (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.specG (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.specG (GF := GF) (hG := hG))
    (hRUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : vseZeroErr Er cfg.Logger' cfg.DedicatedWALDir' WPre WPost)
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hPSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.specErr Er (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specHardPreErr Er (GF := GF) (hG := hG) cfg WPre WPost := by
  intro _ _ _ D0 Fx XE KB IC _ Out gic gout γt gq Qu0 Qc0 hdd hdne hcfg hdbo hpre hExH md0
  wp_start as ⟨#Hzlg, #Hfg, #Hvoff, HWpre, Hfile, HnewF, #Hcmt⟩
  wp_auto
  wp_apply (lc := 2) wp_with_defer as %defer defer
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  ihave #Hcfgpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  wp_apply (hBP cfg_ptr DFrac.discard cfg.DataDir' hdd) $$ [$Hcfgpkg $DataDirF] as -
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  wp_apply hExH $$ [$Hfupkg $Hfile] as %beE ⟨Hfile, -⟩
  (try wp_auto)
  ihave #Hcipkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_apply (hNCI GoInterface.nil (fun k t rt => iprop(⌜k = W64 0 ∧ t = W64 0 ∧ rt = W64 0⌝)))
    $$ [$Hcipkg] as %cil %γci ⟨#HisCI, Hidx, Happ, Hown, Hrt⟩
  imod inv_alloc bhCiN ⊤ iprop(ciIdx γci (W64 0) ∨ ciIdx γci (W64 0)) $$ [Hidx] with #HciInv
  · inext; ileft; iexact Hidx
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_apply (hNBH iprop(False) cfg.Logger' ⟨go.GoType.PointerType cindex.consistentIndex.ty, #cil⟩) $$ [$Hspkg]
    as %bh #Hbh
  (try wp_auto)
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  have hlim0 := hcfg.2.1
  have hlim1 := hcfg.2.2.1
  obtain ⟨_, hciK, hhP, hWf, _⟩ :=
    bootKB_P (Classical.ofNonempty) null Classical.ofNonempty (storage.openLimit cfg) hlim0 hlim1
  let P := bootP (storage.openLimit cfg)
  have hclP : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    simp [P, bootP, BParams.hk]; decide
  have hm0 : metaIs D0 (W64 0, W64 0) := bkPreImage_metaIsSel hpre
  have hsv0 : mvcc.svKeyOk D0 := bkImage.svKeyOk_of_preImage hpre
  ihave #Hhooks := bkPreHooksOkG hOn hSave P hciK hhP hclP bh cil cfg.Logger' γci
    $$ [$Hspkg $Hbpkg $Hschpkg $Hcipkg $Hbh $HisCI $HciInv]
  -- `storage.OpenBackend(cfg, beHooks)` under the gate, `K` carrying the hook-cache invariant and the fresh tokens
  let K : BNames → IProp GF := fun γB => iprop(hardHkcInv γB (W64 0, W64 0) ∗ backend.bFresh γB)
  wp_apply (hOB (fun _ => bkPreGate) cfg (storage.hooksIface bh) P D0 (fun _ => iprop(True)) (fun γB => bkPrePk γB P)
      K md0 Qu0 Qc0 (fun _ _ => iprop(True)) (fun _ => bkPreGate))
      $$ [Hfile HnewF Hlc1] as %b %γB %io ⟨Hnew, #HhkAt, #Hbfile, Hpath⟩
  · isplitl [Hfile HnewF Hlc1]
    · iapply HnewF $$ Hfile Hlc1
    iunfold storage.openPreRG
    iframe Hfg Hhooks Hvoff Hzlg
    isplitr
    · ipureintro; exact ⟨hdbo, hcfg.1, bootP_WfAt hWf hm0 hsv0, rfl, hdd⟩
    iintro %i0 %γ ⟨Hhk, Hhc, Hbf⟩
    have hkm0 : hkMetaIs (hkData P D0) (W64 0, W64 0) := hkMetaIs_of_metaIs hciK hm0
    imod inv_alloc bhHkcN ⊤ iprop(∃ d : GMap (GoString × GoString) GoString, hkcOwn γ d ∗
        ⌜hkMetaIs d (W64 0, W64 0)⌝) $$ [Hhc] with #HhkcInv0
    · inext; iexists (hkData P D0); iframe Hhc; ipureintro; exact hkm0
    ihave #HhkcInv : hardHkcInv (GF := GF) γ (W64 0, W64 0) $$ []
    · iunfold hardHkcInv; iexact HhkcInv0
    ihave #HhkcL := bkPreHkcLaw γ P hciK $$ HhkcInv
    ihave #Hcl := bkPreCmtLaw γ P iprop(True) (bkPrePk γ P) (fun _ => iprop(True)) KB $$ Hcmt
    imodintro
    isplitr; · itrivial
    isplitl [Hhk]
    · iunfold bkPrePk; iexists D0; iframe Hhk
      ipureintro; exact ⟨hm0, bkPreImage_rkSel hpre, bkPreImage_dgetSel hpre _ _⟩
    isplitl [Hbf]
    · dsimp only [K]; iframe HhkcInv Hbf
    isplitr
    · simp only [md0, BModeF.at, kbIcMR]
      iexists bkPreGate
      isplitr; · ipureintro; intro _; infer_instance
      isplitr; · ipureintro; exact hpre
      iintro !> -
      iapply cmtLastLawRLC_of_cmtLastLawR
      iexact Hcl
    isplitr; · itrivial
    isplitr; · ipureintro; exact hpre
    iexact HhkcL
  (try wp_auto)
  iunfold backend.newPostKMGIn at Hnew
  icases Hnew with ⟨#HnBS, #HnSC, HK, -, -, -, HnRd, -, -, -, -, -⟩
  icases HK with ⟨#HhkcInv, Hbf⟩
  iunfold backend.bFresh at Hbf
  icases Hbf with ⟨Hnwb, Hnop⟩
  icases bOpen_halves γB 1 $$ Hnop with ⟨HoA, HoB⟩
  have hwb1 : 1 ≤ backend.wbInit := by unfold backend.wbInit; omega
  icases toks_take γB.wb backend.wbInit 1 hwb1 $$ Hnwb with ⟨-, Hwb1⟩
  ihave #HnB := backend.isBackendSG_isBackendG bkPreGate _ _ _ _ _ _ _ _ $$ HnBS
  ihave #HesPkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  -- `if !beExist { syncBackendDir(cfg) }`: the open's output kept
  generalize hnb : (!beE) = nb
  wp_join iprop("Hpath" ∷ storage.openOutM (config.backendPathOf cfg.DataDir') γB P (fun _ => iprop(True))
      (fun γB => bkPrePk γB P) cfg.UnsafeNoFsync' Qc0 io md0 (fun _ _ => iprop(True)) (fun _ => bkPreGate) ∗
      "err" ∷ err_ptr ↦ GoInterface.nil)
    with [Hpath err] as ⟨Hpath, err⟩
  · wp_apply (hardPre_wp_syncBackendDir_out hSBD cfg hdd) $$ [$HesPkg $Hpath] as Hpath
    (try wp_auto)
    wp_join_done
  ihave #Hmb := hardMetaBackendG hRT hRL hRU hRUR hID hName hSafe bkPreGate γB P hciK (W64 0, W64 0) iprop(True)
    (bkPrePk γB P) b $$ [$Hbpkg $Hschpkg $HnB]
  wp_apply (hard_wp_ci_reset hSB cil γci (W64 0, W64 0) GoInterface.nil (rsbBe b))
    $$ [$Hcipkg $HisCI $HciInv $Hown $Hrt] as ⟨Hown, Hrt⟩
  (try wp_auto)
  wp_apply (hBT bkPreGate γB P iprop(True) (bkPrePk γB P) (fun _ => iprop(True)) b) $$ [$Hbpkg $HnB] as %t #Ht
  wp_apply (hCMB bkPreGate γB P iprop(True) (bkPrePk γB P) (fun _ => iprop(True)) b t (1 : Qp).half hciK.1
      hciK.2.2.2.2.2.2.1)
    $$ [$Hschpkg $HnB $Ht $HoA Hwb1] as HoA
  · isplitl [Hwb1]
    · iunfold backend.wbTok; iexact Hwb1
    · iintro !> %st %Hg; ipureintro; exact bkPreImage_create Hg
  (try wp_auto)
  have hdf := hcfg.2.2.2.1
  wp_if_destruct
  rotate_left
  · exact absurd hdf Hif
  ihave HoAB := (backend.bOpen_add (GF := GF) γB (1 : Qp).half (1 : Qp).half).2 $$ [HoA HoB]
  · iframe HoA HoB
  rw [Qp.half_add_half]
  icases (backend.bOpen_one_pool γB).1 $$ HoAB with ⟨Hoh, Hop, Hos⟩
  have hstk : 1 ≤ backend.rdStockN := by have := backend.rdStockN_val; omega
  icases (backend.bigSepL_replicate_pred _ _ hstk).1 $$ Hos with ⟨Hos, HoM⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HnRd with ⟨-, HrdM⟩
  ihave Hsl : metaSlot (GF := GF) γB P b $$ [HrdM HoM]
  · iunfold metaSlot; iframe HrdM HoM
  wp_apply (hard_wp_ci_get hCIg cil γci γB P b (W64 0, W64 0))
    $$ [$Hcipkg $HisCI $HciInv $HhkcInv $Hmb $Hown $Hrt $Hsl] as ⟨Hown, Hrt, Hsl⟩
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  wp_apply hU64 as %f0 -
  wp_apply wp_slice_literal
  isplitr; · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hzlg
  (try wp_auto)
  wp_apply (recoverSnapshot.wp_proofHard Er cfg WPre WPost hWALDir hVSE hNSE hGT hGI hClone hMGI hPSize hCSS
      hU64 hInt hStr hInfo hRSB hSB hCIg b bh cil γci γB P (W64 0, W64 0) hdd hdne beE (fun _ => rfl))
    $$ [$HesPkg $Hzlg $HWpre $HisCI $HciInv $HhkcInv $Hmb $Hown $Hrt $Hsl]
    as %sn %be' %err' ⟨HWpost, Hsl, Hr⟩
  (try wp_auto)
  ihave #Hcr := backend.commitReq_trueG (GF := GF) bkPreGate γB P (bkPrePk γB P) (bkPrePk γB P) iprop(True) b
    (Pr := fun _ => iprop(True)) (Hk := bkPreGate)
  icases Hr with (⟨He, %Hbe'⟩ | ⟨⟨%Herr, %Hbe'⟩, %co, Hsn⟩)
  · subst Hbe'
    ihave %Herr := hA.ne _ $$ He
    cases err' with
    | nil => exact absurd rfl Herr
    | ok ei =>
    (try wp_auto)
    iunfold metaSlot at Hsl
    icases Hsl with ⟨-, HoM⟩
    ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
    · iframe Hos HoM
    ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
    · iframe Hoh Hop Hos
    wp_apply (hClose bkPreGate γB P iprop(True) (bkPrePk γB P) (bkPrePk γB P) iprop(True)
        (fun _ => iprop(True)) bkPreGate b iprop(True) iprop(True) (md0.at io).tagOf)
      $$ [Hop1] as %ec -
    · iframe HnBS HnSC Hop1 Hcr
    (try wp_auto)
    iapply HΦ
    ileft
    iexact He
  · subst Herr Hbe'
    (try wp_auto)
    cases beE
    · (try wp_auto)
      iapply HΦ
      iright
      isplitr; · ipureintro; rfl
      iframe HWpost
      iexists _, co
      iframe «$r0» Hsn
    (try wp_auto)
    ihave #HmSz := backend.metricsInv_of_isBackendG bkPreGate γB P iprop(True) (bkPrePk γB P) b
      (fun _ => iprop(True)) $$ HnB
    wp_apply (hSize b) $$ [$Hbpkg $HmSz] as %s1 -
    wp_apply (hSIU bkPreGate γB P iprop(True) (bkPrePk γB P) (fun _ => iprop(True)) b) $$ [$Hbpkg $HnB] as %s2 -
    (try wp_auto)
    wp_apply hI64 as %f1 -
    wp_apply hHB as %str1 -
    wp_apply hStr as %f2 -
    wp_apply hI64 as %f3 -
    wp_apply hHB as %str2 -
    wp_apply hStr as %f4 -
    wp_apply wp_slice_literal
    isplitr; · ipureintro; rfl
    iintro %fsl2 -
    wp_auto
    wp_apply hInfo
    · iexact Hzlg
    (try wp_auto)
    iunfold isMetaBackend at Hmb
    icases Hmb with ⟨%bi, %Hbi, #HRTx⟩
    cases Hbi
    wp_apply HRTx as %rtv ⟨#Hrtx, -⟩
    wp_apply (hVal cfg.Logger' rtv (⊤ \ ↑bhHkcN) (hardView γB (W64 0, W64 0)) (metaSlot γB P b))
      $$ [$Hschpkg $Hzlg $Hrtx $Hsl] as %ev ⟨Hsl, Hev⟩
    · iapply hardView_metaViewOpen γB (W64 0, W64 0) $$ HhkcInv
    (try wp_auto)
    cases ev with
    | ok ei =>
      (try wp_auto)
      wp_apply hZE as %fe -
      wp_apply wp_slice_literal
      isplitr; · ipureintro; rfl
      iintro %fsl3 -
      wp_auto
      wp_apply hErr
      · iexact Hzlg
      (try wp_auto)
      iunfold metaSlot at Hsl
      icases Hsl with ⟨-, HoM⟩
      ihave Hos := (backend.bigSepL_replicate_pred _ _ hstk).2 $$ [Hos HoM]
      · iframe Hos HoM
      ihave Hop1 := (backend.bOpen_one_pool γB).2 $$ [Hoh Hop Hos]
      · iframe Hoh Hop Hos
      wp_apply (hClose bkPreGate γB P iprop(True) (bkPrePk γB P) (bkPrePk γB P) iprop(True)
          (fun _ => iprop(True)) bkPreGate b iprop(True) iprop(True) (md0.at io).tagOf)
        $$ [Hop1] as %ec2 -
      · iframe HnBS HnSC Hop1 Hcr
      (try wp_auto)
      iapply HΦ
      ileft
      iapply errOrNil_ne Er _ (by simp) $$ Hev
    | nil =>
      (try wp_auto)
      iapply HΦ
      iright
      isplitr; · ipureintro; rfl
      iframe HWpost
      iexists _, co
      iframe «$r0» Hsn

open Classical in
/-- `bootstrapBackend.wp_proofHard`'s walk over the guarded specs at the pre-image gate `bkPreGate` (never released):
the hook `bkPreHooksOkG`, the commit `bkPreCmtLaw`, the reads `hardMetaBackendG`. -/
theorem bootstrapBackend.wp_proofHardPre
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost : IProp GF)
    (hBP : config.ServerConfig.BackendPath.spec (GF := GF) (hG := hG))
    (hNCI : NewConsistentIndex.spec (GF := GF) (hG := hG))
    (hNBH : storage.NewBackendHooks.specG (GF := GF) (hG := hG))
    (hOB : storage.OpenBackend.specInG (GF := GF) (hG := hG))
    (hSB : consistentIndex.SetBackend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.specG (GF := GF) (hG := hG))
    (hCMB : schema.CreateMetaBucket.specG (GF := GF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specG (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.specG (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.specG (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.specG (GF := GF) (hG := hG))
    (hRUR : backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (hVSE : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ WPre }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
        (Val #cfg.DedicatedWALDir'))
      {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }})
    (hNSE : newestSnapshotEntry.spec (GF := GF) (hG := hG))
    (hGT : ∀ [go.BasicIntoValInj],
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.spec (GF := GF) (hG := hG))
    (hGI : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG))
    (hClone : proto.CloneWalCs.spec (GF := GF) (hG := hG))
    (hMGI : raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG))
    (hPSize : proto.SizeSnapshot.spec (GF := GF) (hG := hG))
    (hCSS : raftpb.ConfState.String.spec (GF := GF) (hG := hG))
    (hInt : zap.Int'.spec (GF := GF) (hG := hG))
    (hRSB : storage.RecoverSnapshotBackend.spec (GF := GF) (hG := hG))
    (hSize : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSIU : backend.backend.SizeInUse.specG (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hI64 : zap.Int64.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hVal : schema.Validate.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hClose : backend.backend.Close.specG (GF := GF) (hG := hG))
    (hSBD : syncBackendDir.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specHardPre (GF := GF) (hG := hG) cfg WPre WPost :=
  bootstrapBackend.wp_proofHardPreErr errNe cfg WPre WPost hBP hNCI hNBH hOB hSB hBT hCMB hCIg hInfo hU64 hOn hSave hID hName hSafe hRT hRL hRU hRUR hWALDir (vseZeroErr_errNe hVSE) hNSE hGT hGI hClone hMGI hPSize hCSS hInt hRSB hSize hSIU hHB hI64 hStr (schema.Validate.specErr_errNe hVal) hErr hZE hClose hSBD

end hardPreProof


end EtcdGrove
end Perennial

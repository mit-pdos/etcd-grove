module
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ImageStart.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshBeforeNew
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]


/-- After New and before publication, the held metadata still forces
index zero. The parked log and compaction shares identify the initial
store. Its image yields the key and compaction rows even if the rest
buckets are still being initialized. -/
theorem freshHeld_afterNew (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hkvs : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (γs : KVSNames)
    (d : mvcc.KBReal) (ρ : GName) (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (k0 : Nat)
    (hz : γr.raft.ai0 = W64 0) (hlog : γr.kv.log0 = [[], []])
    (lw : GName) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P) (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hp : ∀ b ∈ mvcc.restBuckets, d.P.RB b = true)
    (S : Data) (X : VData) (pd : Option (List mvcc.Change)) (q ql qc : Qp) :
    let Pkh := incomingHeld (freshRtMeta cl none lw) γ π d.P lw Ir Q d.γB
    let R := iprop(obsInX d.γB d.P (mvccW d.gx) Pkh S X ∗ dghostVar lw (DFrac.own q) (none : Option SrvLate) ∗
      ghostVar γs.st ql (mvccStart.log, pd) ∗ ghostVar γs.cr qc mvccStart.crev)
    kvStoreInv kv γm γr on γs ∗ □ SnapshotRow.timer γm d ρ ∗ srvRLogLb γr.raft [] ∗
      srvHk γr k0 (uint.nat π.m0.1) d.P S ∗ R ={E}=∗
      R ∗ (srvRetired ρ ∨ hkSavedRows γr k0 S ∨ ⌜bootWin S⌝) := by
  intro Pkh R
  unfold R
  iintro ⟨Hkv,#Htimer,#HL,#Hhk,Ho,Hun,Hst,Hcr⟩
  icases freshHeld_unpublished cl γ π d.P lw Ir Q d.γB hP hc (mvccW d.gx) S X q $$ [$Ho $Hun] with
    ⟨%hzero,Ho,Hun⟩
  ihave %hsv := obsInX_svKeyOk d (mvccW d.gx) Pkh S X $$ Ho
  imod SnapshotRow.read Hp Hr E ht hkvs hm kv γm γr on γs d ρ Pkh S X ql qc
    mvccStart.log pd mvccStart.crev $$ [$Hkv $Htimer $Hst $Hcr $Ho] with ⟨Hst,Hcr,Ho,Hread⟩
  imodintro
  iframe Ho Hun Hst Hcr
  icases Hread with (#Hret | ⟨%hst,%u,#Hmv⟩)
  · ileft; iexact Hret
  iright
  have hi : metaIdx S = W64 0 := metaIdx_of_metaIs hzero.1
  have ht' : metaTermOf S = W64 0 := by unfold metaTermOf; rw [hzero.1.2]; rfl
  ihave %hr := srvHk_rest_saved γr k0 (uint.nat π.m0.1) d.P S [] hp hz (by rw [hi]; rfl)
    $$ [$Hhk $HL]
  rcases hr with hI | ⟨_,_,_,hw⟩
  · ileft; iunfold hkSavedRows
    isplitr
    · iexists ([] : List EntryModel), u
      have hmod : kvModel γr.kv [] = mvccStart.log := hlog
      have hr : crevOf γr.kv [] = mvccStart.crev := rfl
      rw [hmod,hr]
      iframe HL Hmv
      ipureintro
      refine ⟨by rw [hi]; rfl, fun _ => hI, ?_, hst, ?_⟩
      · rw [hi,ht']; exact hzero.1
      · exact ⟨by rw [hzero.2]; rfl, hsv⟩
    · ileft; ipureintro; exact hi
  · ihave %himg := mvccImage_imageOk S mvccStart.log mvccStart.crev u $$ Hmv
    obtain ⟨hk,hs,hf⟩ := mvccImageOk_start S u himg
    iright; ipureintro
    refine ⟨hi,hzero.2,hs,hf,hw,?_,hzero.1,hsv⟩
    cases he : S.lookup mvcc.keyName with
    | none => exact Or.inl rfl
    | some bk =>
      right; congr 1
      apply GMap.ext
      intro k
      have hv := hk k
      simp [dget, he] at hv
      simp [hv]

end Perennial.EtcdGrove.etcd_dist.Skel

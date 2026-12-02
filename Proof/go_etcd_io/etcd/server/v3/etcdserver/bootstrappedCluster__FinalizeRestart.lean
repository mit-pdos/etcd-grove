/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedCluster__FinalizeRestart.lean` (bootstrap
restart S4-B, 2026-12-02), the restart (`s.wal.haveWAL`): no `SetID`; `SetBackend` of a new membership
backend over the backend (`SetBackend.specFresh`, as at a first start: the data becomes
`bootGo.withMemBkts D`); `Recover` on the cluster not yet shared (`Recover.specOwned`, PROPOSED), with the
membership buckets' idle part (split off the whole, `rbOwnIn_split_compl`) and one of the constructor's
reader slots (borrowed and given back); the cluster's lock made from the loaded fields
(`membership.rcVerSlot_recovered`, `sync.init_Mutex`); `databaseFileMissing` false (`beExist`);
`Members()` under the lock and `ValidateMaxLearnerConfig`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__FinalizeRestart
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__databaseFileMissing
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__RecoverOwned
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IsIDRemoved
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Version
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ValidateMaxLearnerConfig
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalize
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrappedCluster.Finalize.wp_proofRestart
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hSB : membership.RaftCluster.SetBackend.specFresh (GF := GF) (hG := hG))
    (hRec : membership.RaftCluster.Recover.specOwned (GF := GF) (hG := hG))
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hDFM : bootstrappedCluster.databaseFileMissing.spec (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.spec (GF := GF) (hG := hG))
    (hIIR : membership.RaftCluster.IsIDRemoved.spec (GF := GF) (hG := hG)) :
    bootstrappedCluster.Finalize.specRestart (GF := GF) (hG := hG) := by
  intro cfg c s bc sto bk bw d W Pk N D dq dqs dqb dqw id cid mem' Hhw Hbx Hbe Hm Hmr Hcl Himg
  wp_start as ⟨#Hzlg, Hc, Hs, Hbk, Hbw, Hcb, Hnew, Hwbt⟩
  ihave %Hlgnn := zapLoggerOk_ne_null $$ Hzlg
  iunfold clusterBuiltR at Hcb
  icases Hcb with ⟨%ms, %lgc, %rp, %dp, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
    Hrmm, Hdg, -, -, Hvc⟩
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hapkg : isPkgInit (PROP := IProp GF)
    pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ipersist Hlid
  ipersist Hcid
  ipersist Hclg
  ihave #Hcc : membership.clusterCid (GF := GF) bc.cl' cid $$ []
  · iunfold membership.clusterCid; iexact Hcid
  -- the records' fields (read below), and the configuration's
  icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, %Hcnn⟩
  iStructNamedPrefix Hc "C"
  icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hsnn⟩
  iStructNamedPrefix Hs "S"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
  iStructNamedPrefix Hbw "W"
  icases typedPointsto_not_null_dup _ _ _ $$ Hbk with ⟨Hbk, %Hbknn⟩
  iStructNamedPrefix Hbk "K"
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  -- `if !s.wal.haveWAL { ... }`: skipped
  try rw [Hhw]
  try wp_auto
  -- `c.cl.SetBackend(schema.NewMembershipBackend(cfg.Logger, s.backend.be))`
  wp_apply (hNMB cfg.Logger' bk.be') $$ [$Hspkg] as %mbl ⟨#Hmblg, #Hmblb⟩
  ihave #Hmblb' : (structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"be"
      mbl ↦□ (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
        #d.be : GoInterface) : IProp GF) $$ []
  · rw [← Hbe]; iexact Hmblb
  iunfold backend.newPostK at Hnew
  iunfold backend.newPostKM at Hnew
  icases Hnew with ⟨#HB, #HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HTok⟩
  iunfold bootLeft at HK
  icases HK with ⟨Htoks, Ho⟩
  iunfold backend.rbOwn at HRB
  (try wp_auto)
  wp_apply (hSB bc.cl' GoInterface.nil mbl cfg.Logger' d (W d.γB) (Pk d.γB) 1 (fun _ => True)
      (backend.rbData d.P D) (fun _ _ => trivial) Hm Hmr Hcl)
    $$ [$Hmpkg $Hspkg $Hcbe $Hmblb' $Hmblg $HB $Ho $Hwbt $HRB] as ⟨HclBe, Ho, HRB⟩
  · ipureintro; exact Hlgnn
  (try wp_auto)
  -- `if s.wal.haveWAL { c.cl.Recover(api.UpdateCapability); ... }`
  try rw [Hhw]
  try wp_auto
  icases (backend.rbOwnIn_split_compl d.γB membership.clusterBkts _).1 $$ HRB with ⟨HRBc, HRBo⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hslot⟩
  wp_apply (hRec bc.cl' d (W d.γB) (Pk d.γB) 1 _ id cid lgc ms ∅ mem' rp ∅ null dp Himg)
    $$ [$Hmpkg $Hapkg $Hmu $Hlid $Hcc $Hclg $Hlgok $Hmem0 $Hrm $Hrmm $Hver $Hdg $HclBe $HB $Hslot $Ho
      $HRBc]
    as ⟨%Hclnn, Hmu, HclBe, Hslot, Ho, HRBc, %ms', %rp', %vp', Hmem, %Hms', Hrm, Hrmm, Hver, Hvx,
      Hdg⟩
  ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hslot]
  · iframe HRd Hslot
  ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.clusterBkts _).2 $$ [HRBc HRBo]
  · iframe HRBc HRBo
  -- the cluster's lock, from its loaded fields (it is not shared before)
  icases membership.memAt_halve bc.cl' ms' _ $$ Hmem with ⟨HmemL, HmemA⟩
  imod membership.rcVerSlot_recovered bc.cl' vp' $$ [Hver Hvx] with ⟨%γcv, Hslot⟩
  · iframe Hver Hvx
  imod sync.init_Mutex (membership.rcLockInv (GF := GF) bc.cl' γcv) ⊤ (membership.rcMutexAddr bc.cl')
    $$ Hmu [HmemL Hrm Hrmm Hslot] with #Hmtx
  · inext
    iunfold membership.rcLockInv
    iexists ms', mem'
    isplitl [HmemL]
    · iexact HmemL
    isplitr
    · ipureintro; exact Hms'.2
    isplitr
    · iunfold membership.rcLocalIn
      iexists id
      isplitr
      · iexact Hlid
      ipureintro; exact Hms'.1
    iexists rp'
    iframe Hrm Hrmm Hslot
  ihave #HrcV : membership.isRaftClusterV (GF := GF) bc.cl' γcv $$ []
  · iunfold membership.isRaftClusterV
    iexact Hmtx
  ihave #Hrc : membership.isRaftCluster (GF := GF) bc.cl' $$ []
  · iunfold membership.isRaftCluster
    iexists γcv
    iexact HrcV
  ihave #Hcvm := clusterVersionMono_of hV bc.cl' γcv Hclnn $$ [$Hmpkg $HrcV]
  -- `if c.databaseFileMissing(s) { ... }`: false, the backend's file existed
  ihave Hc : (c ↦{dq} bc : IProp GF) $$ [Cremotes Ccl CnodeID]
  · iapply typedPointsto_combine _ _ _ Hcnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hs : (s ↦{dqs} sto : IProp GF) $$ [Sbackend Swal]
  · iapply typedPointsto_combine _ _ _ Hsnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbk : (sto.backend' ↦{dqb} bk : IProp GF) $$ [KbeHooks Kbe Kci KbeExist Ksnapshot]
  · iapply typedPointsto_combine _ _ _ Hbknn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_apply (hDFM c s bc sto bk γcv dq dqs dqb) $$ [Hc Hs Hbk] as %b ⟨Hc, Hs, Hbk, %Hb⟩
  · iframe Hc Hs Hbk; iframe #
  rw [Hb Hbx]
  (try wp_auto)
  -- `membership.ValidateMaxLearnerConfig(cfg.MaxLearners, c.cl.Members(), false)`
  icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, -⟩
  iStructNamedPrefix Hc "C"
  (try wp_auto)
  wp_apply (membership.RaftCluster.Members.spec_static hMembers bc.cl') $$ [$Hmpkg $Hrc]
    as %sl ⟨%mls, Hmls⟩
  (try wp_auto)
  wp_apply (hVMLC _ sl mls _) $$ [$Hmpkg $Hmls] as %err -
  (try wp_auto)
  ihave Hc : (c ↦{dq} bc : IProp GF) $$ [Cremotes Ccl CnodeID]
  · iapply typedPointsto_combine _ _ _ Hcnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hbw : (sto.wal' ↦{dqw} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hbwnn
    simp only [TypedPointsto.typedPointstoDef, Hhw]
    iframe
  iapply HΦ
  isplitl [Hc]
  · iexact Hc
  isplitl [Hs]
  · iexact Hs
  isplitl [Hbk]
  · iexact Hbk
  isplitl [Hbw]
  · iexact Hbw
  isplitl [Htoks Ho HV HH HRB HRd HDl HFk HSr HTok]
  · iunfold backend.newPostK
    iunfold backend.newPostKM
    isplitr
    · iexact HB
    isplitr
    · iexact HSC
    isplitl [Htoks Ho]
    · iunfold bootLeft
      isplitl [Htoks]
      · iexact Htoks
      iexact Ho
    isplitl [HV]
    · rw [bootGo.vData_withMemBkts]; iexact HV
    isplitl [HH]
    · iexact HH
    isplitl [HRB]
    · iunfold backend.rbOwn
      iapply (backend.rbPart_congr d.γB (fun _ => True)
        (backend.rbData d.P (bootGo.withMemBkts D)) (schema.withMemBkts (backend.rbData d.P D))
        (fun n _ => bootGo.rbData_withMemBkts d D n)).2
      iapply backend.rbOwnIn_part
      iexact HRB
    isplitl [HRd]
    · iexact HRd
    isplitl [HDl]
    · iexact HDl
    isplitl [HFk]
    · rw [bootGo.fkCl_withMemBkts]; iexact HFk
    isplitl [HSr]
    · iexact HSr
    iexact HTok
  by_cases herr : err = GoInterface.nil
  · iright
    isplitr
    · ipureintro; exact herr
    iunfold bootClusterDoneR
    isplitr
    · iunfold rnClusterOk
      try imodintro
      iintro %id' %Φ'
      try imodintro
      iintro - HΦ'
      wp_apply (membership.RaftCluster.IsIDRemoved.spec_static hIIR bc.cl' id') $$ [$Hmpkg $Hrc]
      iapply HΦ'
      itrivial
    isplitr
    · iexact Hrc
    isplitr
    · iexact Hcc
    isplitr
    · iexists lgc
      isplitr
      · iexact Hclg
      iexact Hlgok
    isplitl [Hvc]
    · iexists null; iexact Hvc
    isplitl [HclBe]
    · iexact HclBe
    iunfold membership.clusterMem; iexists ms'; iexact HmemA
  · ileft
    ipureintro; exact herr

end proof

end EtcdGrove
end Perennial

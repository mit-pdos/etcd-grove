/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrappedCluster__Finalize.lean` (claim #34,
stage 2, 2026-11-25), the first start (`!s.wal.haveWAL`, `bootstrap.go:512-527`): `SetID(c.nodeID,
c.cl.ID())` on the cluster not yet shared (`ID.specO`, `SetID`), `SetBackend` of a new membership
backend over the new backend whose membership buckets it creates (`SetBackend.specFresh`: the
backend's data becomes `bootGo.withMemBkts D`, the readers' view and compaction keys unchanged,
`BootFinalize.lean`), then the cluster's lock made (`rcLockInv_boot`, `sync.init_Mutex`: half the
members to the lock, the other half the apply thread's `clusterMem`; the local id read-only, a peer
by `bootGo.membersOk`; the members at most `2^62`, by `bootGo.initMapOk`), `Members()` under it and
`ValidateMaxLearnerConfig`. The row `Hmembers` and the cluster not nil (`Hclnn`) come from the law
`bootClusterRows.spec` (cluster-writers, 2026-12-08: until then also the trusted rows `Hisc`).
(Bootstrap restart S4-B, 2026-12-02) The restart (`s.wal.haveWAL`): no `SetID`; `SetBackend` as above;
`Recover` on the cluster not yet shared (`Recover.specFolded`'s owned case, PROPOSED), with the membership
buckets' idle part (split off the whole, `rbOwnIn_split_compl`) and one of the constructor's reader slots
(borrowed and given back); the cluster's lock made from the loaded fields
(`membership.rcVerSlot_recovered`, `sync.init_Mutex`); `databaseFileMissing` false (`beExist`);
`Members()` under the lock and `ValidateMaxLearnerConfig`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootClusterRows
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IsIDRemoved
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ValidateMaxLearnerConfig
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.NewMembershipBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__databaseFileMissing
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__RecoverFolded
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Version
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws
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

theorem bootstrappedCluster.Finalize.wp_proof
    (hID : membership.RaftCluster.ID.specO (GF := GF) (hG := hG))
    (hSetID : membership.RaftCluster.SetID.spec (GF := GF) (hG := hG))
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hSB : membership.RaftCluster.SetBackend.specFresh (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.spec (GF := GF) (hG := hG))
    (hIIR : membership.RaftCluster.IsIDRemoved.spec (GF := GF) (hG := hG))
    (hRows : bootClusterRows.spec (GF := GF) (hG := hG))
    (hRec : membership.RaftCluster.Recover.specFolded (GF := GF) (hG := hG))
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hDFM : bootstrappedCluster.databaseFileMissing.spec (GF := GF) (hG := hG)) :
    bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG) := by
  intro pooled cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw id cid mem' tg Hpl Hf Hr Hbe Hm Hmr Hcl
  cases Hhw : bw.haveWAL'
  · -- a first start
    -- (4(b) G1 (ii)) never pooled
    cases pooled
    rotate_left
    · exact absurd (Hhw.symm.trans (Hpl rfl)) Bool.false_ne_true
    obtain ⟨Hok, HiOk, Hid⟩ := Hf Hhw
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_start as ⟨#Hzlg, Hc, Hs, Hbk, Hbw, Hcb, Hnew, Hwbt⟩
    ihave %Hlgnn := zapLoggerOk_ne_null $$ Hzlg
    iunfold clusterBuilt at Hcb
    icases Hcb with ⟨%ms, %lgc, %rp, %dp, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
      Hrmm, Hdgf, Hdgp, -, Hvc⟩
    ihave #Hmpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
    · iPkgInit
    ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
    · iPkgInit
    -- the members map's domain, for the lock's bound and the local member
    iunfold membership.memAt at Hmem0
    icases Hmem0 with ⟨%mp0, Hf0, Hm0, %Hdom, Hb0⟩
    ihave Hmem0 : membership.memAt (GF := GF) bc.cl' 1 ms (bootGo.memMap U cfg.InitialClusterToken')
      $$ [Hf0 Hm0 Hb0]
    · iunfold membership.memAt
      iexists mp0
      isplitl [Hf0]
      · iexact Hf0
      isplitl [Hm0]
      · iexact Hm0
      isplitr
      · ipureintro; exact Hdom
      iexact Hb0
    have hsz : GMap.size ms ≤ 2 ^ 62 := by
      have h1 := Hdom.2
      have h2 := bootGo.memMap_size_le U cfg.InitialClusterToken'
      have h3 := HiOk.2
      omega
    have hin : ms !! bc.nodeID' ≠ none := by
      have h1 := (bootGo.memMap_isSome U cfg.InitialClusterToken' bc.nodeID').2
        (by rw [Hid]; exact Hok.2.2.2)
      have h2 := Hdom.1 bc.nodeID'
      rw [← h2] at h1
      intro h
      rw [h] at h1
      simp at h1
    -- the records' fields (read below), and the configuration's
    icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, %Hcnn⟩
    iStructNamedPrefix Hc "C"
    icases typedPointsto_not_null_dup _ _ _ $$ Hs with ⟨Hs, %Hsnn⟩
    iStructNamedPrefix Hs "S"
    icases typedPointsto_not_null_dup _ _ _ $$ Hbk with ⟨Hbk, %Hbknn⟩
    iStructNamedPrefix Hbk "K"
    icases typedPointsto_not_null_dup _ _ _ $$ Hbw with ⟨Hbw, %Hbwnn⟩
    iStructNamedPrefix Hbw "W"
    wp_auto
    ipersist cfg
    ihave #Hcf := cfg
    iStructNamedSuffix Hcf "F"
    -- `if !s.wal.haveWAL { c.cl.SetID(c.nodeID, c.cl.ID()) }`
    try rw [Hhw]
    try wp_auto
    wp_apply (hID bc.cl' (DFrac.own 1) _) $$ [$Hmpkg $Hcid] as Hcid
    icases membership.memAt_open bc.cl' 1 ms _ $$ Hmem0 with ⟨%mp, Hmf, Hmp, Hmems, Hmcl⟩
    wp_apply (hSetID bc.cl' bc.nodeID' (bootGo.cid U cfg.InitialClusterToken') (W64 0) _
        (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) mp rp ms ∅)
      $$ [$Hmpkg $Hlid $Hcid $Hmf $Hmp $Hrm $Hrmm] as ⟨Hlid, Hcid, Hmf, Hmp, Hrm, Hrmm⟩
    ihave Hmem0 := Hmcl $$ Hmf Hmp Hmems
    (try wp_auto)
    -- `c.cl.SetBackend(schema.NewMembershipBackend(cfg.Logger, s.backend.be))`
    wp_apply (hNMB cfg.Logger' bk.be') $$ [$Hspkg] as %mbl ⟨#Hmblg, #Hmblb⟩
    ihave #Hmblb' : (structFieldRef go_etcd_io.etcd.server.v3.storage.schema.membershipBackend go!"be"
        mbl ↦□ (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) : IProp GF) $$ []
    · rw [← Hbe]; iexact Hmblb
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
    -- the cluster's lock, from its fields (it is not shared before)
    ipersist Hlid
    ipersist Hcid
    ipersist Hclg
    icases membership.memAt_halve bc.cl' ms _ $$ Hmem0 with ⟨HmemL, HmemA⟩
    imod membership.rcDgSlot_fresh bc.cl' dp _ $$ [Hdgf Hdgp] with Hdg
    · iframe Hdgf Hdgp
    imod membership.rcLockInv_boot bc.cl' ms _
        (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) rp
        ⟨hsz, membership.memUrlsOk_self _⟩ (bootGo.memMap_voters _ _)
        $$ [HmemL Hrm Hrmm Hver Hdg] with ⟨%γcv, Hinv, Hhalf⟩
    · isplitl [HmemL]
      · iexact HmemL
      isplitr
      · iunfold membership.rcLocalIn
        iexists bc.nodeID'
        isplitr
        · iexact Hlid
        ipureintro; exact hin
      isplitl [Hrm]
      · iexact Hrm
      isplitl [Hrmm]
      · iexact Hrmm
      isplitl [Hver]
      · iexact Hver
      iexact Hdg
    imod sync.init_Mutex (membership.rcLockInv (GF := GF) bc.cl' γcv
        (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken'))) ⊤ (membership.rcMutexAddr bc.cl')
      $$ Hmu [Hinv] with #Hmtx
    · inext; iexact Hinv
    ihave #Hrc : membership.isRaftCluster (GF := GF) bc.cl' $$ []
    · iunfold membership.isRaftCluster
      iunfold membership.isRaftClusterU
      iexists _, γcv
      iunfold membership.isRaftClusterV
      iexact Hmtx
    -- (lease 7(b), 2026-12-09) the members' peer URLs the directory's
    ihave #Hrcd : srvClusterDir (GF := GF) bc.cl' (bootGo.dir U cfg.InitialClusterToken') $$ []
    · iunfold srvClusterDir
      iexists membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')
      isplitr
      · iunfold membership.isRaftClusterU
        iexists γcv
        iunfold membership.isRaftClusterV
        iexact Hmtx
      · ipureintro; exact bootGo.memUrls_memMap_dir U _ Hok.2.1
    -- (AR-8) the cluster's `be` field with the apply thread's half of the version slot
    ihave HclBe : clusterBeOn (GF := GF) bc.cl' d.be $$ [HclBe Hhalf]
    · iunfold clusterBeOn
      iframe HclBe
      iunfold membership.rcVerApp
      iexists γcv, false
      iunfold membership.rcVerAppAt
      iframe Hhalf
      iexists _
      iunfold membership.isRaftClusterV
      iexact Hmtx
    -- `membership.ValidateMaxLearnerConfig(cfg.MaxLearners, c.cl.Members(), false)`
    wp_apply (membership.RaftCluster.Members.spec_static hMembers bc.cl') $$ [$Hmpkg $Hrc]
      as %sl ⟨%mls, Hmls⟩
    (try wp_auto)
    wp_apply (hVMLC _ sl mls _) $$ [$Hmpkg $Hmls] as %err -
    (try wp_auto)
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
    -- (mrm-noax, 2026-12-05) the members buckets' claim tokens apart (`Finalize`'s post: the first start's kept)
    ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun _ => True)
      (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
      (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HTok
    icases (backend.rbClaimToks_split d.γB d.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
      (fun _ h1 h2 => h2 h1)).1 $$ HTok with ⟨HTokM, HTok⟩
    isplitl [Htoks Ho HV HH HRB HRd HDl HFk HSr HTok]
    · iunfold bootNewPostIn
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
      · iapply (backend.rbOwnIn_congr d.γB (fun _ => True)
          (backend.rbData d.P (bootGo.withMemBkts D)) (schema.withMemBkts (backend.rbData d.P D))
          (fun n _ => bootGo.rbData_withMemBkts d D n)).2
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
    isplitl [HTokM]
    · iexact HTokM
    by_cases herr : err = GoInterface.nil
    · iright
      isplitr
      · ipureintro; exact herr
      ihave HcM : membership.clusterMem (GF := GF) bc.cl' (bootGo.memMap U cfg.InitialClusterToken')
        $$ [HmemA]
      · iunfold membership.clusterMem; iexists ms; iexact HmemA
      ihave #Hcc : membership.clusterCid (GF := GF) bc.cl' (bootGo.cid U cfg.InitialClusterToken') $$ []
      · iunfold membership.clusterCid; iexact Hcid
      icases (hRows cfg U bc.cl' Hok) $$ [HcM] with ⟨HcM, #Hmembers, %Hclnn⟩
      · isplitr
        · iexact Hrc
        isplitr
        · iexact Hcc
        iexact HcM
      iunfold bootClusterDone
      isplitr
      · iunfold rnClusterOk
        try imodintro
        iintro %id %Φ'
        try imodintro
        iintro - HΦ'
        wp_apply (membership.RaftCluster.IsIDRemoved.spec_static hIIR bc.cl' id) $$ [$Hmpkg $Hrc]
        iapply HΦ'
        itrivial
      isplitr
      · iexact Hrc
      isplitr
      · iexact Hrcd
      isplitr
      · iexact Hcc
      isplitr
      · iexists lgc
        isplitr
        · iexact Hclg
        iexact Hlgok
      isplitl [Hvc]
      · iexists null; iexact Hvc
      isplitr
      · iexact Hmembers
      isplitr
      · ipureintro; exact Hclnn
      isplitl [HclBe]
      · iexact HclBe
      iexact HcM
    · ileft
      ipureintro; exact herr
  · -- a restart
    cases pooled
    · -- (4(b) G1 (ii)) the constructor's post, unpooled
      obtain ⟨Hbx, Himg, Hloc1, Hloc2, Hvot⟩ := Hr Hhw
      have Hloc : (mem' !! id).isSome ∧ GMap.size mem' ≤ 2 ^ 62 := ⟨Hloc1, Hloc2⟩
      have hRecO := hRec false
      simp only [Bool.false_eq_true, ↓reduceIte] at hRecO
      simp only [↓reduceIte, Bool.false_eq_true]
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
      -- (recover-b5 B5, 2026-12-04) the cluster's buckets' claim tokens, for `Recover`, rejoined after;
      -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the members buckets' made permanent (`rbNoClaim`),
      -- for `Recover`'s read and the restart's `buildConfStateFromV3store`, the `cluster` bucket's lent
      ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun _ => True)
        (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
        (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HTok
      icases (backend.rbClaimToks_split d.γB d.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
        (fun _ h1 h2 => h2 h1)).1 $$ HTok with ⟨HTokM, HTok⟩
      imod backend.rbClaimToks_noClaim d.γB d.P membership.memberBkts _ $$ HTokM with #HnNC
      have hcl : ∀ n, n = go!"cluster" → ¬ membership.memberBkts n := by
        intro n h; subst h; unfold membership.memberBkts; decide
      ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun n => ¬ membership.memberBkts n)
        (fun n => n = go!"cluster" ∨ (¬ membership.memberBkts n ∧ n ≠ go!"cluster"))
        (fun n => ⟨fun h => (Classical.em (n = go!"cluster")).elim Or.inl (fun h' => Or.inr ⟨h, h'⟩),
          fun h => h.elim (hcl n) (fun h' => h'.1)⟩)).1 $$ HTok
      icases (backend.rbClaimToks_split d.γB d.P (· = go!"cluster")
        (fun n => ¬ membership.memberBkts n ∧ n ≠ go!"cluster") (fun _ h1 h2 => h2.2 h1)).1 $$ HTok
        with ⟨HTokC, HTokO⟩
      wp_apply (hRecO bc.cl' d (W d.γB) (Pk d.γB) _ ∅ mem' 1 id cid lgc ms rp ∅ null dp Himg Hloc Hcl Hm Hmr)
        $$ [$Hmpkg $Hapkg $Hmu $Hlid $Hcc $Hclg $Hlgok $Hmem0 $Hrm $Hrmm $Hver $Hdg $HclBe $HB $Hslot $Ho
          $HRBc $HTokC $HnNC]
        as ⟨HclBe, HRBc, HTokC, %Hclnn, Hmu, Hslot, Ho, %ms', %rp', %vp', Hmem, %Hms', Hrm, Hrmm, Hver, Hvx,
          Hdg⟩
      ihave HTok := (backend.rbClaimToks_split d.γB d.P (· = go!"cluster")
        (fun n => ¬ membership.memberBkts n ∧ n ≠ go!"cluster") (fun _ h1 h2 => h2.2 h1)).2 $$ [HTokC HTokO]
      · iframe HTokC HTokO
      ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun n => ¬ membership.memberBkts n)
        (fun n => n = go!"cluster" ∨ (¬ membership.memberBkts n ∧ n ≠ go!"cluster"))
        (fun n => ⟨fun h => (Classical.em (n = go!"cluster")).elim Or.inl (fun h' => Or.inr ⟨h, h'⟩),
          fun h => h.elim (hcl n) (fun h' => h'.1)⟩)).2 $$ HTok
      ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hslot]
      · iframe HRd Hslot
      ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.clusterBkts _).2 $$ [HRBc HRBo]
      · iframe HRBc HRBo
      -- the cluster's lock, from its loaded fields (it is not shared before)
      icases membership.memAt_halve bc.cl' ms' _ $$ Hmem with ⟨HmemL, HmemA⟩
      imod membership.rcVerSlot_recovered bc.cl' vp' $$ [Hver Hvx] with ⟨%γcv, %nv, Hslot, Hhalf⟩
      · iframe Hver Hvx
      imod sync.init_Mutex (membership.rcLockInv (GF := GF) bc.cl' γcv (membership.memUrls mem')) ⊤
          (membership.rcMutexAddr bc.cl')
        $$ Hmu [HmemL Hrm Hrmm Hslot Hdg] with #Hmtx
      · inext
        iunfold membership.rcLockInv
        iexists ms', mem'
        isplitl [HmemL]
        · iexact HmemL
        isplitr
        · ipureintro; exact ⟨Hms'.2, membership.memUrlsOk_self mem'⟩
        isplitr
        · ipureintro; exact Hvot
        isplitr
        · iunfold membership.rcLocalIn
          iexists id
          isplitr
          · iexact Hlid
          ipureintro; exact Hms'.1
        iexists rp'
        iframe Hrm Hrmm Hslot
        iapply membership.rcDgSlot_null
        iexact Hdg
      ihave #HrcV : membership.isRaftClusterV (GF := GF) bc.cl' γcv (membership.memUrls mem') $$ []
      · iunfold membership.isRaftClusterV
        iexact Hmtx
      -- (AR-8) the apply thread's half of the version slot
      ihave Hva : membership.rcVerApp (GF := GF) bc.cl' $$ [Hhalf]
      · iunfold membership.rcVerApp
        iexists γcv, nv
        iunfold membership.rcVerAppAt
        iframe Hhalf
        iexists _
        iexact HrcV
      ihave #Hrc : membership.isRaftCluster (GF := GF) bc.cl' $$ []
      · iunfold membership.isRaftCluster
        iunfold membership.isRaftClusterU
        iexists _, γcv
        iexact HrcV
      ihave #Hcvm := clusterVersionMono_of hV bc.cl' Hclnn $$ [$Hmpkg $Hrc]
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
      wp_apply (hDFM c s bc sto bk dq dqs dqb) $$ [Hc Hs Hbk Hva] as %b ⟨Hc, Hs, Hbk, Hva, %Hb⟩
      · iframe Hc Hs Hbk Hva; iframe #
      -- (AR-8) the cluster's `be` field with the apply thread's half of the version slot
      ihave HclBe : clusterBeOn (GF := GF) bc.cl' d.be $$ [HclBe Hva]
      · iunfold clusterBeOn
        iframe HclBe Hva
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
      · iunfold bootNewPostIn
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
        · iapply (backend.rbOwnIn_congr d.γB (fun _ => True)
            (backend.rbData d.P (bootGo.withMemBkts D)) (schema.withMemBkts (backend.rbData d.P D))
            (fun n _ => bootGo.rbData_withMemBkts d D n)).2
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
      isplitr
      · iexact HnNC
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
        · iunfold membership.isRaftClusterU
          iexists γcv
          iexact HrcV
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
    · -- (4(b) G1 (ii)) the pooled backend (a restart's catch-up read before `Finalize`)
      obtain ⟨Hbx, Himg, Hloc1, Hloc2, Hvot⟩ := Hr Hhw
      have Hloc : (mem' !! id).isSome ∧ GMap.size mem' ≤ 2 ^ 62 := ⟨Hloc1, Hloc2⟩
      have hRecO := hRec false
      simp only [Bool.false_eq_true, ↓reduceIte] at hRecO
      simp only [↓reduceIte]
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
      iunfold bootNewPoolM at Hnew
      icases Hnew with ⟨#HB, #HSC, HK, HV, HH, HRB, #HPool, Hslot, HrA, HrS, HDl, HFk, HSr, HTok, #HnNC⟩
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
      -- (recover-b5 B5, 2026-12-04) the cluster's buckets' claim tokens, for `Recover`, rejoined after;
      -- (mrm-noax, 2026-12-05, coordinator-E #50 7433436655) the members buckets' made permanent (`rbNoClaim`),
      -- for `Recover`'s read and the restart's `buildConfStateFromV3store`, the `cluster` bucket's lent
      -- (4(b) G1 (ii)) the spare reader slot is `Recover`'s; the members buckets' `rbNoClaim` is given
      have hcl : ∀ n, n = go!"cluster" → ¬ membership.memberBkts n := by
        intro n h; subst h; unfold membership.memberBkts; decide
      ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun n => ¬ membership.memberBkts n)
        (fun n => n = go!"cluster" ∨ (¬ membership.memberBkts n ∧ n ≠ go!"cluster"))
        (fun n => ⟨fun h => (Classical.em (n = go!"cluster")).elim Or.inl (fun h' => Or.inr ⟨h, h'⟩),
          fun h => h.elim (hcl n) (fun h' => h'.1)⟩)).1 $$ HTok
      icases (backend.rbClaimToks_split d.γB d.P (· = go!"cluster")
        (fun n => ¬ membership.memberBkts n ∧ n ≠ go!"cluster") (fun _ h1 h2 => h2.2 h1)).1 $$ HTok
        with ⟨HTokC, HTokO⟩
      wp_apply (hRecO bc.cl' d (W d.γB) (Pk d.γB) _ ∅ mem' 1 id cid lgc ms rp ∅ null dp Himg Hloc Hcl Hm Hmr)
        $$ [$Hmpkg $Hapkg $Hmu $Hlid $Hcc $Hclg $Hlgok $Hmem0 $Hrm $Hrmm $Hver $Hdg $HclBe $HB $Hslot $Ho
          $HRBc $HTokC $HnNC]
        as ⟨HclBe, HRBc, HTokC, %Hclnn, Hmu, Hslot, Ho, %ms', %rp', %vp', Hmem, %Hms', Hrm, Hrmm, Hver, Hvx,
          Hdg⟩
      ihave HTok := (backend.rbClaimToks_split d.γB d.P (· = go!"cluster")
        (fun n => ¬ membership.memberBkts n ∧ n ≠ go!"cluster") (fun _ h1 h2 => h2.2 h1)).2 $$ [HTokC HTokO]
      · iframe HTokC HTokO
      ihave HTok := (backend.rbClaimToks_set d.γB d.P (fun n => ¬ membership.memberBkts n)
        (fun n => n = go!"cluster" ∨ (¬ membership.memberBkts n ∧ n ≠ go!"cluster"))
        (fun n => ⟨fun h => (Classical.em (n = go!"cluster")).elim Or.inl (fun h' => Or.inr ⟨h, h'⟩),
          fun h => h.elim (hcl n) (fun h' => h'.1)⟩)).2 $$ HTok
      ihave HRB := (backend.rbOwnIn_split_compl d.γB membership.clusterBkts _).2 $$ [HRBc HRBo]
      · iframe HRBc HRBo
      -- the cluster's lock, from its loaded fields (it is not shared before)
      icases membership.memAt_halve bc.cl' ms' _ $$ Hmem with ⟨HmemL, HmemA⟩
      imod membership.rcVerSlot_recovered bc.cl' vp' $$ [Hver Hvx] with ⟨%γcv, %nv, Hslot, Hhalf⟩
      · iframe Hver Hvx
      imod sync.init_Mutex (membership.rcLockInv (GF := GF) bc.cl' γcv (membership.memUrls mem')) ⊤
          (membership.rcMutexAddr bc.cl')
        $$ Hmu [HmemL Hrm Hrmm Hslot Hdg] with #Hmtx
      · inext
        iunfold membership.rcLockInv
        iexists ms', mem'
        isplitl [HmemL]
        · iexact HmemL
        isplitr
        · ipureintro; exact ⟨Hms'.2, membership.memUrlsOk_self mem'⟩
        isplitr
        · ipureintro; exact Hvot
        isplitr
        · iunfold membership.rcLocalIn
          iexists id
          isplitr
          · iexact Hlid
          ipureintro; exact Hms'.1
        iexists rp'
        iframe Hrm Hrmm Hslot
        iapply membership.rcDgSlot_null
        iexact Hdg
      ihave #HrcV : membership.isRaftClusterV (GF := GF) bc.cl' γcv (membership.memUrls mem') $$ []
      · iunfold membership.isRaftClusterV
        iexact Hmtx
      -- (AR-8) the apply thread's half of the version slot
      ihave Hva : membership.rcVerApp (GF := GF) bc.cl' $$ [Hhalf]
      · iunfold membership.rcVerApp
        iexists γcv, nv
        iunfold membership.rcVerAppAt
        iframe Hhalf
        iexists _
        iexact HrcV
      ihave #Hrc : membership.isRaftCluster (GF := GF) bc.cl' $$ []
      · iunfold membership.isRaftCluster
        iunfold membership.isRaftClusterU
        iexists _, γcv
        iexact HrcV
      ihave #Hcvm := clusterVersionMono_of hV bc.cl' Hclnn $$ [$Hmpkg $Hrc]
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
      wp_apply (hDFM c s bc sto bk dq dqs dqb) $$ [Hc Hs Hbk Hva] as %b ⟨Hc, Hs, Hbk, Hva, %Hb⟩
      · iframe Hc Hs Hbk Hva; iframe #
      -- (AR-8) the cluster's `be` field with the apply thread's half of the version slot
      ihave HclBe : clusterBeOn (GF := GF) bc.cl' d.be $$ [HclBe Hva]
      · iunfold clusterBeOn
        iframe HclBe Hva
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
      isplitl [Htoks Ho HV HH HRB Hslot HrA HrS HDl HFk HSr HTok]
      · iunfold bootNewPoolInM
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
        · iapply (backend.rbOwnIn_congr d.γB (fun _ => True)
            (backend.rbData d.P (bootGo.withMemBkts D)) (schema.withMemBkts (backend.rbData d.P D))
            (fun n _ => bootGo.rbData_withMemBkts d D n)).2
          iexact HRB
        isplitr
        · iexact HPool
        isplitl [Hslot]
        · iexact Hslot
        isplitl [HrA]
        · iexact HrA
        isplitl [HrS]
        · iexact HrS
        isplitl [HDl]
        · iexact HDl
        isplitl [HFk]
        · rw [bootGo.fkCl_withMemBkts]; iexact HFk
        isplitl [HSr]
        · iexact HSr
        isplitl [HTok]
        · iexact HTok
        iexact HnNC
      isplitr
      · iexact HnNC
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
        · iunfold membership.isRaftClusterU
          iexists γcv
          iexact HrcV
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

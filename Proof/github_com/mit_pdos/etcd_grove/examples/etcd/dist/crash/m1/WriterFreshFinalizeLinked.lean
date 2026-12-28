/- Fresh Finalize borrows the batch resources without disturbing the timer's view. -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshOuterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshShareSel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize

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

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- `bootstrappedCluster.Finalize.wp_proofFreshWriter` for any predicate of the error (p2-su-err). -/
theorem bootstrappedCluster.Finalize.wp_proofFreshWriterErr (Er : GoInterface → IProp GF)
    (hID : membership.RaftCluster.ID.specO (GF := GF) (hG := hG))
    (hSetID : membership.RaftCluster.SetID.spec (GF := GF) (hG := hG))
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hSB : membership.RaftCluster.SetBackend.specFresh (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.specErr Er (GF := GF) (hG := hG))
    (hIIR : membership.RaftCluster.IsIDRemoved.spec (GF := GF) (hG := hG))
    (hRows : bootClusterRows.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : IProp GF)
    (D : backend.Data) (dq dqs dqb dqw : DFrac)
    (Pr : GMap GoString backend.BktData → IProp GF)
    (Hhw : bw.haveWAL' = false) (Hok : bootGo.membersOk cfg U)
    (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hid : bc.nodeID' = bootGo.id cfg U)
    (Hbe : bk.be' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)
    (Hm : d.P.has mvcc.membersBI) (Hmr : d.P.has mvcc.membersRemovedBI)
    (Hcl : d.P.has mvcc.clusterBI) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗ clusterBuilt bc.cl' U cfg ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB 1 ∗
      backend.rbOwnIn d.γB (fun _ => True) (backend.rbData d.P D) ∗ backend.wbTok d.γB ∗
      backend.rbUpdS Pr (fun _ => True) (backend.rbData d.P D)
        (schema.withMemBkts (backend.rbData d.P D)) }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      backend.bOpen d.γB 1 ∗
      backend.rbOwnIn d.γB (fun _ => True) (schema.withMemBkts (backend.rbData d.P D)) ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDone U cfg bc.cl' d.be) }} := by
  wp_start as ⟨#Hzlg, Hc, Hs, Hbk, Hbw, Hcb, #HB, Ho, HRB, Hwbt, Hupd⟩
  ihave %Hlgnn := zapLoggerOk_ne_null $$ Hzlg
  iunfold clusterBuilt at Hcb
  icases Hcb with ⟨%ms, %lgc, %rp, %dp, %Hclnn, Hclg, #Hlgok, Hlid, Hcid, Hcbe, Hmu, Hver, Hmem0, Hrm,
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
  (try wp_auto)
  ihave HRB := backend.rbOwnIn_part d.γB (fun _ => True) (backend.rbData d.P D) $$ HRB
  wp_apply (hSB bc.cl' GoInterface.nil mbl cfg.Logger' d W Pk 1 (fun _ => True)
      (backend.rbData d.P D) Pr (fun _ _ => trivial) Hm Hmr Hcl)
    $$ [$Hmpkg $Hspkg $Hcbe $Hmblb' $Hmblg $HB $Ho $Hwbt $HRB $Hupd] as ⟨HclBe, Ho, HRB⟩
  · ipureintro; exact Hlgnn
  (try wp_auto)
  -- the cluster's lock, from its fields (it is not shared before)
  ipersist Hlid
  ipersist Hcid
  ipersist Hclg
  icases membership.memAt_halve bc.cl' ms _ $$ Hmem0 with ⟨HmemL, HmemA⟩
  imod membership.rcDgSlot_fresh bc.cl' dp
      (go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk [] false) rfl $$ [Hdgf Hdgp] with Hdg
  · iframe Hdgf Hdgp
  imod membership.rcLockInv_boot bc.cl' ms _
      (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) rp
      ⟨hsz, membership.memUrlsOk_self _⟩ (bootGo.memMap_voters _ _)
      $$ [HmemL Hrm Hrmm Hver Hdg] with ⟨%γcv, Hinv, Hhalf, Hvf⟩
  · isplitl [HmemL]
    · iexact HmemL
    isplitr
    · iunfold membership.rcLocalIn
      iexists bc.nodeID'
      isplitr
      · iexact Hlid
      ipureintro; exact Or.inl hin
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
  -- (k0, ledger 2026-12-12, (a′)) at the lock's own URL map (`clusterBeOnU`)
  ihave HclBe : clusterBeOnU (GF := GF) bc.cl' d.be
      (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) $$ [HclBe Hhalf]
  · iunfold clusterBeOnU
    iframe HclBe
    iexists γcv, false
    iframe Hhalf
    iunfold membership.isRaftClusterV
    iexact Hmtx
  -- `membership.ValidateMaxLearnerConfig(cfg.MaxLearners, c.cl.Members(), false)`
  wp_apply (membership.RaftCluster.Members.spec_static hMembers bc.cl') $$ [$Hmpkg $Hrc]
    as %sl ⟨%mls, Hmls⟩
  (try wp_auto)
  wp_apply (hVMLC _ sl mls _) $$ [$Hmpkg $Hmls] as %err ⟨-, Hev⟩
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
  iframe Ho HRB
  by_cases herr : err = GoInterface.nil
  · iright
    isplitr
    · ipureintro; exact herr
    ihave HcM : membership.clusterMem (GF := GF) bc.cl' (bootGo.memMap U cfg.InitialClusterToken')
      $$ [HmemA]
    · iunfold membership.clusterMem; iexists ms; iexact HmemA
    ihave #Hcc : membership.clusterCid (GF := GF) bc.cl' (bootGo.cid U cfg.InitialClusterToken') $$ []
    · iunfold membership.clusterCid; iexact Hcid
    icases (hRows cfg U bc.cl' Hok) $$ [HcM] with ⟨HcM, #Hmembers⟩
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
    isplitl [HcM]
    · iexact HcM
    iunfold membership.clusterVerTie
    iexists null
    iframe Hvf
    ipureintro; exact fun h => absurd rfl h
  · ileft
    iapply errOrNil_ne Er err herr $$ Hev

theorem bootstrappedCluster.Finalize.wp_proofFreshWriter
    (hID : membership.RaftCluster.ID.specO (GF := GF) (hG := hG))
    (hSetID : membership.RaftCluster.SetID.spec (GF := GF) (hG := hG))
    (hNMB : schema.NewMembershipBackend.spec (GF := GF) (hG := hG))
    (hSB : membership.RaftCluster.SetBackend.specFresh (GF := GF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (hVMLC : membership.ValidateMaxLearnerConfig.spec (GF := GF) (hG := hG))
    (hIIR : membership.RaftCluster.IsIDRemoved.spec (GF := GF) (hG := hG))
    (hRows : bootClusterRows.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : IProp GF)
    (D : backend.Data) (dq dqs dqb dqw : DFrac)
    (Pr : GMap GoString backend.BktData → IProp GF)
    (Hhw : bw.haveWAL' = false) (Hok : bootGo.membersOk cfg U)
    (HiOk : bootGo.initMapOk U cfg.InitialClusterToken') (Hid : bc.nodeID' = bootGo.id cfg U)
    (Hbe : bk.be' = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)
    (Hm : d.P.has mvcc.membersBI) (Hmr : d.P.has mvcc.membersRemovedBI)
    (Hcl : d.P.has mvcc.clusterBI) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗ clusterBuilt bc.cl' U cfg ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB 1 ∗
      backend.rbOwnIn d.γB (fun _ => True) (backend.rbData d.P D) ∗ backend.wbTok d.γB ∗
      backend.rbUpdS Pr (fun _ => True) (backend.rbData d.P D)
        (schema.withMemBkts (backend.rbData d.P D)) }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      backend.bOpen d.γB 1 ∗
      backend.rbOwnIn d.γB (fun _ => True) (schema.withMemBkts (backend.rbData d.P D)) ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDone U cfg bc.cl' d.be) }} :=
  bootstrappedCluster.Finalize.wp_proofFreshWriterErr errNe hID hSetID hNMB hSB hMembers (membership.ValidateMaxLearnerConfig.specErr_errNe hVMLC) hIIR hRows cfg U c s bc sto bk bw d W Pk D dq dqs dqb dqw Pr Hhw Hok HiOk Hid Hbe Hm Hmr Hcl

end proof

namespace etcd_dist.Skel

open Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD)

section freshStageSel
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem dataBorn_finalize_stage_freshWriter (gr : GName) (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf γc ρ : GName) (g : DataGB) (u : Nat)
    (γA : ApplyNames) (π : ApplyPhys) (qG : Qp)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF) (i0 : Ino) (r : Option Nat)
    (gic gout γt : GName) (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (q : Qp) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γt, i0, r, γc) false (some ρ)) -∗
      cmtInvKcH γB P W Pk Pkh Pr (freshPendingKB gr c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
        (pendingOut ρ γc) gic gout γt Hk -∗
      bOpen γB q -∗ token g.γpf -∗ notCrashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none u (γt, i0, r, γc) false (some ρ)) ∗
      bOpen γB q ∗ notCrashed (hC := (atCtxD L).goose_crashGS) ∗ monoNatLbOwn g.γb 2 := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hsubCmt : (↑cmtN : CoPset) ⊆ ⊤ \ ↑dataBN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨CoPset.mem_full, fun h => dataBN_disj_cmtN x ⟨h, hx⟩⟩
  iintro #HDS Hv #Hci Ho Hpf0 Hnc
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, -, -⟩
  imod inv_acc (show (↑dataBN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, >Hrep⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hw, #Hlr, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, Hv2, Htr, Hbody⟩
  icombine Hv Hv2 gives %hph
  obtain ⟨-, rfl⟩ := hph
  ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
  · iexact Hbit
  isimp only [bornModeB, BornPh.mode, dataBodyB] at Hbody
  icases Hbody with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0', %hd, %hm, %hs, %γt', %γk, %γl, %γh, %γc', %nl, %hf,
    #HpR, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl, Hpin, #Hps, Htok, Htk, Hc1, Hc2, Hc3,
    Hlend, Hfr, Hroot, Hpv2⟩, Hsn, Hfl⟩
  isimp only [runFileB] at Hpin
  icases Hpin with ⟨Hlive, HpinR⟩
  have hreq := hf.2.2.2.2.1
  obtain ⟨rfl, hprov, rfl⟩ : γt = γt' ∧ r = d.prov ∧ γc = γc' := by
    simp only [Prod.mk.injEq] at hreq; exact ⟨hreq.1, hreq.2.2.1, hreq.2.2.2⟩
  imod backend.cmtInvKcH_updKB_open γB P W Pk Pkh Pr i0 (freshPendingKB gr c γc g.γb ρ r γA π qG) (kbStageIC c g.γb)
      (pendingOut ρ γc) gic gout γt Hk q
      (⊤ \ ↑dataBN) hsubCmt
      iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half n ∗ token g.γpf)
      iprop(srvLive ρ ∗ monoNatAuthOwn g.γb (1 : Qp).half 2 ∗ preFinB g.γpf g.γb 2 ∗ monoNatLbOwn g.γb 2)
      (fun Dl Dn => by
        iintro HK ⟨Hlive, Hbit, Hpf0⟩
        iunfold freshPendingKB at HK
        icases writer_current ρ iprop(pendingGuard γA π qG ∗ freshKBStage gr c γc g.γb r Dl Dn)
          $$ [$Hlive $HK] with ⟨Hlive, HG, HK⟩
        ihave HK := freshKBStage_forget gr c γc g.γb r Dl Dn $$ HK
        imod kbStageB_finalize c γc g.γb g.γpf r Dl Dn n (by omega) $$ Hbit HK Hpf0 with ⟨Hbit, HK, Hpf2⟩
        icases freshKBStage_beforeStart gr c γc g.γb r Dl Dn 2 (by decide) $$ [$Hbit $HK] with ⟨Hbit, HK⟩
        ihave #Hlb2 : monoNatLbOwn g.γb 2 $$ [Hbit]
        · iapply monoNatLbOwn_get g.γb (1 : Qp).half 2 $$ Hbit
        imodintro
        isplitl [HG HK]
        · iunfold freshPendingKB; iright; iframe HG HK
        iframe Hlive Hbit Hpf2 Hlb2)
      $$ Hci Ho Hnc [Hlive Hbit Hpf0] with ⟨Ho, Hnc, Hlive, Hbit, Hpf2, #Hlb2⟩
  · iframe Hlive Hbit Hpf0
  imod Hclose $$ [Hw Hpv Hrow Hbit Hpf2 Hv2 Htr Hcd Htd Hcm Hmr Hsc Hdbn Hlive HpinR Htok Htk Hc1 Hc2 Hc3
      Hlend Hfr Hroot Hpv2 Hsn Hfl] with -
  · inext
    ileft
    iunfold dataRepB
    iexists d
    iframe Hw Hlr Hlp Hpv Hrow
    iexists 2
    iframe Hbit Hpf2
    iexists (BornPh.running none none u (γt, i0, r, γc) false (some ρ))
    isimp only [bornModeB, BornPh.mode, dataBodyB]
    iframe Hv2 Htr Hsn Hfl
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i0', hd, hm, hs, γt, γk, γl, γh, γc, nl
    iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
    isplitr
    · ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by rw [hprov]; rfl, by decide⟩
    isimp only [runFileB]; iframe Hlive HpinR
  imodintro
  iframe Hv Ho Hnc Hlb2

end freshStageSel
end etcd_dist.Skel
end EtcdGrove
end Perennial

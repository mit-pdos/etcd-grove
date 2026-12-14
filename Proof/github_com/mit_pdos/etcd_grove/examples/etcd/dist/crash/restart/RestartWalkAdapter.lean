/-
I-R, I-B, I-W. Apply the verified restart walk at a member and return
Start's image, preserving the caller's frame on both outcomes. The WAL
commit covers the bootstrap batch even if the backend stores a prefix.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.KSwalk
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}
section
variable [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]


/-- I-R, I-B. The stopped member's deployment disables auth. Its committed
log has the initial auth state, so the walk's auth buckets are the buckets
the restart core consumes, including at a partial boot prefix. -/
theorem restartWalk_member_image (γ : SrvRaft) (ρo : ReqNames) (id i : w64)
    (A : List EntryModel) (D : backend.Data)
    (hi : imageRestAtOn ρo.rd.kv γ.boot i A A D) :
    etcdstart.memberRestartFacts (GF := GF) γ ρo id ∗ srvRLogLb ⟨γ, [], W64 0⟩ A ⊢
      |={⊤}=> ⌜imageRestAt ρo.rd.kv γ.boot i A D⌝ := by
  iintro ⟨#Hrf,#HA⟩
  iunfold etcdstart.memberRestartFacts at Hrf
  icases Hrf with ⟨%Hρ, -, #Hlog, -, -, -, -, -, #Hkv, -⟩
  obtain ⟨hr, -, -, -, -, -, hau, -⟩ := Hρ
  ihave #HL : srvRLogLb ρo.rd.raft A $$ []
  · rw [hr]; iexact HA
  imod kvAuth_st0_of_lb ρo.rd.raft ρo.rd.kv A hau $$ Hkv Hlog HL with %hst
  imodintro; ipureintro
  unfold imageRestAtOn at hi
  rw [hst] at hi
  exact hi

end

namespace etcd_dist.Skel
variable [lctx : GoLocalContext] [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- I-R. The walk establishes the restart core's actual bootstrap contract.
Inside the bootstrap batch the directory comes from the original boot
members, including those outside the current backend prefix. -/
theorem restartWalk_adapter [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (R : ImgR GF) (W : RestartWI GF) (DM : GooseLocalGS GF → RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf : GName)
    -- the raft names (`specRestartBranchAt`'s)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    -- the configuration
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    -- (W06 C2) the backend's write-buffer budget at `N`, for D1
    (HN : N + 7 + bootWB ≤ backend.wbInit)
    (Pr : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx) (F : IProp GF) :
    letI : GooseLocalGS GF := atCtx L
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI : MemStorReg GF := ⟨γ.reg⟩
    ∀ (Hbnd : threadBound GF ≤ backend.rdPoolN) (hC : walkR.callees (GF := GF) (hG := hG))
      (rd : Bool) (H : RestartHyps R W (DM L) WOc CU cfg γ id rd)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM Pr Qo Qs Sd Hn cfg γ id L γw γd γf
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo id ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRC K F cfg U γ id N dir ρo rd := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI : GooseLocalGS GF := atCtx ⟨fl, lctx, nh, gs, th, cr⟩
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  letI : MemStorReg GF := ⟨γ.reg⟩
  intro Hbnd hC rd H hCU
  haveI : Persistent (memberReceipt R (atCtx ⟨fl, lctx, nh, gs, th, cr⟩) γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  simp only [bootContractRC, KSwalk, ksSnapDir, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hpkg, #Hrf, #Hrcpt⟩
  ihave ⟨%Hinputs, #HkvG⟩ : iprop(⌜RestartTmp.kvPin γ ρo.rd.kv ∧ ps ≠ [] ∧ ps.Nodup ∧ srvBootLogOk ps γ.boot⌝ ∗
      □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv) $$ []
  · iunfold etcdstart.memberRestartFacts at Hrf
    icases Hrf with ⟨%Hρ, -, #Hsrl, -, -, -, -, -, #Hkv, -⟩
    obtain ⟨hr, h0, hch, hlog, -⟩ := Hρ
    icases kvInv_mt ρo.rd.raft ρo.rd.kv $$ Hkv with %hmt
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, -, -, -, -, -, %hv⟩
    rw [hr] at hv hmt
    isplitr
    · ipureintro
      rw [← Hvs]
      exact ⟨⟨h0, hch, hlog, hmt⟩, hv.1, hv.2.1, hv.2.2.1⟩
    · rw [← hr]; iexact Hkv
  obtain ⟨hPin, Hpsne, Hpsnd, Hlog⟩ := Hinputs
  imodintro
  iintro %Lk %Ir
  imodintro
  iintro %Φ ⟨HF, HP, Htok, Hlg, Hfg, Hoff, Hro, Ha, Htp, HL, HI⟩ HΦ
  icases HP with ⟨Hw, Hd, Hsd, Hm, #Hinv⟩
  iapply wp_fupd
  iapply (bootstrap.wp_restartWalk hC R W (DM ⟨fl, lctx, nh, gs, th, cr⟩) WOc CU CR cfg U γ id rd H hCU ρo N dir ps γw γd γf
    Lk Ir hPin Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk
    Hdir Hcok Hfnc Hns Hwd Hlen Hbnd HN) $$ [Hw Hd Hsd Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HI]
  · iframe Hpkg Hw Hd Hsd Hrcpt Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HI Hinv HkvG
  inext
  iintro %b %err ⟨Htok, Hres⟩
  icases Hres with (Herr | ⟨He, %γB, %i0, %hw, %σ, %Hs, %i, %A, %D, %mb, %u, %Hrows, #Hlb, Hmv, Hci, Hca, Hcw, Hboot, %hidx, Hwo, Hq, Hm⟩)
  · imodintro; iapply HΦ; iframe HF Htok; ileft; iframe Herr; done
  icases H.dSnapDir γd γf γB i0 D $$ Hq with ⟨Hq, %sn, %hs, Hsn⟩
  obtain ⟨h1, h2, h3, h4, himg, hst, hmem, hclaim⟩ := Hrows
  imod restartWalk_member_image γ ρo id i A D himg $$ [$Hrf $Hlb] with %hi
  imodintro
  iapply HΦ
  iframe HF Htok
  iright
  iframe He
  iexists γB, i0, hw, σ, Hs, i, A, D, mb, u
  iframe Hlb Hmv Hci Hca Hcw Hboot Hwo Hq Hm
  isplitr
  · ipureintro
    refine ⟨h1, h2, h3, h4, hi, hst, hmem, hclaim, ?_⟩
    rw [Hvs]
    exact Hdir
  isplitr
  · ipureintro; exact ⟨hidx, h4, h1, h2⟩
  iexists sn
  iframe Hsn
  ipureintro
  exact hs

/-- I-R, I-L, I-B, I-W. Selected-owner adapter: connects `bootstrap.wp_restartWalkQ`
(at `(Pr, LkP, HkOk, q)`) directly to `bootContractRCQ … (some q)`. -/
theorem restartWalk_adapterQ [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (R : ImgR GF) (W : RestartWI GF) (DM : GooseLocalGS GF → RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf : GName)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (HN : N + 7 + bootWB ≤ backend.wbInit)
    (PrR : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx) (F : IProp GF) :
    letI : GooseLocalGS GF := atCtx L
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI : MemStorReg GF := ⟨γ.reg⟩
    ∀ (Hbnd : threadBound GF ≤ backend.rdPoolN) (hC : walkR.callees (GF := GF) (hG := hG))
      (hFinPr : bootstrappedCluster.Finalize.specPr (GF := GF) (hG := hG))
      (rd : Bool) (q : Qp)
      (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
      (LkP : ReqNames → TLink GF → IProp GF)
      (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
      (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
      (hUpd : ∀ (ρ : ReqNames) (γA : ApplyNames) (r : GMap GoString backend.BktData),
        ⊢ backend.rbUpdS (Pr ρ γA) (fun _ => True) r (schema.withMemBkts r))
      (H : RestartHypsPrQ R W (DM L) WOc CU cfg γ id rd q Pr LkP HkOk QdAt)
      (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
        Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM PrR Qo Qs Sd Hn cfg γ id L γw γd γf
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo id ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRCQ K F cfg U γ id N dir ρo rd (Pr ρo) (LkP ρo) (HkOk ρo) (some q)
        (fun γA => KSwalk R W (fun L => { (DM L) with Qd := QdAt γA }) PrR Qo Qs Sd Hn
          cfg γ id L γw γd γf) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI : GooseLocalGS GF := atCtx ⟨fl, lctx, nh, gs, th, cr⟩
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  letI : MemStorReg GF := ⟨γ.reg⟩
  intro Hbnd hC hFinPr rd q Pr LkP HkOk QdAt hUpd H hCU
  haveI : Persistent (memberReceipt R (atCtx ⟨fl, lctx, nh, gs, th, cr⟩) γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  simp only [bootContractRCQ, KSwalk, ksSnapDir, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hpkg, #Hrf, #Hrcpt⟩
  ihave ⟨%Hinputs, #HkvG⟩ : iprop(⌜RestartTmp.kvPin γ ρo.rd.kv ∧ ps ≠ [] ∧ ps.Nodup ∧ srvBootLogOk ps γ.boot⌝ ∗
      □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv) $$ []
  · iunfold etcdstart.memberRestartFacts at Hrf
    icases Hrf with ⟨%Hρ, -, #Hsrl, -, -, -, -, -, #Hkv, -⟩
    obtain ⟨hr, h0, hch, hlog, -⟩ := Hρ
    icases kvInv_mt ρo.rd.raft ρo.rd.kv $$ Hkv with %hmt
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, -, -, -, -, -, %hv⟩
    rw [hr] at hv hmt
    isplitr
    · ipureintro
      rw [← Hvs]
      exact ⟨⟨h0, hch, hlog, hmt⟩, hv.1, hv.2.1, hv.2.2.1⟩
    · rw [← hr]; iexact Hkv
  obtain ⟨hPin, Hpsne, Hpsnd, Hlog⟩ := Hinputs
  imodintro
  iintro %Lk %Ir
  imodintro
  iintro %Φ ⟨HF, HP, Htok, Hlg, Hfg, Hoff, Hro, Ha, Htp, HL, #HLkP, HI⟩ HΦ
  icases HP with ⟨Hw, Hd, Hsd, Hm, #Hinv⟩
  iapply wp_fupd
  iapply (bootstrap.wp_restartWalkQ hC hFinPr R W (DM ⟨fl, lctx, nh, gs, th, cr⟩) WOc CU CR cfg U γ id rd q
    Pr LkP QdAt HkOk
    (fun ρ γA δ P h => δ = γA ∧ HkOk ρ δ P h) (fun _ _ _ _ h => ⟨rfl, h⟩) hUpd H hCU ρo N dir ps γw γd γf Lk Ir hPin Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk
    Hdir Hcok Hfnc Hns Hwd Hlen Hbnd HN) $$ [Hw Hd Hsd Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HI]
  · iframe Hpkg Hw Hd Hsd Hrcpt Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HLkP HI Hinv HkvG
  inext
  iintro %b %err ⟨Htok, Hres⟩
  icases Hres with (Herr | ⟨He, %γB, %i0, %hw, %σ, %Hs, %i, %A, %D, %mb, %u, %Hk, %γA, %Hrows, #Hlb, Hmv, Hci, Hca, Hcw, Hboot, %hidx, Hwo, Hq, Hm⟩)
  · imodintro; iapply HΦ; iframe HF Htok; ileft; iframe Herr; done
  icases H.dSnapDir γA γd γf γB i0 D $$ Hq with ⟨Hq, %sn, %hs, Hsn⟩
  obtain ⟨h1, h2, h3, h4, himg, hst, hmem, hclaim⟩ := Hrows
  imod restartWalk_member_image γ ρo id i A D himg $$ [$Hrf $Hlb] with %hi
  imodintro
  iapply HΦ
  iframe HF Htok
  iright
  iframe He
  iexists γB, i0, hw, σ, Hs, i, A, D, mb, u, Hk, γA
  iframe Hlb Hmv Hci Hca Hcw Hboot Hwo Hq Hm
  isplitr
  · ipureintro
    refine ⟨h1, h2, h3, h4, hi, hst, hmem, hclaim, ?_⟩
    rw [Hvs]
    exact Hdir
  isplitr
  · ipureintro; exact ⟨hidx, h4, h1, h2⟩
  iexists sn
  iframe Hsn
  ipureintro
  exact hs

/-- I-R, I-L, I-B, I-W. Saved-CI selected-owner adapter: connects `bootstrap.wp_restartWalkQS`
(at `(TMs, Pr, LkP, HkOk, q)`) directly to `bootContractRCQ` parameterized by `CIPs := fun g γA => ciSaved g γ.cl γA`,
`TMs`, and `Sel := fun i _ k => iprop(∃ g tag, bootSeal g i ∗ k g tag)`. -/
theorem restartWalk_adapterQS [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (R : ImgR GF) (W : RestartWI GF) (DM : GooseLocalGS GF → RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf : GName)
    (Hvs : γ.vs = ps) (Hvsb : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps)
    (Hid : id = bootGo.id cfg U) (HidOk : bootGo.idRaftOk cfg U)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (HN : N + 7 + bootWB ≤ backend.wbInit)
    (PrR : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx) (F : IProp GF) :
    letI : GooseLocalGS GF := atCtx L
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI : MemStorReg GF := ⟨γ.reg⟩
    ∀ (Hbnd : threadBound GF ≤ backend.rdPoolN) (hC : walkR.callees (GF := GF) (hG := hG))
      (hFinPr : bootstrappedCluster.Finalize.specPr (GF := GF) (hG := hG))
      (rd : Bool) (q : Qp)
      (TMs : Option Nat → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF)
      (Pr : ReqNames → ApplyNames → GMap GoString backend.BktData → IProp GF)
      (LkP : ReqNames → TLink GF → IProp GF)
      (HkOk : ReqNames → ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop)
      (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
      (hUpd : ∀ (ρ : ReqNames) (γA : ApplyNames) (r : GMap GoString backend.BktData),
        ⊢ backend.rbUpdS (Pr ρ γA) (fun _ => True) r (schema.withMemBkts r))
      (H : RestartHypsPrQTM R W (DM L) WOc CU cfg γ id rd q TMs Pr LkP HkOk QdAt)
      (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
        Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM PrR Qo Qs Sd Hn cfg γ id L γw γd γf
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo id ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRCQ K F cfg U γ id N dir ρo rd (Pr ρo) (LkP ρo) (HkOk ρo) (some q)
        (fun γA => KSwalk R W (fun L => { (DM L) with Qd := QdAt γA }) PrR Qo Qs Sd Hn
          cfg γ id L γw γd γf)
        (CIPs := fun g γA => ciSaved g γ.cl γA)
        (TMs := TMs)
        (Sel := fun i _ k => iprop(∃ g tag, bootSeal g i ∗ k g tag)) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI : GooseLocalGS GF := atCtx ⟨fl, lctx, nh, gs, th, cr⟩
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  letI : MemStorReg GF := ⟨γ.reg⟩
  intro Hbnd hC hFinPr rd q TMs Pr LkP HkOk QdAt hUpd H hCU
  haveI : Persistent (memberReceipt R (atCtx ⟨fl, lctx, nh, gs, th, cr⟩) γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  simp only [bootContractRCQ, KSwalk, ksSnapDir, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hpkg, #Hrf, #Hrcpt⟩
  ihave ⟨%Hinputs, #HkvG⟩ : iprop(⌜RestartTmp.kvPin γ ρo.rd.kv ∧ ps ≠ [] ∧ ps.Nodup ∧ srvBootLogOk ps γ.boot⌝ ∗
      □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv) $$ []
  · iunfold etcdstart.memberRestartFacts at Hrf
    icases Hrf with ⟨%Hρ, -, #Hsrl, -, -, -, -, -, #Hkv, -⟩
    obtain ⟨hr, h0, hch, hlog, -⟩ := Hρ
    icases kvInv_mt ρo.rd.raft ρo.rd.kv $$ Hkv with %hmt
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, -, -, -, -, -, %hv⟩
    rw [hr] at hv hmt
    isplitr
    · ipureintro
      rw [← Hvs]
      exact ⟨⟨h0, hch, hlog, hmt⟩, hv.1, hv.2.1, hv.2.2.1⟩
    · rw [← hr]; iexact Hkv
  obtain ⟨hPin, Hpsne, Hpsnd, Hlog⟩ := Hinputs
  imodintro
  iintro %Lk %Ir
  imodintro
  iintro %Φ ⟨HF, HP, Htok, Hlg, Hfg, Hoff, Hro, Ha, Htp, HL, #HLkP, HI⟩ HΦ
  icases HP with ⟨Hw, Hd, Hsd, Hm, #Hinv⟩
  iapply wp_fupd
  iapply (bootstrap.wp_restartWalkQS hC hFinPr R W (DM ⟨fl, lctx, nh, gs, th, cr⟩) WOc CU CR cfg U γ id rd q
    TMs Pr LkP QdAt HkOk
    (fun ρ γA δ P h => δ = γA ∧ HkOk ρ δ P h) (fun _ _ _ _ h => ⟨rfl, h⟩) hUpd H hCU ρo N dir ps γw γd γf Lk Ir hPin Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk
    Hdir Hcok Hfnc Hns Hwd Hlen Hbnd HN) $$ [Hw Hd Hsd Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HI]
  · iframe Hpkg Hw Hd Hsd Hrcpt Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HLkP HI Hinv HkvG
  inext
  iintro %b %err ⟨Htok, Hres⟩
  icases Hres with (Herr | ⟨He, %γB, %i0, %hw, %σ, %Hs, %i, %A, %D, %mb, %u, %Hk, %γA, %gBoot, %tag, %Hrows, #Hlb, Hmv, Hci, Hca, Hcw, #Hseal, Hboot, %hidx, Hwo, Hq, Hm⟩)
  · imodintro; iapply HΦ; iframe HF Htok; ileft; iframe Herr; done
  icases H.dSnapDir γA γd γf γB i0 D $$ Hq with ⟨Hq, %sn, %hs, Hsn⟩
  obtain ⟨h1, h2, h3, h4, himg, hst, hmem, hclaim⟩ := Hrows
  imod restartWalk_member_image γ ρo id i A D himg $$ [$Hrf $Hlb] with %hi
  imodintro
  iapply HΦ
  iframe HF Htok
  iright
  iframe He
  iexists γB, i0, hw, σ, Hs, i, A, D, mb, u, Hk, γA
  iframe Hlb Hmv Hci Hca Hcw
  isplitr
  · ipureintro
    refine ⟨h1, h2, h3, h4, hi, hst, hmem, hclaim, ?_⟩
    rw [Hvs]
    exact Hdir
  iexists gBoot, tag
  iframe Hseal Hboot Hwo Hq Hm
  isplitr
  · ipureintro; exact ⟨hidx, h4, h1, h2⟩
  iexists sn
  iframe Hsn
  ipureintro
  exact hs
end etcd_dist.Skel
end Perennial.EtcdGrove

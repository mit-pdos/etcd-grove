/- Package a guarded bootstrap walk for NewServer. The recovered model is
   expressed at the stopped names, while the live gate uses the new names. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBootstrapPreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.KSwalk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
@[expose] public section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}
namespace etcd_dist.Skel
variable [lctx : GoLocalContext] [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `restartWalk_adapterPreH` for any predicate of the error (p2-su-err). -/
theorem restartWalk_adapterPreHErr (Ew : GoInterface → IProp GF) [hPE : ∀ e, Persistent (Ew e)] (Er : GoInterface → IProp GF) (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) [HasExt reflectExt] [inj : go.BasicIntoValInj]
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (R : ImgR GF) (W : RestartWI GF) (DM : GooseLocalGS GF → RestartDM GF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp GF) (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (ρo : ReqNames) (N : Nat) (dir : w64 → List GoString) (ps : List w64) (γw γd γf : GName)
    (Hvs : γ.vs = ps) (Hpss : ps.Pairwise (fun a b => uint.Z a < uint.Z b))
    (Hps0 : W64 0 ∉ ps) (Hidps : id ∈ ps)
    (HidR : id ≠ W64 18446744073709551615 ∧ id ≠ W64 18446744073709551614)
    (Hdir : ∀ f ∈ ps, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dir f))
    (Hcok : bootCfgOk cfg) (HT : T cfg.PeerTLSInfo') (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (Hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (Hlen : cfg.DataDir'.length < 2 ^ 60)
    (HN : N + 7 + bootWB ≤ backend.wbInit)
    (PrR : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (Hn : GooseLocalGS GF → GName → IProp GF)
    (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx)
    [hA : ErrAny (hG := ⟨G, atCtx L⟩) Er] (F : IProp GF) (au : Bool) (lm : lease.Mode) :
    letI : GooseLocalGS GF := atCtx L
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI : MemStorReg GF := ⟨γ.reg⟩
    ∀ (Hbnd : threadBound GF ≤ backend.rdPoolN) (hC : walkR.calleesErr T Ew Er (GF := GF) (hG := hG))
      (hFinPr : finalizePreHSpecErr Er (GF := GF) (hG := hG)) (HdbOk : storage.dbOpensOk)
      (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
      (H : RestartHypsPreHErr Ew Er R W (DM L) WOc CU cfg γ id QdAt)
      (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
        Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM PrR Qo Qs Sd Hn cfg γ id L γw γd γf
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo id (au := au) (lm := lm) ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRCQPreHErr Er K F cfg γ id N dir ρo γ.boot.length
        (fun γA ρw => KSwalk R W (fun L => { (DM L) with Qd := QdAt ρw γA }) PrR Qo Qs Sd Hn
          cfg γ id L γw γd γf) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI : GooseLocalGS GF := atCtx ⟨fl, lctx, nh, gs, th, cr⟩
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  letI : MemStorReg GF := ⟨γ.reg⟩
  intro Hbnd hC hFinPr HdbOk QdAt H hCU
  haveI : Persistent (memberReceipt R (atCtx ⟨fl, lctx, nh, gs, th, cr⟩) γw γd) := by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  simp only [bootContractRCQPreHErr, KSwalk, ksSnapDir, Bool.false_eq_true, ↓reduceIte]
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
  iintro %ρ %γil %γs %Ir %hn
  obtain ⟨HrN, Hraft⟩ := hn
  imodintro
  iintro %Φ ⟨HF, HP, Htok, Hlg, Hfg, Hoff, Ha, Htp, #HkvNew, HL, Hgate, HI⟩ HΦ
  icases HP with ⟨Hw, Hd, Hsd, Hm, #Hinv⟩
  ihave %hmt := kvInv_mt ⟨γ, [], W64 0⟩ ρ.rd.kv $$ HkvNew
  have hPinNew : RestartTmp.kvPin γ ρ.rd.kv := by
    obtain ⟨-, h2, h3, h4, -⟩ := HrN.2.1
    exact ⟨h2.symm.trans hPin.1, h3.symm.trans hPin.2.1, h4.symm.trans hPin.2.2.1, hmt⟩
  iapply wp_fupd
  iapply (bootstrap.wp_proofRestartWalkPreHErr Ew Er T R W (DM ⟨fl, lctx, nh, gs, th, cr⟩) WOc CU CR cfg γ id
    QdAt hC hFinPr H hCU ρ N dir ps γw γd γf γil γs Ir Hraft hPinNew Hvs Hpss Hpsne Hpsnd Hps0 Hidps Hlog HidR
    Hdir Hcok HT Hfnc Hns Hwd Hlen HdbOk Hbnd HN) $$ [Hw Hd Hsd Hm Htok Hlg Hfg Hoff Ha Htp HL Hgate HI]
  · iframe Hpkg Hw Hd Hsd Hrcpt Hm Htok Hlg Hfg Hoff Ha Htp HL Hgate HI Hinv HkvNew
  inext
  iintro %b %err ⟨Htok, Hres⟩
  icases Hres with (Herr | ⟨He, %γB, %i0, %hw, %σ, %Hs, %i, %A, %D, %mb, %u, %Hk, %γA, %gBoot, %tag, %ρw, %Hrows, #Hlb, Hmv, Hci, Hca, Hcw, #Hseal, #Hseal0, Hboot, HpreCert, %hidx, Hwo, Hq, Hm⟩)
  · imodintro; iapply HΦ; iframe HF Htok; ileft; iframe Herr; done
  icases H.dSnapDir ρw γA γd γf γB i0 D $$ Hq with ⟨Hq, %sn, %hs, Hsn⟩
  obtain ⟨h1, h2, hit, h3, h4, himg, hst, hmem, hclaim⟩ := Hrows
  rw [kvPin_imageRestAtOn (γ := γ) (γk := ρ.rd.kv) (γk' := ρo.rd.kv) hPinNew hPin] at himg
  rw [restartNames_kvModel HrN, restartNames_crevOf HrN] at hst
  rw [restartNames_kvClaim HrN] at hclaim
  ihave HmvOld : mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u $$ [Hmv]
  · rw [← restartNames_kvModel HrN, ← restartNames_crevOf HrN]; iexact Hmv
  -- (#92 auth-on recovery) the image's auth buckets at the recovered state, whatever the deployment's auth setting
  have hi := imageRestAtOn_iff_G.1 himg
  imodintro
  iapply HΦ
  iframe HF Htok
  iright
  iframe He
  iexists γB, i0, hw, σ, Hs, i, A, D, mb, u, Hk, γA, gBoot, tag, ρw
  iframe Hlb HmvOld Hci Hca Hcw
  isplitr
  · ipureintro
    refine ⟨h1, h2, hit, h3, h4, hi, hst, hmem, hclaim, ?_⟩
    rw [Hvs]
    exact Hdir
  iframe Hseal Hseal0 Hboot HpreCert Hwo Hq Hm
  isplitr
  · ipureintro; exact ⟨hidx, h4, h1, h2⟩
  iexists sn
  iframe Hsn
  ipureintro
  exact hs

theorem restartWalk_adapterPreH [HasExt reflectExt] [inj : go.BasicIntoValInj]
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
    (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx) (F : IProp GF) (au : Bool) (lm : lease.Mode) :
    letI : GooseLocalGS GF := atCtx L
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI : MemStorReg GF := ⟨γ.reg⟩
    ∀ (Hbnd : threadBound GF ≤ backend.rdPoolN) (hC : walkR.callees (GF := GF) (hG := hG))
      (hFinPr : finalizePreHSpec (GF := GF) (hG := hG)) (HdbOk : storage.dbOpensOk)
      (QdAt : GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp GF)
      (H : RestartHypsPreH R W (DM L) WOc CU cfg γ id QdAt)
      (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
        Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM PrR Qo Qs Sd Hn cfg γ id L γw γd γf
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo id (au := au) (lm := lm) ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRCQPreH K F cfg U γ id N dir ρo γ.boot.length
        (fun γA ρw => KSwalk R W (fun L => { (DM L) with Qd := QdAt ρw γA }) PrR Qo Qs Sd Hn
          cfg γ id L γw γd γf) := by
  letI : GooseLocalGS GF := atCtx L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : MemStorReg GF := ⟨γ.reg⟩
  intro Hbnd hC hFinPr HdbOk QdAt H hCU
  intro K
  iintro ⟨#Hpkg, #Hrf, Hr⟩
  ihave %Hnd : ⌜ps.Nodup⌝ $$ []
  · iunfold etcdstart.memberRestartFacts at Hrf
    icases Hrf with ⟨%Hρ, -, #Hsrl, -⟩
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, -, -, -, -, -, %hv⟩
    rw [Hρ.1] at hv
    ipureintro; rw [← Hvs]; exact hv.2.1
  iapply bootContractRCQPreH_of_err
  iapply (restartWalk_adapterPreHErr (fmtErrorOk (hG := ⟨G, atCtx L⟩)) errNe (fun _ => True) R W DM WOc CU CR cfg γ id ρo N dir ps γw γd γf Hvs
    (by rw [Hvs.symm.trans Hvsb]; exact bootGo.ps_lt U _ (by rw [← Hvs.symm.trans Hvsb]; exact Hnd)) Hps0 Hidps (by rw [Hid]; exact HidOk) Hdir Hcok trivial Hfnc Hns Hwd Hlen HN PrR Qo Qs Sd Hn L hL F au lm
    Hbnd hC.toErr hFinPr HdbOk QdAt H.toErr hCU)
  iframe Hpkg Hrf Hr
end etcd_dist.Skel
end Perennial.EtcdGrove

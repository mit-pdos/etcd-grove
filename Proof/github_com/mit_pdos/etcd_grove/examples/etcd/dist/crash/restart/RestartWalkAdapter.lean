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

/-- I-R. The restart walk at KSwalk, with the commit bound of Start step D.
The WP below is the body of bootContractRC with that single bound changed. -/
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

    (Pr : GooseLocalGS GF → GName → WalH GF → StorContents → RaftState → IProp GF)
    (Qo : GooseLocalGS GF → GName → RNNames GF → IProp GF)
    (Qs : GooseLocalGS GF → GName → GName → GName → Fs.Ino → WalH GF → IProp GF)
    (Sd : GooseLocalGS GF → GName → w64 → IProp GF)
    (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx) (F : IProp GF) :
    letI : GooseLocalGS GF := atCtx L
    letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI : MemStorReg GF := ⟨γ.reg⟩
    ∀ (Hbnd : threadBound GF ≤ backend.rdPoolN) (hC : walkR.callees (GF := GF) (hG := hG))
      (H : RestartHyps R W (DM L) WOc CU cfg γ id)
    (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp GF),
      Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM Pr Qo Qs Sd cfg γ id L γw γd γf
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo id ⊢
      iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
          ({{ F ∗ K.Pb ∗ threadTok ∗ zapLoggerOk cfg.Logger' ∗
              (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
              ⌜EtcdVerifyOff (GF := GF)⌝ ∗
              bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗ srvTermPos γ.cl ∗
              Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
            (App (Val (@! bootstrap)) (Val #cfg))
          {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
              F ∗ threadTok ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ K.Eb) ∨ ⌜err = GoInterface.nil⌝ ∗
                ∃ (γB : backend.BNames) (i0 : Fs.Ino) (h : WalH GF) (σ : StorContents) (Hs : WalHist) (i : w64)
                  (A : List EntryModel) (D : backend.Data) (mb : Membership) (u : Bool),
                  ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ σ.commit ∧
                    uint.nat i = A.length ∧ imageRestAt ρo.rd.kv γ.boot i A D ∧
                    imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
                    (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                      ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs) ∧
                    -- the image's claim key's number the claim of its log (`dbImage`'s; claim tie step 4, A3)
                    claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
                      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A⌝ ∗
                  srvRLogLb ⟨γ, [], W64 0⟩ A ∗
                  mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
                  (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) ∗
                  -- (ledger 2026-12-11 change 2) the membership at `i` and the backend's stored members' row (`confRowW`:
                  -- `i`'s, one conf change ahead, or inside the boot batch the boot prefix's)
                  confAt γ.cl (uint.nat i) mb ∗ confRowW γ.cl i D mb ∗
                  bootOkRK cfg γ id N dir σ Hs i A D ∅ b (some i0) (Lk := Lk) (Ir := Ir) (hw := some h)
                    (γo := some γB) ∗
                  K.Qb γB i0 h σ Hs i A D) }})) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI : GooseLocalGS GF := atCtx ⟨fl, lctx, nh, gs, th, cr⟩
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  letI : MemStorReg GF := ⟨γ.reg⟩
  intro Hbnd hC H hCU
  simp only [KSwalk, ksSnapDir, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hpkg, #Hrf⟩
  ihave %Hinputs : iprop(⌜RestartTmp.kvPin γ ρo.rd.kv ∧ ps ≠ [] ∧ ps.Nodup ∧ srvBootLogOk ps γ.boot⌝) $$ []
  · iunfold etcdstart.memberRestartFacts at Hrf
    icases Hrf with ⟨%Hρ, -, #Hsrl, -, -, -, -, -, #Hkv, -⟩
    obtain ⟨hr, h0, hch, hlog, -⟩ := Hρ
    icases kvInv_mt ρo.rd.raft ρo.rd.kv $$ Hkv with %hmt
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, -, -, -, -, -, %hv⟩
    rw [hr] at hv hmt
    ipureintro
    rw [← Hvs]
    exact ⟨⟨h0, hch, hlog, hmt⟩, hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨hPin, Hpsne, Hpsnd, Hlog⟩ := Hinputs
  imodintro
  iintro %Lk %Ir
  imodintro
  iintro %Φ ⟨HF, HP, Htok, Hlg, Hfg, Hoff, Hro, Ha, Htp, HL, HI⟩ HΦ
  icases HP with ⟨Hw, Hd, Hsd, Hm, #Hinv⟩
  iapply wp_fupd
  iapply (bootstrap.wp_restartWalk hC R W (DM ⟨fl, lctx, nh, gs, th, cr⟩) WOc CU CR cfg U γ id H hCU ρo N dir ps γw γd γf
    Lk Ir hPin Hvs Hvsb Hpsne Hpsnd Hps0 Hidps Hlog Hid HidOk
    Hdir Hcok Hfnc Hns Hwd Hlen Hbnd) $$ [Hw Hd Hsd Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HI]
  · iframe Hpkg Hw Hd Hsd Hm Htok Hlg Hfg Hoff Hro Ha Htp HL HI Hinv
  inext
  iintro %b %err ⟨Htok, Hres⟩
  icases Hres with (Herr | ⟨He, %γB, %i0, %hw, %σ, %Hs, %i, %A, %D, %mb, %u, %Hrows, #Hlb, Hmv, Hci, Hca, Hcw, Hboot, %hidx, Hwo, Hq, Hm⟩)
  · imodintro; iapply HΦ; iframe HF Htok; ileft; iframe Herr; done
  icases H.dSnapDir γd γf γB i0 D $$ Hq with ⟨Hq, %sn, %hs, Hsn⟩
  obtain ⟨h1,h2,h3,h4,himg,hrest⟩ := Hrows
  imod restartWalk_member_image γ ρo id i A D himg $$ [$Hrf $Hlb] with %hi
  imodintro
  iapply HΦ
  iframe HF Htok
  iright
  iframe He
  iexists γB, i0, hw, σ, Hs, i, A, D, mb, u
  iframe Hlb Hmv Hci Hca Hcw Hboot Hwo Hq Hm
  isplitr
  · ipureintro; exact ⟨h1,h2,h3,h4,hi,hrest⟩
  isplitr
  · ipureintro; exact ⟨hidx, h4, h1, h2⟩
  iexists sn
  iframe Hsn
  ipureintro
  exact hs
end etcd_dist.Skel
end Perennial.EtcdGrove

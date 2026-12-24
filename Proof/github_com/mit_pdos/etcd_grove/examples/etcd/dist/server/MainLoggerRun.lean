/-
`MainLogger`'s run, generic in the keep mode `K` and the lessor name `γl` (P4-11, moved here by P4-12 out of the
proof module `MainLogger.lean` so that the defs-tier crash boot `crash/MemberCrashBoot.lean` can use it): the
`NewServer` step `MainLogger.nsStepC`, the `Serve` step `MainLogger.serveStepC` and the run `MainLogger.wp_proofRunC`.
`MainLogger.wp_proof`'s auth-off case is its instance `K = false`; the member's crash boot (P4) its instance
`K = true` at a fresh lessor name.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.proxyEnvSet
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.inCluster
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.serverConfig
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__CorruptionChecker
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCorruptMonitors
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.holdForever
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PeerServeDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDist
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify
public import Spec.net.ListenProto
public import Spec.google_golang_org.protobuf.proto.MarshalBootConfChange
public import Proof.go_etcd_io.raft.v3.BootMarshal
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.AllocN
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberSplit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberBuiltK
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AddrPlain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVTrivialSrc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HealthProto

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The `NewServer` step of `MainLogger.wp_proofRunC`** (P4-11): given `serverConfig`'s post at the member's
configuration `cv` and peer list `pl`, `proxyEnvSet`'s `noProxyEnv` and the thread token, `NewServer` at that
configuration either fails (the token back) or builds the member at keep mode `K` and some lessor name `γl`
satisfying `Pl` (`memberBuiltLK K … γl`, not yet served; P4-33: `γl` existential, so that a restart can build at
the recovered lessor's name, `Pl` pinning it where the caller knows it), at the network names `γn` (#84 S4: the
caller's, the start's `memberNet`; until then the post's, at the member's record `γ` and directory `dirD d`), its
request names' KV names `kvCongr` to the view `Γ`'s. What the caller's proof of this step uses (the start's
resources) is captured by the wand. -/
def MainLogger.nsStepC (K : Bool) (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config)
    (lg : Loc) (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (γn : NetNames GF)
    (idm : w64) (lm : lease.Mode) (Γ : DistView)
    -- (#99 boot8, 2026-12-19) what the built row's request names satisfy (default: `kvCongr` to the view's; the dist
    -- member's run adds `v3rpc.memberOf`, the source of the peer hashKV route's answer contract, `wp_proofRunC`'s `hSrc`)
    (ReqOK : ReqNames → Prop := fun ρ => kvCongr ρ.rd.kv Γ.kv) : IProp GF :=
  iprop(∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cluster : Loc) (M : GMap GoString GoSlice)
      (pu cu : GoSlice) (fgp : Loc) (bch : Bool) (Φe : val → IProp GF),
    (⌜cfg = memberCfg cv lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∧ fgp ≠ null ∧
        (∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name')) ∧ 0 ≤ sint.Z cv.CorruptCheckTime'⌝ ∗
      cluster ↦$□ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n) ∗
      pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
      isFeatureGate (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"CompactHashCheck" bch ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"LeaseCheckpoint" false ∗
      noProxyEnv (hG := hG) ∗ threadTok) -∗
    -- (#99 boot2, 2026-12-19) `restart := wal.Exist(cfg.WALDir())`, then `NewServer`
    (∀ rb : Bool, (∀ Φ : val → IProp GF,
      (∀ (srv : Loc) (err : GoInterface),
        ((⌜err ≠ GoInterface.nil⌝ ∗ threadTok) ∨
          (⌜err = GoInterface.nil⌝ ∗ threadTok ∗
            ∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (γl : GName),
              ⌜ReqOK ρ ∧ Pl γl⌝ ∗
              -- (#99 boot2) the initial corruption check's checker, at a restart (a first start's `Exist` answers
              -- `false`: no initial check); (boot3) its resource given back into the built member
              ((⌜rb = false⌝ ∗ memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl) ∨
                srvInitCheckOk srv (memberBuiltLK K srv ρ E₀ lg γn idm (2 ^ 48 - 1) false lm γl)))) -∗
          Φ (PairV #srv #err)) -∗
      WP (App (Val (@! NewServer)) (Val #cfg)) {{ Φ }}) -∗ Φe #rb) -∗
    WP (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir')) {{ Φe }})

/-- **The `Serve` step of `MainLogger.wp_proofRunC`** (P4-11): `etcdstart.Serve` at the member's client address, from
the started member at keep mode `K` and lessor name `γl` (`memberUpLK K … γl`), its request names' KV names
`kvCongr` to the view `Γ`'s. At `K = false` from `Serve_dist.spec`, at `K = true` from `Serve_dist.specCanon`. -/
abbrev MainLogger.serveStepC [π : NetProtoGS] (K : Bool) (γl : GName) (lg : Loc) (m : Member) (idm : w64)
    (lm : lease.Mode) (Γ : DistView) : Prop :=
  ∀ (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (γn : NetNames GF), kvCongr ρ.rd.kv Γ.kv →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
        zapLoggerOk lg ∗ etcdstart.memberUpLK K s ρ E₀ lg γn idm lm γl true ∗
        -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction
        kvWlIs Γ.kv none ∗
        etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
        (Val #m.client))
    {{ (err : GoInterface), RET #err; True }}

/-- **What a started member's health endpoints use of it**, before it is ready, in a deployment with auth off. -/
theorem memberUpLK_health (K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (wt : Bool) :
    memberUpLK (GF := GF) K s ρ E₀ lg γn id lm γl wt ⊢ memberUpLK K s ρ E₀ lg γn id lm γl wt ∗
      ∃ (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.kv.au = false⌝ ∗
        etcdhttp.healthReadSrv s E ρ' ρ.rd ∗ srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd := by
  iintro H
  iunfold memberUpLK at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hrp, #Hvp, #Hrv, #Hcvo, #Hq, #Hr, #Hlb, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, #Hcca⟩
  isplitl
  · iunfold memberUpLK
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    iframe Hrp Hvp Hrv Hcvo Hq Hr Hlb Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
  iexists E, { ρ with wait := γw }
  isplitr
  · ipureintro; exact HE.2.1
  iframe Hrv Hrp
  iapply etcdhttp.healthReadSrv_of_member s E { ρ with wait := γw } ρ.rd
  iframe Hq Hr Hlb Hrv Hcca
  iintro !> %h
  exact absurd (HE.2.1.symm.trans h) (by decide)

/-- The same with auth on. -/
theorem memberUpOnL_health (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (lm : lease.Mode) (γl : GName) (hau : ρ.kv.au = true) :
    memberUpOnL (GF := GF) s ρ E₀ lg γn id γa lm γl ∗ srvRootAuth s γa ∗
        srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ⊢
      memberUpOnL s ρ E₀ lg γn id γa lm γl ∗
      ∃ (E : apply.AEnv GF) (ρ' : ReqNames), ⌜ρ'.kv.au = true⌝ ∗
        etcdhttp.healthReadSrv s E ρ' ρ.rd ∗ srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd := by
  iintro ⟨H, #Hroot, #Hcca⟩
  iunfold memberUpOnL at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hrp, #Hvp, #Hrv, #Hcvo, #Hq, #Hr, #Hlb, H⟩
  isplitl
  · iunfold memberUpOnL
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    iframe Hrp Hvp Hrv Hcvo Hq Hr Hlb H
  iexists E, { ρ with wait := γw }
  isplitr
  · ipureintro; exact hau
  iframe Hrv Hrp
  iapply etcdhttp.healthReadSrv_of_member s E { ρ with wait := γw } ρ.rd
  have e : ({ ρ with wait := γw } : ReqNames).kv.au = (AuthC.on γa).isOn := hau
  rw [e]
  iframe Hq Hr Hlb Hrv Hcca
  iintro !> -
  iapply srvRootAuthAt_intro s E.authMode γa HE.2.1
  iexact Hroot

set_option maxHeartbeats 6400000 in
/-- **`MainLogger`'s run, generic in the keep mode `K` and the lessor name `γl` (chosen by the `NewServer` step)** (P4-11; `specC`'s shape,
`notes/etcd-crash-t7.md` § "P4-10", placed as a proof-tier lemma by etcd-grove-03): auth off, the start's resources
abstract (captured by the `NewServer` step `MainLogger.nsStepC`), the `Serve` step a hypothesis (`hServe`).
`proxyEnvSet`, `inCluster` and `serverConfig` as `MainLogger.wp_proof`'s, then the step, then the run after
`NewServer` at `K`: split, `Start` (`wp_Start_builtLK K`), the peer listener and handler, `ReadyNotify`, `Serve`,
`holdForever`. The `Serve` step is taken at every lessor name `γl` satisfying `Pl`, since the `NewServer` step
chooses it (P4-33). `MainLogger.wp_proof`'s auth-off case is the instance `K = false`, `Pl = (· = c.ls idm)`; the
member's crash boot (P4) the instance `K = true`, `Pl = fun _ => True`. -/
theorem MainLogger.wp_proofRunC
    (wp_proxyEnvSet : proxyEnvSet.spec (GF := GF) (hG := hG))
    (wp_inCluster : inCluster.spec (GF := GF) (hG := hG))
    (wp_serverConfig : serverConfig.spec (GF := GF) (hG := hG))
    (wp_WALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (wp_CorruptionChecker : EtcdServer.CorruptionChecker.spec (GF := GF) (hG := hG))
    (wp_Start : EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true))
    (wp_ListenProto : net.Listen.specProto (GF := GF) (hG := hG))
    (wp_NewPeerHandler_dist : NewPeerHandler_dist.spec (GF := GF) (hG := hG))
    (wp_PeerServe_dist : PeerServe_dist.specG (GF := GF) (hG := hG))
    (wp_ReadyNotify : EtcdServer.ReadyNotify.spec (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    -- (#102 item 9) the member's health endpoints
    (wp_HandleHealth : etcdhttp.HandleHealth.spec (GF := GF) (hG := hG))
    (wp_Alarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG))
    [π : NetProtoGS] [ThreadBoundLe GF (2 ^ 28)] (Hrb48 : receiptBound GF ≤ 2 ^ 48) (HLv : srvLevels (GF := GF))
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (K : Bool) (Pl : GName → Prop) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (d : Deployment) (i : Nat) (m : Member) (γ : SrvRaft) (γn : NetNames GF) (idm : w64) (lm : lease.Mode)
    (Γ : DistView) (HγnN : γn.N = srvNet γ) (Hγndir : γn.dir = dirD d)
    (Hwf : d.WellFormed) (Hm : d.members[i]? = some m) (Hdir : go!"http://" ++ m.peer ∈ dirD d idm)
    (hServe : ∀ γl, Pl γl → MainLogger.serveStepC (GF := GF) (hG := hG) K γl lg m idm lm Γ)
    -- (#99 boot8, 2026-12-19) what the `NewServer` step's request names satisfy (`nsStepC`'s `ReqOK`), at least
    -- `kvCongr` to the view's
    (ReqOK : ReqNames → Prop := fun ρ => kvCongr ρ.rd.kv Γ.kv)
    (hReq : ∀ ρ, ReqOK ρ → kvCongr ρ.rd.kv Γ.kv := by intro ρ h; exact h)
    -- (#99, helper "http", 2026-12-19) the peer hashKV route's answer contract `Hk` (default: none), its content
    -- implying the network's `hkv` claim (default: `γn` is `memberNet …`, which claims nothing), and its source at
    -- every started member (default: `hkvAnsSrc_trivial`)
    (Hk : HkvAns GF := fun _ _ => iprop(True))
    (HγnHk : ∀ (R : http.HReq) (w : List w8), hkvBodyOk Hk R w ⊢ γn.hkv R w := by hkv_tie_trivial)
    (hSrc : ∀ (s : Loc) (E : apply.AEnv GF) (ρ ρ0 : ReqNames), ReqOK ρ0 → ρ.rd = ρ0.rd →
      srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ Hk := by hkv_src_trivial) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
        http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) ∗
        etcdAddrAt (Gg := hG.goose_globalGS) m.client Γ idm ∗
        -- (#102 item 9) its health address's protocol, if it has one
        healthAddrPlain false m.health ∗
        -- (FIT (A) step 2, #81) the cluster's KV workload pinned at no restriction
        kvWlIs Γ.kv none ∗
        -- the program's start is over (2026-12-24)
        startOver ∗
        MainLogger.nsStepC K Pl cv lg (d.members.map peerOf) γn idm lm Γ ReqOK }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
        (Val #lg))
    {{ RET #(); True }} := by
  have HrbN : receiptBound GF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  wp_start as ⟨#Hzlg, Htok, #Hcfg, #Hown, #Hat, #Hha, #Hpin, #Hover, HNS⟩
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m', %Hm', #Hcl⟩
  obtain ⟨Hm'', Hcv⟩ := Hm'
  obtain rfl : m = m' := Option.some.inj (Hm.symm.trans Hm'')
  generalize hcl : cv.Cluster' = cl at Hcv
  subst Hcv
  obtain ⟨-, Hnnd, -, -, -⟩ := Hwf.members
  ihave #Pes : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  (try wp_auto)
  -- `proxyEnvSet()`: return if set
  ihave #Ptl : isPkgInit (PROP := IProp GF) pkg_id.internal.testlog $$ []
  · iPkgInit
  wp_apply wp_proxyEnvSet $$ [$Ptl] as %bp Hnp
  cases bp
  rotate_left
  · (try wp_auto)
    iapply HΦ; itrivial
  try simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hnp with #Hnp0
  ihave #Hnp := noProxyEnv_intro $$ [$Hnp0 $Hover]
  (try wp_auto)
  -- `!inCluster(c)`: return
  wp_apply (wp_inCluster _ (d.members.map peerOf)) $$ [] as %bc -
  · iExactEq Hcl; rfl
  cases bc
  · simp only [Bool.not_false]
    (try wp_auto)
    iapply HΦ; itrivial
  simp only [Bool.not_true]
  (try wp_auto)
  -- `serverConfig(c, lg)`
  wp_apply (wp_serverConfig _ (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd)) $$ []
    as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfic, #Hfgc, #Hflc, -⟩
  · isplitr
    · iExactEq Hcl; rfl
    iexact Hzlg
  (try wp_auto)
  -- (#99 boot2) `restart := wal.Exist(cfg.WALDir())`: `WALDir()` the dedicated WAL directory
  ihave #Hpcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  have Hwne : cfg.DedicatedWALDir' ≠ [] := by
    rw [Hsc.1]; simp [memberCfg]
  ipersist cfg
  ihave #Hcfgf := cfg
  iStructNamed Hcfgf
  wp_apply (wp_WALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) $$ [] as -
  · iframe #
  -- the `NewServer` step: `wal.Exist`, then `NewServer`
  iunfold MainLogger.nsStepC at HNS
  wp_apply HNS $$ [Htok] as %rb HNSW
  · isplitr
    · ipureintro; exact ⟨Hsc.1, Hsc.2.1, Hsc.2.2, by simpa [configOf] using Hwf.checkPeriods.1⟩
    iframe
    iframe #
    isplitr
    · iExactEq Hpu; rfl
    iExactEq Hcu; rfl
  (try wp_auto)
  wp_apply HNSW as %srv %err Hres
  icases Hres with (⟨%Herr, Htok⟩ | ⟨%Herr, Htok, %ρ, %E₀, %γl, %Hγn, Hic⟩)
  · -- `NewServer` failed: return
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Herr
  -- (#99 boot2) `if restart && c.InitialCorruptCheck { if err := s.CorruptionChecker().InitialCheck(); err != nil { panic } }`
  icases Hic with (⟨%Hrb, Hmb⟩ | Hic)
  focus
    subst Hrb
    (try wp_auto)
  rotate_left
  focus
    iunfold srvInitCheckOk at Hic
    icases Hic with ⟨%cc, %Ric, #Hccf, #Hict, HRic, HQic⟩
    cases rb
    focus
      iapply fupd_wp
      imod HQic $$ HRic with Hmb
      imodintro
      (try wp_auto)
    rotate_left
    focus
      rcases hic : d.cfg.initialCorruptCheck with _ | _
      focus
        iapply fupd_wp
        imod HQic $$ HRic with Hmb
        imodintro
        try simp only [configOf, hic]
        (try wp_auto)
      rotate_left
      focus
        try simp only [configOf, hic]
        (try wp_auto)
        -- the check runs: `s.CorruptionChecker().InitialCheck()` returns `nil`
        wp_apply (wp_CorruptionChecker srv (GoInterface.ok cc)) $$ []
        · iframe #
        (try wp_auto)
        -- (#99 boot7) the check lends the main thread's level 0 (held here: before `Start`, `NewServer` gave
        -- the thread token back), the storage lock's reader slot
        icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, Htf⟩
        wp_apply Hict $$ [H0 HRic] as %e ⟨%He, H0, HRic⟩
        · iframe H0 HRic
        ihave Htok := (threadTok_level0 (GF := GF)).2 $$ [H0 Htf]
        · iframe H0 Htf
        iapply fupd_wp
        imod HQic $$ HRic with Hmb
        imodintro
        subst He
        (try wp_auto)
  all_goals (
  obtain ⟨HRq, HPl⟩ := Hγn
  have Hcg := hReq ρ HRq
  -- split before `Start`: the ready channel's receiver share, the peer handler's server's resources
  icases memberBuiltLK_split K srv ρ E₀ lg γn idm (2 ^ 48 - 1) lm γl $$ Hmb with ⟨Hmb, #Hrr, %τ', #Hnm', Hsr⟩
  (try wp_auto)
  -- `s.Start()`
  wp_apply (wp_Start_builtLK wp_Start K srv ρ E₀ lg γn idm (2 ^ 48 - 1) true HrbN lm γl Hrb48) $$ [Hmb Htok]
    as ⟨Hup, -⟩
  · isplitl [Hmb]
    · iexact Hmb
    iexact Htok
  (try wp_auto)
  -- `net.Listen("tcp", c.Peer)`: at the member's own peer address
  ihave #HnetPk : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · solve_pkg_init
  wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.peer (raftProto (netRh γn))) $$ [] as %pl %lerr Hl
  · (try iframe HnetPk)
    isplitr
    · ipureintro; rfl
    iexact Hown
  icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
  rotate_left
  · cases lerr with
    | nil => exact absurd rfl Hle
    | ok ei => ?_
    (try wp_auto)
    iapply HΦ; itrivial
  subst Hle
  (try wp_auto)
  -- `go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))`
  icases memberUpLK_reqRd K srv ρ E₀ lg γn idm lm γl $$ Hup with ⟨Hup, Hlg, %onr, %Er, %ρr, %Hρr, #Hreq, #Hpso⟩
  -- (#85 h39) the thread bound `2 ^ 29` from the dist line's `2 ^ 28` (`ThreadBoundLe.pow_succ`), `srvLevels`, and the
  -- directory's distinct hosts (`dirD_ok`)
  ihave #Hsrc := hSrc srv Er ρr ρ HRq Hρr $$ Hpso
  wp_apply (wp_NewPeerHandler_dist HLv lg srv γn idm τ' onr Er ρr m.peer (by rw [Hγndir]; exact (dirD_ok Hwf).2.1)
      (by rw [Hγndir]; exact Hdir) Hmux Hk HγnHk) $$ [Hlg] as %h ⟨Hh, Hlg⟩
  · isplitr
    · iexact Hzlg
    isplitr
    · iexact Hnm'
    isplitr
    · iexact Hreq
    isplitr
    · iexact Hpso
    isplitl [Hlg]
    · iexact Hlg
    iexact Hsrc
  ihave Hup := Hup $$ Hlg
  (try wp_auto)
  wp_apply wp_fork $$ [Hsr Hlo Hh]
  · (try wp_auto)
    wp_apply (wp_PeerServe_dist pl h m.peer γn τ') $$ [Hsr Hlo Hh] as %perr -
    · isplitr
      · iexact Hown
      isplitl [Hlo]
      · iexact Hlo
      isplitl [Hh]
      · iexact Hh
      iExactEq Hsr; rfl
    ipureintro; exact isPanic_intoVal perr
  (try wp_auto)
  -- the health endpoints, at an address of their own if the member has one
  ipersist c
  ihave #Hcfl := c
  iStructNamed Hcfl
  ipersist lg
  ipersist s
  icases memberUpLK_health K srv ρ E₀ lg γn idm lm γl true $$ Hup with ⟨Hup, %Eh, %ρh, %hρh, #Hhr, #Hhv, #Hhp⟩
  wp_join (Q := fun v => iprop(⌜v = executeVal ∨ v = returnVal #()⌝)) at (if: _ then _ else _) as %hvh
  · by_cases hh : m.health = []
    · simp only [hh, _root_.decide_true, Bool.not_true]
      wp_auto
      ipureintro; exact Or.inl rfl
    simp only [hh, _root_.decide_false, Bool.not_false]
    wp_auto
    iapply fupd_wp
    imod healthServeAt_plain wp_Alarms srv Eh ρh ρ.rd m.health hh $$ [] with #Hsv
    · rw [hρh]; iframe #
    imodintro
    ihave #Hsv' := Hsv
    iunfold etcdhttp.healthServeAt at Hsv'
    icases Hsv' with ⟨%Ph, %Eh', %ρh', %γrh, %ch, %Frh, -, #Hah, -⟩
    wp_apply (wp_Listen_httpProtoAtG wp_ListenProto go!"tcp" m.health Ph) $$ [] as %hl %hlerr Hl
    · (try iframe HnetPk)
      isplitr
      · ipureintro; rfl
      iexact Hah
    icases Hl with (⟨%Hle, Hlo⟩ | %Hle)
    rotate_left
    · cases hlerr with
      | nil => exact absurd rfl Hle
      | ok ei => ?_
      wp_auto
      ipureintro; exact Or.inr rfl
    subst Hle
    wp_auto
    have hNSM := http.NewServeMux_ok (GF := GF)
    unfold http.NewServeMux_spec at hNSM
    wp_apply hNSM $$ [] as %mux Hmx
    wp_apply (etcdhttp.wp_HandleHealth_at wp_HandleHealth HLv Hmux lg mux srv m.health) $$ [Hmx] as Hmx
    · iframe Hmx; iframe #
    (try wp_auto)
    wp_apply wp_fork $$ [Hlo Hmx]
    · (try wp_auto)
      wp_apply (etcdhttp.wp_ServeHealth_at hl mux m.health) $$ [Hlo Hmx] as %herr -
      · iframe Hlo Hmx
      ipureintro; exact isPanic_intoVal herr
    (try wp_auto)
    ipureintro; exact Or.inl rfl
  rcases hvh with rfl | rfl
  rotate_left
  · wp_auto
    iapply HΦ; itrivial
  (try wp_auto)
  -- `<-s.ReadyNotify()`
  wp_apply (wp_ReadyNotify srv) $$ [] as %rdc ⟨%γrd, #Hbc⟩
  · iexact Hrr
  ihave #Hich := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
  wp_apply_core chan.wp_receive (V := Unit) rdc γrd $$ Hich
  iintro ⟨-, -, -, -⟩
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
  iintro ⟨-, -⟩
  (try wp_auto)
  -- `etcdstart.Serve(s, c.Client)`: the `Serve` step
  wp_apply (hServe γl HPl srv ρ E₀ γn Hcg) $$ [Hup] as %serr -
  · isplitr
    · iexact Hzlg
    isplitl [Hup]
    · iexact Hup
    isplitr
    · iexact Hpin
    iexact Hat
  cases serr with
  | ok ei =>
    (try wp_auto)
    iapply HΦ; itrivial
  | nil =>
  (try wp_auto)
  -- `holdForever()`: it does not return
  wp_apply wp_holdForever as HF
  iexfalso
  iexact HF)


end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end

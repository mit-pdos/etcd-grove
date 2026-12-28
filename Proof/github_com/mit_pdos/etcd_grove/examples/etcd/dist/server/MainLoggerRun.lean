/-
`MainLogger`'s run, generic in the keep mode `K` and the lessor name `γl` (P4-11, moved here by P4-12 out of the
proof module `MainLogger.lean` so that the defs-tier crash boot `crash/MemberCrashBoot.lean` can use it): the
`NewServer` step `MainLogger.nsStepC`, and what a started member's health endpoints need of it. The run itself is
`MainLogger.wp_proofRunU` (`MainLoggerRunAt.lean`, #102 item 6, 2026-12-24; until then `wp_proofRunC` here).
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

/-- **The `NewServer` step of `MainLogger`'s run** (P4-11): given `serverConfig`'s post at the member's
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
    -- member's run adds `v3rpc.memberOf`, the source of the peer hashKV route's answer contract, the run's `hSrc`)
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

/-- **What a started member's health endpoints use of it**, before it is ready, in a deployment with auth off
(persistent). It serves gRPC, so it never stops, and its serializable checks need not fail (any `fl`). -/
theorem memberUpL_health (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (lm : lease.Mode) (γl : GName) (fl : Bool) :
    memberUpL (GF := GF) s ρ E₀ lg γn id lm γl ⊢ ∃ (E : apply.AEnv GF) (ρ' : ReqNames),
      etcdhttp.healthReadSrv s E ρ' ρ.rd fl ∗ srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd true := by
  iintro H
  iunfold memberUpL at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hrp, #Hvp, #Hrv, #Hcvo, #Hq, #Hr, #Hlb, -, -, -, -, -, -, -, -, #Hcca⟩
  iexists E, { ρ with wait := γw }
  iframe Hrv
  isplitr
  rotate_left
  · iapply (srvReqPools_never s E ρ.rd).2; iframe Hrp Hvp
  iapply etcdhttp.healthReadSrv_of_member s E { ρ with wait := γw } ρ.rd fl
    (fun h => absurd (HE.2.1.symm.trans h) (by decide))
  iframe Hq Hr Hlb Hrv Hcca
  iintro !> %h
  exact absurd (HE.2.1.symm.trans h) (by decide)

/-- The same with auth on, where a check may fail in any case. -/
theorem memberUpOnL_health (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (id : w64) (γa : auth.AuthNames) (lm : lease.Mode) (γl : GName) (hau : ρ.kv.au = true) :
    memberUpOnL (GF := GF) s ρ E₀ lg γn id γa lm γl ∗ srvRootAuth s γa ∗
        srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ⊢
      ∃ (E : apply.AEnv GF) (ρ' : ReqNames),
        etcdhttp.healthReadSrv s E ρ' ρ.rd true ∗ srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd true := by
  iintro ⟨H, #Hroot, #Hcca⟩
  iunfold memberUpOnL at H
  icases H with ⟨%E, %cfg, %γw, %HE, #Hrp, #Hvp, #Hrv, #Hcvo, #Hq, #Hr, #Hlb, -⟩
  iexists E, { ρ with wait := γw }
  iframe Hrv
  isplitr
  rotate_left
  · iapply (srvReqPools_never s E ρ.rd).2; iframe Hrp Hvp
  iapply etcdhttp.healthReadSrv_of_member s E { ρ with wait := γw } ρ.rd true (fun _ => rfl)
  have e : ({ ρ with wait := γw } : ReqNames).kv.au = (AuthC.on γa).isOn := hau
  rw [e]
  iframe Hq Hr Hlb Hrv Hcca
  iintro !> -
  iapply srvRootAuthAt_intro s E.authMode γa HE.2.1
  iexact Hroot

/-- The same of a member that will be stopped, whose checks may fail with the stop. -/
theorem stopUp_health (s : Loc) (ρ : ReqNames) :
    stopUp (GF := GF) s ρ ⊢ ∃ (E : apply.AEnv GF) (ρ' : ReqNames),
      etcdhttp.healthReadSrv s E ρ' ρ.rd true ∗ srvRevokeBuilt s E ∗ srvReqPools s E ρ.rd false := by
  iintro H
  iunfold stopUp at H
  icases H with ⟨-, #Hf⟩
  iunfold stopFacts at Hf
  icases Hf with ⟨%E, %γw, #Hq, #Hr, -, #Hlb, #Hrv, #Hp, #Hcca, #Hroot⟩
  iexists E, { ρ with wait := γw }
  iframe Hrv Hp
  iapply etcdhttp.healthReadSrv_of_member s E { ρ with wait := γw } ρ.rd true (fun _ => rfl)
  iframe Hq Hr Hlb Hrv Hcca
  iexact Hroot

end proof

end server
end etcd_dist
end EtcdGrove
end Perennial

end

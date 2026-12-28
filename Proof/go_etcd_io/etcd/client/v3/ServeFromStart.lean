/-
**`v3rpc.Server`'s premises and `etcd_kv_started`'s slots, from `NewServer` and `Start`** (D19g
(b), 2026-10-18; item 9's point 7). Lean-first (no Rocq counterpart).

* (deleted by no-mode N3 m5a, 2026-12-06, with the off views' `raftKV_server`; its twin at the
  deployment's auth setting is `grpcCfgOk_of_startedM`) `grpcCfgOk_of_started`: the server's fields and contracts `v3rpc.Server` reads (`grpcCfgOk`),
  from `Start`'s views (`isServerReq`, `isServerRead`: `raftKV` through the server's linked
  specs, `raftKV_server`) and `NewServer`'s serving facts (`srvServeFacts`: the configuration
  fields) and `srvWatchBuilt` (the watchable store with its watch-token pool, which `NewServer`
  allocates), at the answers `etcd_kv_started` takes
  (`srvKVAns s E ρ γr 0 [] .none`). Two premises no construction gives, stated as such:
  `v3rpc.eofVar` (`io.EOF`'s value: Perennial's `io` fact does not keep it, D19j) (and until
  2026-11-13 `runsNoRequireLeader`), and the tracer options' slice.
  The rest of `watch.go`'s package variables (`watchVars`) comes from `isPkgInit v3rpc` (D19j,
  2026-10-18: until then the premise `watchVars`). (`membership.localKept`, the local member stays in the cluster, was
  a third until 2026-10-18: now the cluster's own fact, `localKept_of_isRaftCluster`.)
* (per-type stage B3, 2026-11-11) the run slots the served theorems took (`etcdGrpcSlots_of_started`,
  `watchRunSlots_of`, from the reader stocks `NewServer` and `Start` handed out) are gone: the served
  theorems borrow from the server's run pools (`srvRunPool`, `srvRevokeBuilt`), built at the serve step
  (`srvRunPool_init`); `grpcCfgOk_of_startedM` takes the watchable store's built part
  (`srvWatchBuilt`) instead of its reader stock.

The served theorems are unchanged: these lemmas give their premises.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWatchBuilt
public import Proof.go_etcd_io.etcd.client.v3.ServeLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A started server's process is past its start** (its rafthttp transport has `startOver`), so grpc's `EnableTracing` is `false` for good
(#102, 2026-12-25). -/
theorem tracingOff_of_isServerReqM (on : Bool) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ isServerReqM on s E ρ ⊢ |={⊤}=> tracingOff := by
  iintro ⟨#Hp, #Hsrv⟩
  ihave #Hsp := (isServerReqM_split on s E ρ).1 $$ Hsrv
  icases Hsp with ⟨⟨%v, #Hv⟩, -⟩
  iunfold srvReqFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, -, ⟨%Rd, #Htr⟩, -⟩
  iunfold rafthttp.isTransporter at Htr
  icases Htr with ⟨%ti, -, -, -, #Hover⟩
  iapply (tracingOff_of_startOver ⊤ CoPset.subseteq_top) $$ Hp Hover

/-- **`v3rpc.Server`'s premises from a started server, in the auth mode `on`** (the auth component's
stage 5; `Start.spec`'s views in the mode, `isServerReqM on`, `isServerReadM on`, `srvAuthLb`): at any KV answers
`A` the server's contract holds at (`raftKV s A`; `raftKV_serverM`'s at the mode's answers). (#102, 2026-12-25) A fancy update, for `grpcCfgOk`'s `tracingOff`. -/
theorem grpcCfgOk_of_startedM (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (tos : List GoInterface)
    (on : Bool) (A : v3rpc.KVAns GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        isServerReqM on s E ρ ∗ isServerReadM on s E γr ∗ srvAuthLb s E ∗ v3rpc.raftKV s A ∗
        srvServeFacts s E cfg ∗ srvWatchBuilt s E ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.eofVar ∗
        cfg.TracerOptions' ↦*□ tos ∗ ([∗list] o ∈ tos, otelSrvOptOk o) ∗
        (⌜cfg.EnableDistributedTracing' = false⌝ ∨ ∃ o, ⌜o ∈ tos⌝ ∗ otelSrvProvOpt o) ⊢
      |={⊤}=> ∃ C : v3rpc.GrpcCfg GF, v3rpc.grpcCfgOk s C ∗ ⌜C.A = A ∧ C.E = E ∧ C.n = cfg.MaxTxnOps'⌝ := by
  iintro ⟨#Hpkg, #Hzlg, #Hsrv, #Hsrd, #Hlb, #Hkv, #Hf, #Hwb, #Hv3, #Heof, #Htos, #Hoo, #Hprov⟩
  -- (#102, 2026-12-25) the started server's transport says that the program's start is over: grpc's `EnableTracing` is `false` for good
  imod (tracingOff_of_isServerReqM on s E ρ) $$ [] with #Htracing
  · iframe Hsrv
    iPkgInit
  imod (auth.modeTag_alloc (GF := GF) E.authMode) with ⟨%tag, #Htag⟩
  ihave #Hwv := v3rpc.watchVars_of_init $$ [Hv3 Heof]
  · iframe #
  ihave #Hkv' := Hkv
  iunfold v3rpc.raftKV at Hkv'
  icases Hkv' with ⟨-, -, -, -, #Hget⟩
  ihave #Hids := v3rpc.srvIdsOk_of_kvGetOk s _ $$ Hget
  iunfold v3rpc.kvGetOk at Hget
  icases Hget with ⟨-, -, -, #Hrs⟩
  iunfold srvServeFacts at Hf
  icases Hf with ⟨-, #Hcf⟩
  iunfold srvWatchBuilt at Hwb
  icases Hwb with ⟨%wsl, #Hkvf, %Hkvw, #Hmv⟩
  ihave #Hmvw : □ mvcc.api.isMvcc (v3rpc.wsIface wsl) E.γ $$ [Hmv]
  · rw [show v3rpc.wsIface wsl = E.kv from Hkvw.symm]; iexact Hmv
  iunfold srvServeCfg at Hcf
  icases Hcf with ⟨#Hlg0, #Hqb, #Hn, %Hmto, #Hwd, #Hmt, #Htr, #Htsl, #Hmcs, -⟩
  ihave #Hsp := (isServerReqM_split on s E ρ).1 $$ Hsrv
  icases Hsp with ⟨⟨%v, #Hv⟩, -⟩
  iunfold srvReqFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, #Hmrb, #Hfgf, #Hfg, #Hcca, #Het, #Htm, #Hauth, #HisReq, -, -,
    #Hmid, #Hlead, #Hcl, -, #Hpeers, -, -, -, -⟩
  iunfold isServerReadM at Hsrd
  icases Hsrd with ⟨%w, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨-, -, -, -, -, -, -, #Hauth', #HisAuth, #Hlgf, #Hlgn, -, -, -, -, -, -, -,
    -, -, -, #Hstp, #Hstc, #Hrb, -⟩
  icombine Hauth Hauth' gives %Hae
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, #Hrc, -⟩
  imodintro
  iexists (⟨A, E, tag, wsl, w.lg, cfg.Logger',
    cfg.QuotaBackendBytes', v.memberID, cfg.MaxTxnOps', cfg.WarningUnaryRequestDuration',
    v.cluster, w.stopping, v.tickMs, v.electionTicks, v.maxReq, v.fg, cfg.Metrics',
    cfg.EnableDistributedTracing', cfg.TracerOptions', tos, cfg.MaxConcurrentStreams'⟩ :
      v3rpc.GrpcCfg GF)
  isplitr
  · iunfold v3rpc.grpcCfgOk
    simp only
    iframe #
    isplitr
    · iunfold v3rpc.watchSrvOk
      iframe #
      rw [← Hae]
      iexact HisReq
    isplitr
    · ipureintro; exact Hmto
    isplitr
    · iunfold srvLeadInv
      iunfold srvAtomicU64 at Hlead
      iexact Hlead
    iapply membership.localKept_of_isRaftCluster
    iexact Hrc
  ipureintro; exact ⟨rfl, rfl, rfl⟩

theorem grpcCfgOk_of_startedM_law_holds : grpcCfgOk_of_startedM.law (GF := GF) (hG := hG) :=
  grpcCfgOk_of_startedM

theorem raftKV_serverM_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : v3rpc.raftKV_serverM.law (GF := GF) (hG := hG) :=
  fun s E ρ γr wl c F d na tok => v3rpc.raftKV_serverM s E ρ γr wl c F d na tok

end start

end client
end EtcdGrove
end Perennial


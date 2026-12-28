/-
`v3rpc.Server(s, tls, interceptor, gopts...)` (`v3rpc/grpc.go`; item 4, the server start): the
gRPC server etcd serves its services with. Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvGrpcStart.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLease
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.UnaryChain
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newHealthNotifier

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`Server(s, nil, nil, gopts...)`** (no TLS, no extra interceptor; `gopts` options that meet `optOk`,
read-only) returns a `*grpc.Server` being built (`grpcSrvNew`) with etcd's unary chain
`[il, im, iu]` (`newLogUnaryInterceptor(s)`'s, grpc-prometheus's, `newUnaryInterceptor(s)`'s) and
stream chain `[ims, is]` (grpc-prometheus's, transparent; `newStreamInterceptor(s)`'s, weakening the
context, `srvStreamInterceptorWOk`), the unary interceptors transparent (etcd's two with a run's
level-0 thread token as their resource, `IsCapabilityEnabled`'s; prove-ps2-cap, 2026-11-23), and
etcd's services registered: among them the KV service's `Put`, `Range`, `DeleteRange`, `Txn` on
the `*quotaKVServer` `q` over the `*kvServer` `p` (`kvRegs`) and the `Watch` stream on the
`*watchServer` `pw` (`watchSReg`; its values `R` the configuration's, its member id `C.mid` among them, #84 part 2,
ledger 2026-12-05), and the Auth service's five admin methods on the `*AuthServer`
`pa` over the server (`authRegs`, `authServerIs`), and (the lease-src plan, 2026-11-02) the Lease
service's four methods and its `LeaseKeepAlive` stream on the `*quotaLeaseServer` `ql` over the
`*LeaseServer` `pl` (`leaseRegs`, `leaseSReg`; `NewQuotaLeaseServer`'s objects), all registrations with distinct full names (stage B: what
`grpc.start'` takes); (auth-mediation M1, 2026-11-20) these registrations **exactly**
(`serverRegsOk`): every method and stream of the six services' generated descriptors, on the
service values above and the `*ClusterServer` `pc` and the `*authMaintenanceServer` `pm`, and grpc's
health service's, nothing else; given the service values' method sets (`ServerMethodSets`, Go's
type checker's facts). The server's resources come back (J8a-3: the progress interval read-only,
`NewWatchServer` no longer writes it). (2026-11-24) The unary chain is etcd's by identity
(`etcdUnaryIcs`: the three constructors' closures). (2026-12-25, real start-up P10) The services
registered so far are the seven named (`serverSvcs`): `embed.serve` registers two more on the result, which grpc
allows only under new names. (#102 item 6, 2026-12-27) The server never stops
(`srvServes`): the constructor gives `grpcServer.Stop` to the server's stop (`StopServing`), which then never runs it. -/
abbrev v3rpc.Server.specCoreOpts (optOk : GoInterface → IProp GF)
    (pre : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (post : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF → IProp GF) : Prop :=
  v3rpc.ServerMethodSets → ∀ (s : Loc) (C : v3rpc.GrpcCfg GF) (d : w64) (gsl : GoSlice) (gvs : List GoInterface),
  -- the backend stays under its quota (audit phase B3, D19h)
  -- the thread bound etcd's stream interceptor's cancellable contexts need (k8s 7f-4 item 7), and
  -- the interceptors' `IsCapabilityEnabled` (prove-ps2-cap, 2026-11-23)
  threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      pre s C ∗ srvServes s C.E ∗ srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
      srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ d ∗ ⌜sint.Z d ≤ 2 ^ 62⌝ ∗
      gsl ↦*□ gvs ∗ ([∗list] v ∈ gvs, optOk v) }}
    (App (App (App (App (Val (@! v3rpc.Server)) (Val #s)) (Val #(null : Loc)))
      (Val #(func.nil : GoFunc))) (Val #gsl))
  {{ (gs : Loc), RET #gs; ∃ (q p pw pa ql pl pc pm : Loc) (il im iu ims is : GoFunc) (svcs : List GoString)
      (regs sregs : List (GoString × GoFunc × GoInterface)) (cid mid lcid lmid : w64) (R : v3rpc.WSrv GF),
      post s C pm iprop(grpcSrvNew gs [il, im, iu] [ims, is] svcs regs sregs ∗
      ⌜v3rpc.serverRegsOk q pw ql pc pa pm regs sregs⌝ ∗
      v3rpc.authServerIs pa s ∗
      v3rpc.quotaLeaseServerAt ql ⟨go.GoType.PointerType v3rpc.LeaseServer.ty, #pl⟩ s ∗
      v3rpc.leaseServerAt pl s C.A lcid lmid ∗
      v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType v3rpc.kvServer.ty, #p⟩ s ∗
      v3rpc.kvServerIs p s C.A cid mid C.n ∗
      v3rpc.isWatchServer pw R ∗ ⌜R.s = s ∧ R.E = C.E ∧ R.wsl = C.wsl ∧ R.tag = C.tag ∧ R.mid = C.mid⌝ ∗
      srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      -- (#84 (ii) S9, 2026-12-05) its own errors are no refusals (`newUnaryInterceptor.spec`)
      srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
      -- (kvnr G1b, 2026-12-10) nor are the log interceptor's: it has none (`newLogUnaryInterceptor.spec`)
      srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
      -- (G1d) nor are grpc-prometheus's: it has none (`ServerMetrics.UnaryServerInterceptor.spec`)
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorNR im iprop(True) Q) ∗
      srvStreamInterceptorOk ims iprop(True) ∗ srvStreamInterceptorWOk is (levelTok 0) ∗
      srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
      v3rpc.etcdUnaryIcs s [il, im, iu] ∗ ⌜svcs = v3rpc.serverSvcs⌝) }}

/-- `specCoreOpts` of neutral options. -/
abbrev v3rpc.Server.specCore
    (pre : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (post : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF → IProp GF) : Prop :=
  v3rpc.Server.specCoreOpts (fun v => grpcSrvOpt v .neutral) pre post

/-- The usual server contract. -/
abbrev v3rpc.Server.spec : Prop :=
  v3rpc.Server.specCore (GF := GF) v3rpc.grpcCfgOk (fun _ _ _ H => H)

/-- The Maintenance constructor may consume P and retain R on its
receiver. Both predicates can depend on the configuration in use. -/
abbrev v3rpc.Server.constructMaintenance
    (P : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF) : Prop :=
  ∀ (s : Loc) (C : v3rpc.GrpcCfg GF) (hn : GoInterface),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.raftKV s C.A ∗ srvCfgFieldAddr s go!"Logger" ↦□ C.lg0 ∗
        srvKVAddr s ↦□ v3rpc.wsIface C.wsl ∗ □ mvcc.api.isMvcc (v3rpc.wsIface C.wsl) C.E.γ ∗
        zapLoggerOrNil C.lg0 ∗ v3rpc.healthNotifierIs hn ∗ P s C }}
      (App (App (Val (@! v3rpc.NewMaintenanceServer)) (Val #s)) (Val #hn))
    {{ (v : GoInterface), RET #v; ∃ pm : Loc,
        ⌜v = interface.mkOk (go.GoType.PointerType v3rpc.authMaintenanceServer.ty) #pm⌝ ∗ R s C pm }}

/-- The constructor's R is returned for the very same pm registered
under the Maintenance methods by Server. -/
abbrev v3rpc.Server.withMaintenance
    (P : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF) : Prop :=
  v3rpc.Server.specCore (fun s C => iprop(P s C ∗ v3rpc.grpcCfgOk s C)) (fun s C pm H => iprop(R s C pm ∗ H))

/-- `withMaintenance` for options that meet `optOk`. -/
abbrev v3rpc.Server.withMaintenanceOpts (optOk : GoInterface → IProp GF)
    (P : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF) : Prop :=
  v3rpc.Server.specCoreOpts optOk (fun s C => iprop(P s C ∗ v3rpc.grpcCfgOk s C)) (fun s C pm H => iprop(R s C pm ∗ H))

end spec

end EtcdGrove
end Perennial

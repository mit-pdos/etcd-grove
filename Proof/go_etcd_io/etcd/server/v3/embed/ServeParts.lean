/-
What `serveCtx.serve` (`server/embed/serve.go`) needs, for a context that serves one plain (`http`) client address whose clients speak gRPC: the
vocabulary of its spec, and the laws its proof takes as hypotheses. (real start-up P11, 2026-12-25; lean-first, no Rocq counterpart)

* `embed.clientMember U s`: what `serve` reads of the server `s`, and `U`, what the member gives to have its services served.
* `embed.clientOptOk v`: the `grpc.ServerOption`s that `serveClients` passes.
* `embed.clientServer.law`: `v3rpc.Server(s, nil, nil, gopts...)` gives a server of the table `Svc`. Proved for a member from `v3rpc.Server`'s
  spec (`crash/m1/ClientServerLinked.lean`).
* `embed.grpcServeStop.law`: `(*grpc.Server).Serve`, and that `Stop` may be called once, once it has returned. It is the axiom
  `grpc.Server.Serve.wp_proof` (a proposal, not approved), which `ServeLinked.lean` passes.
* `embed.grpcPreface.law` (`CmuxServe.lean`): the axiom `grpcCliPI_first`, which `ServeLinked.lean` passes.
* `http.ServerServe_noConnSpecOf` (`Proof/net/http/ServeNoConnProposal.lean`): the axiom `http.ServerServe_noConn_implOk` (a proposal, not
  approved), which `ServeLinked.lean` passes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.ServersChan
public import Proof.go_etcd_io.etcd.server.v3.embed.CmuxServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyRecv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.Registered
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.Registered
public import Proof.google_golang_org.grpc.KeepaliveDefs
public import Perennial.ProgramLogic.Bounds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.etcdserver.api

/-- **The keepalive parameters of etcd's flags' defaults** (`embed/config.go:68-69`): a ping after 2 hours, 20 seconds to answer. They are grpc's own
defaults, written out. -/
def embed.keepaliveDefaults [GooseExts] : google_golang_org.grpc.keepalive.ServerParameters :=
  { MaxConnectionIdle' := W64 0, MaxConnectionAge' := W64 0, MaxConnectionAgeGrace' := W64 0,
    Time' := W64 7200000000000, Timeout' := W64 20000000000 }

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **An option `serveClients` passes** (persistent): one that changes nothing a server does (`KeepaliveEnforcementPolicy`), or
`KeepaliveParams` at etcd's defaults. `grpc.NewServer.spec` takes both (`embed.clientOptOk_quiet`,
`ServerOptsLinked.lean`). -/
def embed.clientOptOk (v : GoInterface) : IProp GF :=
  iprop(grpcSrvOpt v .neutral ∨ grpc.keepaliveOpt v embed.keepaliveDefaults)

instance embed.clientOptOk_persistent (v : GoInterface) : Persistent (embed.clientOptOk (GF := GF) (hG := hG) v) := by
  unfold embed.clientOptOk; infer_instance

/-- **What `serve` reads of the server `s`**, a member that was started, with no gRPC gateway. All rows but the last hold from the start. The last is
what the member gives once it is ready: `P` is what a receive from `s.ReadyNotify()` gives, and the update runs at a step at which the machine has not
crashed. `U s C`: what the member gives for its services (`embed.clientServer.law`), at the configuration `C` that they are built from. -/
def embed.clientMember (U : Loc → v3rpc.GrpcCfg GF → IProp GF) (s : Loc) : IProp GF :=
  iprop(∃ (stopping : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (P : IProp GF),
    "#Mstopping" ∷ srvStoppingAddr s ↦□ stopping ∗ "#Mstopc" ∷ stopChan stopping ∗
    "#Mcfg" ∷ srvCfgAddr s ↦□ cfg ∗ "%Mgw" ∷ ⌜cfg.EnableGRPCGateway' = false⌝ ∗ "#Mready" ∷ srvReadyRecvAt s P ∗
    "Mup" ∷ (P -∗ notCrashed ={⊤}=∗ notCrashed ∗ ∃ (C : v3rpc.GrpcCfg GF) (d : w64),
      v3rpc.grpcCfgOk s C ∗ srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ d ∗ ⌜sint.Z d ≤ 2 ^ 62⌝ ∗
      srvLgReader s ∗ U s C))

/-- **The server's handlers serve the table `Svc`, and still do with the lock and election services registered beside them**, whatever their service
values (persistent): `serve` registers both, and the table names neither. -/
def embed.servesBeside (Svc : GrpcSvc GF) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface)) : IProp GF :=
  iprop(□ ∀ (el : GoInterface) (lk : GoInterface),
    ⌜(((regs ++ (v3electionpb.electionRegs el ++ v3lockpb.lockRegs lk)) ++
      (sregs ++ (v3electionpb.electionSRegs el ++ v3lockpb.lockSRegs lk))).map Prod.fst).Nodup⌝ ∗
    grpcServes Svc ics sics (regs ++ (v3electionpb.electionRegs el ++ v3lockpb.lockRegs lk))
      (sregs ++ (v3electionpb.electionSRegs el ++ v3lockpb.lockSRegs lk)))

instance embed.servesBeside_persistent (Svc : GrpcSvc GF) (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface)) :
    Persistent (embed.servesBeside (GF := GF) Svc ics sics regs sregs) := by
  unfold embed.servesBeside; infer_instance

/-- **`v3rpc.Server(s, nil, nil, gopts...)` of a member**: a server being built with etcd's seven services registered, whose handlers serve `Svc`.
The thread's tokens above level `0` come back; the member's part has the token of level `0` (`threadTokFrom 1` is what a handler of
`Etcd.startHandler` has). -/
abbrev embed.clientServer.law (Svc : GrpcSvc GF) (U : Loc → v3rpc.GrpcCfg GF → IProp GF) : Prop :=
  ∀ (s : Loc) (C : v3rpc.GrpcCfg GF) (d : w64) (gsl : GoSlice) (gvs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗ v3rpc.grpcCfgOk s C ∗
      srvCfgFieldAddr s go!"WatchProgressNotifyInterval" ↦□ d ∗ ⌜sint.Z d ≤ 2 ^ 62⌝ ∗ srvLgReader s ∗ U s C ∗ threadTokFrom 1 ∗
      gsl ↦*□ gvs ∗ ([∗list] v ∈ gvs, embed.clientOptOk v) }}
    (App (App (App (App (Val (@! v3rpc.Server)) (Val #s)) (Val #(null : Loc))) (Val #(func.nil : GoFunc))) (Val #gsl))
  {{ (gs : Loc), RET #gs; ∃ (ics sics : List GoFunc) (regs sregs : List (GoString × GoFunc × GoInterface)),
      grpcSrvNew gs ics sics v3rpc.serverSvcs regs sregs ∗ embed.servesBeside Svc ics sics regs sregs ∗ threadTokFrom 1 }}

/-- **`gs.Stop()` may be called once**, by any thread. -/
def embed.grpcStopOk (gs : Loc) : IProp GF :=
  iprop(WP (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Stop")) (Val #())) {{ v, ⌜v = #()⌝ }})

theorem embed.grpcStopOk_run (gs : Loc) : embed.grpcStopOk (GF := GF) (hG := hG) gs ⊢
    ∀ Φ : val → IProp GF, Φ #() -∗
      WP (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Stop")) (Val #())) {{ Φ }} := by
  unfold embed.grpcStopOk
  iintro H %Φ HΦ
  iapply wp_wand $$ H
  iintro %v %hv
  subst hv
  iexact HΦ

/-- **`gs.Serve(lis)`, and once it has returned, `gs.Stop()`**. It is `grpc.Server.Serve.specStop`, the axiom
`grpc.Server.Serve.wp_proof` (a proposal, not approved).

Why it is stated on `Serve`: `Serve` takes the server for good and returns nothing of it, so a triple of `Stop` alone has no premise that tells a server that
`NewServer` built (a zero `grpc.Server` makes `Stop` panic, on its nil `quit`). Nor can it be said of a server not served yet: whoever has
`grpcSrvNew` owns the fields that `Stop` writes.

What grpc-go v1.84.0 does (`server.go:1676-1735`), after `Serve` has returned: `Stop` closes the listeners that are left (none: `Serve` closed its own and
forgot it), waits for `Serve`'s wait group, closes every connection, and waits until each connection's goroutine has removed it. The calls of these
connections have their contexts cancelled. **It does not wait for the handlers** (only with the option `WaitForHandlers`, which etcd does not
set): when it returns, some may still run, and nothing is said of them. One call is
claimed, which is what `serve` makes. If a connection's goroutine never
ends, `Stop` never returns; the triple is of partial correctness. -/
abbrev embed.grpcServeStop.law : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcServeTok (GF := GF) gs lis a Svc }}
    (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve")) (Val #lis))
  {{ (err : GoInterface), RET #err; embed.grpcStopOk gs }}

/-- **What `serve` sends on `serversC`** (persistent): a `*servers` of a plain address. What `Etcd.Close` may do with the two servers is not said:
it calls `GracefulStop` and `http.Server.Shutdown`, which have no spec. -/
def embed.sentServers (v : Loc) : IProp GF :=
  iprop(∃ gs srv : Loc, v ↦□ ({ (zeroValDef : go_etcd_io.etcd.server.v3.embed.servers) with grpc' := gs, http' := srv } : go_etcd_io.etcd.server.v3.embed.servers))

instance embed.sentServers_persistent (v : Loc) : Persistent (embed.sentServers (GF := GF) (hG := hG) v) := by
  unfold embed.sentServers; infer_instance

/-- **`errh(err)` may be called with any error** (persistent), by a goroutine that has `S`. -/
def embed.errHandlerOk (errh : GoFunc) (S : IProp GF) : IProp GF :=
  iprop(□ ∀ err : GoInterface, threadTokFrom 1 -∗ S -∗
    WP (App (Val #errh) (Val #err)) {{ v, ⌜v = #()⌝ ∗ threadTokFrom 1 ∗ S }})

instance embed.errHandlerOk_persistent (errh : GoFunc) (S : IProp GF) : Persistent (embed.errHandlerOk (GF := GF) (hG := hG) errh S) := by
  unfold embed.errHandlerOk; infer_instance

end defs

end EtcdGrove
end Perennial

/-
`(*serveCtx).serve` (`server/embed/serve.go`; real start-up P11, 2026-12-25). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/embed/ServeParts.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.ServeParts
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Net
open go_etcd_io.etcd.server.v3.embed (serveCtx)
open go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σ : NetSlotGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`sctx.serve(s, tlsinfo, handler, errHandler, grpcDial, false, gopts...)`** of a context `sc` that listens at a plain address `la`, whose clients
are gRPC's (`grpcAddrAt`: they send grpc's bytes for the table `Svc`): it waits until the server `s` is ready, then serves `Svc` there until the listener
fails, and returns an error. If `s` stops first, it returns at once.

* `handler` is served to HTTP/1 clients, of which there are none, so it need only be one that a mux accepts.
* `S` is what a call of `errHandler` needs (`embed.errHandlerOk`): two goroutines call it, and both copies come back.
* `tlsinfo` and `grpcDial` are not read: `sc` is not secure and there is no gateway (`embed.clientMember`).

Not claimed: what `Etcd.Close` finds on `serversC`; and that the calls of clients have ended when it returns (`embed.grpcServeStop.law`). -/
abbrev embed.serveCtx.serve.spec (la : GoString) (Svc : GrpcSvc GF) (U : Loc → v3rpc.GrpcCfg GF → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (sc lg s tls : Loc) (u : _root_.Perennial.net.url.URL) (handler : GoInterface) (errh dial : GoFunc)
    (gsl : GoSlice) (gvs : List GoInterface) (S : IProp GF),
  apply.backendUnderQuota →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗
      embed.ownServeCtx (fun l => lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc))) lg u sc ∗
      grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc ∗ (⌜grpcRepliesFit⌝ ∨ grpcRepliesBounded Svc) ∗
      embed.clientMember U s ∗ ⌜handler = GoInterface.nil ∨ http.handlerRegOk handler⌝ ∗
      embed.errHandlerOk errh S ∗ S ∗ S ∗ gsl ↦*□ gvs ∗ ([∗list] v ∈ gvs, embed.clientOptOk v) ∗ threadTokFrom 1 }}
    (App (App (App (App (App (App (App (Val (sc @!! go.GoType.PointerType serveCtx.ty @!! go!"serve")) (Val #s)) (Val #tls)) (Val #handler))
      (Val #errh)) (Val #dial)) (Val #false)) (Val #gsl))
  {{ (err : GoInterface), RET #err; S ∗ S ∗ threadTokFrom 1 }}

end spec

end EtcdGrove
end Perennial

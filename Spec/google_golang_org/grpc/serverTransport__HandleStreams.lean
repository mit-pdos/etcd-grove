/-
`t.HandleStreams(ctx, handle)` (the grpc model's `model_transport.go`, http2Server's `HandleStreams`; #81
stage A9): the reader of the served connection `t` (`srvTransIs`), after its preface was read
(`recvTokL` at `clientPrefaceBytes`, over the client's protocol `grpcCliP Svc`), with the acceptor's
fresh token (`connFresh`) and the slots' invariant, holding its half of `γ.sp` at `nil`. It reads the
head (`cli_read_rawHead`: the client's head, which opens a call), claims the attempt's ticket
(`callHead_claim`), and calls `operateHeaders` with it, as the refusal's (`att_refuse`) or kept. Refused
or answered at once, it drains the connection (`drainReads`). Dispatched, it dispatches the call at the
server's final metadata (`srv_dispatch`, `call_dispatch`) and calls `handle(s)` once, with
`srvDispatched` (`InvGrpcSrvRead.lean`); then it reads the stream's messages (`upAt` facts, at the
queue's meaning `srvRecvI`), its close (`upClosed`), its cancel, a read error and anything else (`closeStream`, canceled) until
the connection ends.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.serverTransport.HandleStreams.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (ctx : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF)) (hf : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ ∗
      dghostVar γ.sp (DFrac.own (1 : Qp).half) Loc.null ∗
      recvTokL (Gg := hG.goose_globalGS) sc.cn true (grpcCliP Svc) clientPrefaceBytes ∗
      connFresh (Gg := hG.goose_globalGS) sc.cn true ∗ depSlotsCtx (Gg := hG.goose_globalGS) ∗
      _root_.Perennial.context.isContext ctx cd ∗
      (∀ s : Loc, srvDispatched Svc sc t s ctx -∗
        WP (App (Val #hf) (Val #s)) {{ fun v => iprop(⌜v = #()⌝) }}) }}
    (App (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!!
      go!"HandleStreams")) (Val #(GoInterface.ok ctx))) (Val #hf))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

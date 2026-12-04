/-
`t.operateHeaders(ctx, fields)` (the grpc model's `model_transport.go`, http2Server's `operateHeaders`; #81
stage A7), for the head `hs` the connection's reader read (`fields ↦* hs`, its names lower case:
`headKeysLower`, what grpc's client writes), on the served connection `t` (`srvTransIs`, over the
acceptor's protocol `Ps`), from the reader, which holds its half of `γ.sp` at `nil` (no stream
dispatched yet), with `ctx` a context.

The loop over the fields is `ohRun` (`InvGrpcSrvHead.lean`). It either

* does not dispatch (`ok = false`): an early abort's trailer (`writeEarlyAbort`), a `PROTOCOL_ERROR`
  reset, nothing (the connection is closed), or the refusal, a `REFUSED_STREAM` reset, for which it uses
  the caller's update (`srvFrameUpd … (.reset errCodeRefusedStream) Qr`: the reader's ticket, refused);
  the other frames' facts are vacuous (`srvBlockUpd_abort_free`, `srvFrameUpd_reset_free`). Then `Qr`,
  or the update back; or
* dispatches the stream `s` (`ok = true`): `t.stream = s` (the reader's half of `γ.sp` now `s`), its
  handle at the caller's queue and state meanings (`srvStreamHIE s I E`, from `I []`, `E 0` and the
  `closeStream` law), its other fields as the loop left them with its context (`srvStreamOwn`), and
  that it passed the checks (`ohDispOk`), and the caller's refusal update back, unused (2026-12-04: the
  caller's attempt ticket is in it, which `HandleStreams` claims once the stream is dispatched). When the head has a `grpc-timeout`, its cancel function is
  E1's wrapper (`cancel(); timer.Stop()`) and the deadline's timer, armed under `t.mu`, ends the stream
  (`closeStream(contextErr(DeadlineExceeded))`) and writes a `CANCEL` reset once the wrapper is stored.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvHead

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

/-- The checks a dispatched stream passed: a gRPC content type, no protocol or header error, `POST`. -/
def ohDispOk (a : OHAcc) : Prop :=
  a.isGRPC = true ∧ a.perr = false ∧ a.herr = false ∧ a.hmeth = go!"POST"

/-- See the file header. -/
abbrev grpc.serverTransport.operateHeaders.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (ctx : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF))
    (fsl : GoSlice) (hs : List google_golang_org.grpc.headerField) (dq : DFrac)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (E : w32 → IProp GF) (Qr : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ ∗
      dghostVar γ.sp (DFrac.own (1 : Qp).half) Loc.null ∗
      _root_.Perennial.context.isContext ctx cd ∗ fsl ↦*{dq} hs ∗ ⌜headKeysLower (hfPairs hs)⌝ ∗
      I [] ∗ E (W32 0) ∗
      □ (∀ (st : w32) (err : GoInterface), ⌜st ≠ W32 3 ∧ srvEndErr err⌝ -∗ E st ={⊤}=∗
          E (W32 3) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem err])) ∗
      srvFrameUpd Svc sc γ (.reset errCodeRefusedStream) Qr }}
    (App (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!!
      go!"operateHeaders")) (Val #(GoInterface.ok ctx))) (Val #fsl))
  {{ (s : Loc) (ok : Bool), RET (PairV #s #ok); fsl ↦*{dq} hs ∗
      ((⌜ok = false⌝ ∗ dghostVar γ.sp (DFrac.own (1 : Qp).half) Loc.null ∗
          (Qr ∨ srvFrameUpd Svc sc γ (.reset errCodeRefusedStream) Qr)) ∨
       (⌜ok = true ∧ ohDispOk (ohRun (hfPairs hs))⌝ ∗
          dghostVar γ.sp (DFrac.own (1 : Qp).half) s ∗ srvStreamHIE s I E ∗
          srvStreamOwn s t ctx (ohRun (hfPairs hs)) ∗
          srvFrameUpd Svc sc γ (.reset errCodeRefusedStream) Qr)) }}

end spec

end EtcdGrove
end Perennial

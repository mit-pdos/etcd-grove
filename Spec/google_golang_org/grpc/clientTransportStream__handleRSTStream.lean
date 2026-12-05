/-
`s.handleRSTStream(errCode)` (the grpc model's `model_transport.go`, http2Client.handleRSTStream): ends the
stream on the server's `RST_STREAM` of the error code `errCode`. A `REFUSED_STREAM` (7) first marks the
stream unprocessed under `s.mu`; the status code is `http2ErrConvTab[errCode]` (grpc's package fact
`grpcInit`: `grpcHttp2ErrConvTab`, none `OK`) or `Unknown` past its end, `DeadlineExceeded` in place of
`Canceled` once the context's deadline has passed; then `closeStream` with `status.Newf`'s status of that
code (its message naming the error code, `errCodeString`), its `Err()`, and no cancel.

Over the stream's handle (`cliStreamH`) and its context (`cliCtxOk`, `InvGrpcCliConn.lean`): the caller gives,
for a `REFUSED_STREAM`, the update of the stream's meaning `E` for `unprocessed` set (from any state), and
the update `closeStream`'s step makes, at a status of a code other than `OK` (as `readFailed`'s). Lean-first
(#81 group C, row 14).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.clientTransportStream.handleRSTStream.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (ci : GoInterfaceOk)
    (cd : _root_.Perennial.context.ContextDesc (IProp GF)) (errCode : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ cliCtxOk cs ci cd ∗
      (⌜errCode = W32 7⌝ -∗ ∀ σ : CliSt, E σ ={⊤}=∗ E { σ with unp := true }) ∗
      (∀ (σ : CliSt) (st : Loc) (c : w32) (msg : GoString) (ei : GoInterfaceOk),
        ⌜σ.state ≠ W32 3⌝ -∗ ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ -∗
        status.grpcStatusIs ei st c msg -∗ E σ ={⊤}=∗
        E (cliEndSt σ st σ.trl) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem (GoInterface.ok ei)])) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"handleRSTStream")) (Val #errCode))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

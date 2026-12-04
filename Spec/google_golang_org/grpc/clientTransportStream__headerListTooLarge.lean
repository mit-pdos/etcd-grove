/-
`s.headerListTooLarge()` (the grpc model's `model_transport.go`): ends the stream on a server's header
block over the client's limit, by the model's choice of the way grpc-go's client does
(`modelChooseN(3)`): `readFailed(errHeaderListTooLarge)`, a `closeStream` with `Internal`'s status and
a cancel frame, or `readFailed(errors.New("connection error: PROTOCOL_ERROR"))`.

Over the stream's handle (`cliStreamH`, `InvGrpcCliConn.lean`), with `cliRstOk` for the cancel (the
reader runs once the head is written): the caller gives the update `readFailed`'s spec takes, at a
status of a code other than `OK`. Lean-first (#81 group C, row 13).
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
abbrev grpc.clientTransportStream.headerListTooLarge.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ cliRstOk γ ∗
      (∀ (σ : CliSt) (st : Loc) (c : w32) (msg : GoString) (ei : GoInterfaceOk),
        ⌜σ.state ≠ W32 3⌝ -∗ ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ -∗
        status.grpcStatusIs ei st c msg -∗ E σ ={⊤}=∗
        E (cliEndSt σ st σ.trl) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem (GoInterface.ok ei)])) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"headerListTooLarge")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

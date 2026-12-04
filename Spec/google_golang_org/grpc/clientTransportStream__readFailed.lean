/-
`s.readFailed(err)` (the grpc model's `model_transport.go`, http2Client.Close on a reader error):
`st := transportFailure(fmt.Sprintf("error reading from server: %v", err))`, then
`s.closeStream(st.Err(), false, st, nil)`: ends the stream, if it is not done yet, with a status of
a code other than `OK` and the `*status.Error` holding it as the end item.

Over the stream's handle (`cliStreamH`, `InvGrpcCliConn.lean`), as `closeStream`'s spec: the caller
gives the update of the stream's meaning `E` from any state not done, at a status `st` of some code
`c` other than `OK` and some message, the trailer unchanged, with the queue's update for the end
item, the `*status.Error` `ei` holding `st` (`status.grpcStatusIs`). `err` is formatted with `%v`
(`fmt.isArg … (.method …)`: an error with an `Error()` method). Lean-first (#81 group C, row 13).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn
public import Perennial.Spec.fmt.Sprintf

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
abbrev grpc.clientTransportStream.readFailed.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗
      _root_.Perennial.fmt.isArg err (.method fun _ => True) ∗
      (∀ (σ : CliSt) (st : Loc) (c : w32) (msg : GoString) (ei : GoInterfaceOk),
        ⌜σ.state ≠ W32 3⌝ -∗ ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ -∗
        status.grpcStatusIs ei st c msg -∗ E σ ={⊤}=∗
        E (cliEndSt σ st σ.trl) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem (GoInterface.ok ei)])) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"readFailed")) (Val #err))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

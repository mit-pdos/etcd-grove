/-
`s.Close(err)` (the grpc model's `model_transport.go`, ClientStream.Close):
`s.closeStream(err, err != nil, status.Convert(err), nil)`: ends the stream, if it is not done yet,
with `err`'s status and a cancel frame when `err` is not `nil`.

Over the stream's handle (`cliStreamH`, `InvGrpcCliConn.lean`), as `closeStream`'s spec: the caller
gives the update of the stream's meaning `E` from any state not done, at the status `Convert` returns
(of `err`'s code `c` and message `m`: `convStatusIs`), the trailer unchanged, and the queue's update
for the end item `err`. With `err` not `nil`, a cancel: the head written or the stream ended
(`cliRstOk`). `err` is one `status.Convert` takes (`statusErrOk`, `descIs`, `statusCodeIs`).
Lean-first (#81 group C, row 11).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.clientTransportStream.Close.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (err : GoInterface) (m : GoString) (c : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ (⌜err = interface.nil⌝ ∨ cliRstOk γ) ∗
      statusErrOk err ∗ descIs err m ∗ statusCodeIs err c ∗
      (∀ (σ : CliSt) (st : Loc), ⌜σ.state ≠ W32 3⌝ -∗ convStatusIs st c m -∗ E σ ={⊤}=∗
        E (cliEndSt σ st σ.trl) ∗
        (⌜err = interface.nil⌝ ∨ ∀ items, I items ={⊤}=∗ I (items ++ [endItem err]))) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"Close")) (Val #err))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

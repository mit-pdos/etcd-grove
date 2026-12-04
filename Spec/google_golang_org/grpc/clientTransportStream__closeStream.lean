/-
`s.closeStream(err, rst, st, mdata)` (the grpc model's `model_transport.go`, http2Client.closeStream):
ends the stream if it is not done yet. Under `s.mu`: the state `streamDone`, the status `st`, the
trailer `mdata` if it has rows, the end item `err` queued (if `err` is not `nil`), the header channel
closed if it was not, the `done` channel closed; then, under `s.wmu`, a cancel frame (`rst`) and the
connection's close; then `cc.removeStream(s)`.

Over the stream's handle (`cliStreamH`, `InvGrpcCliConn.lean`): what the state and the queue mean
(`E`, `I`) is the stream's, so the caller gives the update `closeStream`'s step makes, from any state
not done (`cliEndSt`), with the metadata's ownership, and the queue's update for the end item. A
cancel needs the head written or the stream ended (`cliRstOk`, the design's G1). Lean-first (#81
group C, row 10).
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
abbrev grpc.clientTransportStream.closeStream.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (err : GoInterface) (rst : Bool) (st : Loc)
    (md : GoMap) (M : GMap GoString GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ (⌜rst = false⌝ ∨ cliRstOk γ) ∗ cliMdOk md M ∗
      (∀ σ : CliSt, ⌜σ.state ≠ W32 3⌝ -∗ E σ -∗ cliMdOk md M ={⊤}=∗
        E (cliEndSt σ st (if 0 < GMap.size M then md else σ.trl)) ∗
        (⌜err = interface.nil⌝ ∨ ∀ items, I items ={⊤}=∗ I (items ++ [endItem err]))) }}
    (App (App (App (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"closeStream")) (Val #err)) (Val #rst)) (Val #st)) (Val #md))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

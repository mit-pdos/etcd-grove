/-
`t.writeHeaderBlock(kind, fields)` (the grpc model's `model_transport.go`): writes on the served
connection `t` (`srvTransIs`, `InvGrpcSrvConn.lean`), with `write`, the header (`kind` `frameHeader`)
or trailer (`frameTrailer`) block of the fields `hs`, or its over-limit marker when their list is over
the client's limit: the frame `f` of `srvBlockFrame`. As for `write`, the frame's fact is the caller's
update, here for whichever frame it is (`Q f`); it returns `nil` or a `connectionError`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn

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
abbrev grpc.serverTransport.writeHeaderBlock.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames) (kind : w8)
    (s : GoSlice) (hs : List google_golang_org.grpc.headerField) (dq : DFrac)
    (Q : SrvFrame → IProp GF),
  kind = frameHeader ∨ kind = frameTrailer →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ ∗
      s ↦*{dq} hs ∗
      (∀ (f : SrvFrame), ⌜srvBlockFrame kind (hfPairs hs) f⌝ -∗
        ∀ (o : Option Nat) (dn : Nat), ⌜∀ j, o = some j → j = dn⌝ -∗
        dghostVar γ.dn (DFrac.own (1 : Qp).half) dn ={⊤}=∗
          srvFrameOkOpt Svc sc.cn o f ∗
          dghostVar γ.dn (DFrac.own (1 : Qp).half) (dn + srvDataCount f) ∗ Q f) }}
    (App (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!!
      go!"writeHeaderBlock")) (Val #kind)) (Val #s))
  {{ (err : GoInterface), RET #err; s ↦*{dq} hs ∗
      (∃ f, ⌜srvBlockFrame kind (hfPairs hs) f⌝ ∗ Q f) ∗
      ⌜err = interface.nil ∨ srvWriteErr err⌝ }}

end spec

end EtcdGrove
end Perennial

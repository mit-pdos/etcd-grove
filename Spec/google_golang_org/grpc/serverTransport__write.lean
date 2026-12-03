/-
`t.write(b)` (the grpc model's `model_transport.go`): writes one server frame `f` (its bytes in `b`,
`srvFrameWf`) on the served connection `t` (`srvTransIs`, `InvGrpcSrvConn.lean`) under `t.wmu`, and
closes the connection there if the `Write` fails. The frame's fact is the caller's: under the lock,
at the position `o` the frames written so far end at (`none` past a trailer or a reset, or once
the end is closed) and the responses pushed `dn` (the writer's half of `γ.dn`; `o`, when defined,
is `dn`), its update gives the fact at `o` (`srvFrameOkOpt`), counts the frame's responses
(`srvDataCount`) and gives `Q`, whether or not the bytes reach the wire. It returns `nil`, or a
`connectionError` (`srvWriteErr`) once the connection failed.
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
abbrev grpc.serverTransport.write.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames) (b : GoSlice)
    (dq : DFrac) (f : SrvFrame) (Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ ∗
      b ↦*{dq} srvFrameBytes f ∗ ⌜srvFrameWf f⌝ ∗
      (∀ (o : Option Nat) (dn : Nat), ⌜∀ j, o = some j → j = dn⌝ -∗
        dghostVar γ.dn (DFrac.own (1 : Qp).half) dn ={⊤}=∗
          srvFrameOkOpt Svc sc.cn o f ∗
          dghostVar γ.dn (DFrac.own (1 : Qp).half) (dn + srvDataCount f) ∗ Q) }}
    (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!! go!"write"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} srvFrameBytes f ∗ Q ∗
      ⌜err = interface.nil ∨ srvWriteErr err⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`s.SendHeader(md)` (the grpc model's `model_transport.go`, http2Server's `WriteHeader`; #81 stage A11), for a
`nil` `md` only: `srvHdrLk` keeps the stream's header `nil`, and a non-empty `md` would become the header
(`s.header = md`), which no spec here allows; `Write`'s `SendHeader(nil)` is the call this covers. Under
`s.hdrMu` (`srvHdrLk`): once the stream is done (`getState`), `streamContextErr`'s error; once the header was
sent, grpc's `errIllegalHeaderWrite` (grpc's package fact: a `*status.Error`); else the header is marked sent
and written (`writeHeaderLocked`: the frame's fact is the caller's update `srvBlockUpd … Q`, used then), a
write error turned into `status.Error(codes.Unavailable, desc)`. Every error is an end error (`srvEndErr`);
the update comes back unused exactly when no header was written, and then the error is not `nil`.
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
abbrev grpc.serverTransportStream.SendHeader.spec : Prop :=
  ∀ (s t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (csub : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (dq : DFrac) (Q : SrvFrame → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvStreamH s ∗
      (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransportStream go!"hdrMu" s)
        (srvHdrLk s)) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      srvTransIs t Svc Ps sc γ ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq}
        (go!"" : GoString) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      context.isContext ci cd ∗ (⌜sc.stats = GoInterface.nil⌝ ∨ statsCtxOk ci) ∗
      srvBlockUpd Svc sc γ frameHeader (srvHdrFields csub) Q }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"SendHeader")) (Val #(map.nil : GoMap)))
  {{ (err : GoInterface), RET #err;
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq}
        (go!"" : GoString) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      ⌜err = interface.nil ∨ srvEndErr err⌝ ∗
      ((∃ f, ⌜srvBlockFrame frameHeader (hfPairs (srvHdrFields csub)) f⌝ ∗ Q f) ∨
        ⌜err ≠ interface.nil⌝ ∗ srvBlockUpd Svc sc γ frameHeader (srvHdrFields csub) Q) }}

end spec

end EtcdGrove
end Perennial

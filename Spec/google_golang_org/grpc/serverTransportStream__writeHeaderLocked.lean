/-
`s.writeHeaderLocked()` (the grpc model's `model_transport.go`, http2Server's `writeHeaderLocked`; #81
stage A11), called with `s.hdrMu` held (`srvHdrLk`: the header `nil`) and no send compressor (`""`):
writes the header block of `:status: 200` and the stream's `content-type` (`srvHdrFields`) with
`writeHeaderBlock`, whose frame's fact is the caller's update (`srvBlockUpd`, for whichever frame it
writes, `Q f`). On a write error (a `connectionError`) it ends the stream canceled
(`closeStream(contextErr(context.Canceled))`, `srvStreamH`) and returns the error; else, when the connection's stats handler is not `nil`
(`srvTransIs`: then it has `grpcStatsHandlerOk`), it hands it `&stats.OutHeader{Header:
s.header.Copy(), Compression: ""}` at the stream's context (which the caller gives as one the server
hands a stats handler, `statsCtxOk`, when there is a handler), and returns `nil`. The fields are read
at any fraction.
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
abbrev grpc.serverTransportStream.writeHeaderLocked.spec : Prop :=
  ∀ (s t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (csub : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (dq dqh : DFrac) (Q : SrvFrame → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvStreamH s ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      srvTransIs t Svc Ps sc γ ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq}
        (go!"" : GoString) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"header" s ↦{dqh}
        (map.nil : GoMap) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      context.isContext ci cd ∗ (⌜sc.stats = GoInterface.nil⌝ ∨ statsCtxOk ci) ∗
      srvBlockUpd Svc sc γ frameHeader (srvHdrFields csub) Q }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"writeHeaderLocked")) (Val #()))
  {{ (err : GoInterface), RET #err;
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦{dq}
        (go!"" : GoString) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"header" s ↦{dqh}
        (map.nil : GoMap) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      (∃ f, ⌜srvBlockFrame frameHeader (hfPairs (srvHdrFields csub)) f⌝ ∗ Q f) ∗
      ⌜err = interface.nil ∨ srvWriteErr err⌝ }}

end spec

end EtcdGrove
end Perennial

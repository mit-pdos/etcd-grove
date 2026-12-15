/-
`s.WriteStatus(st)` (the grpc model's `model_transport.go`, http2Server's `writeStatus`; #81 stage A12), for a
status `st` of code `c` and message `m` (`status.statusAt`) with no details (`srvStatusNoDetails`: the
`grpc-status-details-bin` branch, which marshals the status with protobuf-go, is not specified). Under
`s.hdrMu` (`srvHdrLk`: header and trailer `nil`): once the stream is done (`getState`), `nil`, nothing
written; else the header is marked sent and the trailer block written (`writeHeaderBlock`, kind
`frameTrailer`) of `srvTrailerFields first csub c m`, `first` whether the header was not sent yet (a
trailers-only response); the caller's update for it is chosen by `first` (`∀ first, srvBlockUpd … (Qt first)`).
The stream then ends (`closeStream(contextErr(context.Canceled))`), and, on success with a stats handler
(`srvTransIs`), its `HandleRPC` gets `&stats.OutTrailer{Trailer: s.trailer.Copy()}` at the stream's context.
It returns `nil` or the write's `connectionError`.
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
abbrev grpc.serverTransportStream.WriteStatus.spec : Prop :=
  ∀ (s t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (csub : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (dq : DFrac) (st : Loc) (c : w32) (m : GoString) (Qt : Bool → SrvFrame → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvStreamH s ∗
      (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransportStream go!"hdrMu" s)
        (srvHdrLk s)) ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      srvTransIs t Svc Ps sc γ ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      context.isContext ci cd ∗ (⌜sc.stats = GoInterface.nil⌝ ∨ statsCtxOk ci) ∗
      status.statusAt st c m ∗ srvStatusNoDetails st ∗
      (∀ first : Bool, srvBlockUpd Svc sc γ frameTrailer (srvTrailerFields first csub c m) (Qt first)) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.serverTransportStream.ty @!!
      go!"WriteStatus")) (Val #st))
  {{ (err : GoInterface), RET #err;
      structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦{dq} t ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦{dq} csub ∗
      structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦{dq}
        (GoInterface.ok ci) ∗
      ⌜err = interface.nil ∨ srvWriteErr err⌝ ∗
      ((∃ (first : Bool) (f : SrvFrame),
          ⌜srvBlockFrame frameTrailer (hfPairs (srvTrailerFields first csub c m)) f⌝ ∗ Qt first f) ∨
        ⌜err = interface.nil⌝ ∗
          (∀ first : Bool, srvBlockUpd Svc sc γ frameTrailer (srvTrailerFields first csub c m) (Qt first))) }}

end spec

end EtcdGrove
end Perennial

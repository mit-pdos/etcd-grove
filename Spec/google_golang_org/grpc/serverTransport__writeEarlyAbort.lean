/-
`t.writeEarlyAbort(csub, st, http)` (the grpc model's `model_transport.go`, http2Server's
`writeEarlyAbort`; #81 stage A3): the trailers-only response of a stream that is not dispatched, for a
status `st` of code `c` and message `m` (`status.statusAt`) with no details (`srvStatusNoDetails`: the
`grpc-status-details-bin` branch, which marshals the status with protobuf-go, is not specified; every
status `operateHeaders` passes is `status.New`'s or `Newf`'s, with none). It writes on the served
connection `t` (`srvTransIs`) the trailer block of `srvAbortFields http csub c m`, or its over-limit
marker (`writeHeaderBlock`, kind `frameTrailer`); the caller's update for whichever frame it is
(`srvBlockUpd`) gives `Q f`. The write's error is dropped, as in the model.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvHead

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
abbrev grpc.serverTransport.writeEarlyAbort.spec : Prop :=
  ∀ (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames)
    (csub : GoString) (st : Loc) (c : w32) (m : GoString) (http : w32) (Q : SrvFrame → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ srvTransIs t Svc Ps sc γ ∗
      status.statusAt st c m ∗ srvStatusNoDetails st ∗
      srvBlockUpd Svc sc γ frameTrailer (srvAbortFields http csub c m) Q }}
    (App (App (App (Val (t @!! go.GoType.PointerType google_golang_org.grpc.serverTransport.ty @!!
      go!"writeEarlyAbort")) (Val #csub)) (Val #st)) (Val #http))
  {{ RET #(); ∃ f, ⌜srvBlockFrame frameTrailer (hfPairs (srvAbortFields http csub c m)) f⌝ ∗ Q f }}

end spec

end EtcdGrove
end Perennial

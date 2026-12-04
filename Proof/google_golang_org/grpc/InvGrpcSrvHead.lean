/-
**A stream's head on a served connection** (#81 group S, stage A rows A3, A7, A9: the grpc model's
`writeEarlyAbort`, `operateHeaders` and `HandleStreams`, `models/grpc/model_transport.go`): the
vocabulary of their specs, over `InvGrpcSrvConn.lean`'s served connection. Internal to grpc (not in
`etc/api/grpc.txt`); definitions and proved laws, no axiom.

* `srvAbortFields http csub c m`: the trailers-only response `writeEarlyAbort` writes for a stream it
  does not dispatch (`:status` the HTTP status, the stream's `content-type`, `grpc-status`,
  `grpc-message`), for a status with no details.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- **The fields of an early abort** (`writeEarlyAbort`, http2Server's): `:status` the HTTP status
`http` (`strconv.Itoa(int(http))`), the stream's `content-type`, `grpc-status` the code `c` and
`grpc-message` the message `m` (`encodeGrpcMessage`); no `grpc-status-details-bin` (a status with no
details, `srvStatusNoDetails`). -/
def srvAbortFields (http : w32) (csub : GoString) (c : w32) (m : GoString) :
    List google_golang_org.grpc.headerField :=
  [google_golang_org.grpc.headerField.mk go!":status" (srvCodeStr http),
   google_golang_org.grpc.headerField.mk go!"content-type" (grpcHdr.contentTypeOf csub),
   google_golang_org.grpc.headerField.mk go!"grpc-status" (srvCodeStr c),
   google_golang_org.grpc.headerField.mk go!"grpc-message" (grpcHdr.grpcMsgEnc m)]

end defs

end EtcdGrove
end Perennial

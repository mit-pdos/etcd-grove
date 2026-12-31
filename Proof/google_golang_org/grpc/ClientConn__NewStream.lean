/-
Trust boundary: `(*grpc.ClientConn).NewStream` (an axiom; see
`Spec/google_golang_org/grpc/ClientConn__NewStream.lean`).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__NewStream

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary** (unit W-W): a client stream through grpc's `ClientConn` is the stream
interceptor dialed, if any (etcd's is proved), over grpc's streamer, which opens a stream of a registered
streaming method: the network, grpc's client and server, the protobuf codec, the server's
runtime, which runs the method's handler on the stream's server end, on a goroutine of the
server's (per-type stage B, B1b: `Server.Serve`'s trusted model, `acceptRun`'s stream arm, paired
with this call as `InvGrpcRun.lean`'s header, "The pair", states: both ends share the stream's names
and its persistent spec); `InvGrpcStream.lean`'s header states the transport's claims. The registration is read off the dialed address's service table
(`isGrpcStreamMd`, `grpcStreamSvcAt`: no heap), the stream's address and metadata are the dispatched
attempt's, learned with each response (`streamDispIs`; R2, `notes/phase7-endstate.md` §2). Since
phase7-s3-interceptor (2026-11-26) interceptor-generic: the connection's stream interceptor, whatever
it is, over grpc's streamer (`grpcStreamerOk`, the claim), as `ClientConn.Invoke`'s;
`notes/axiom-review/s3-interceptor.md`. (pinE grpcerr, 2026-12-16, #94) grpc's own stream errors
(`grpcErrShape`) are stated with their dynamic types, a `*status.Error` or `io.EOF`'s
`*errors.errorString`, and a stream error's tree is the error alone (`streamErr`): the same claim as
before, the model's `*status.Error` being the only type with `GRPCStatus` and every stream error a
leaf (`notes/axiom-review/pinE-grpcerr.md`).
(2026-12-23, #91) It takes the reflection and clock extensions: the translated body's operations on them have
no step without them (`notes/specs-only/ledger.md`).
(2026-12-28, K-a2) Its message premises let a model's bytes be tied to one marshal's calls in their order, not to each call alone
(`StreamMsg.CodecOk`, its third alternative). So this axiom also assumes that grpc marshals each message a client sends by
`PbModelSize(false)`, `PbModelSize(true)`, `PbModelAppend(b, true)`, on one goroutine, on a message nobody changes in between: `codecV2.Marshal`
(grpc v1.84.0 `encoding/proto/proto.go:43-83`) over `modelMarshal` (`models/protobuf-go/proto/model.go:106-124`), and binary
logging's own `proto.Marshal` (`internal/binarylog/method_logger.go:243,283`), which starts with its own size pass. -/
axiom grpc.ClientConn.NewStream.wp_proof [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.context.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] : grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

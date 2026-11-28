/-
The trust boundary: `proto.Size` of a gRPC reply (etcd#21401, pr-nocrash follow-up 3).
-/
module

public import Spec.google_golang_org.protobuf.proto.SizeReply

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

axiom proto.SizeReply.wp_proof : proto.SizeReply.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

/-
The trust boundary: `proto.Size` (names-only), of a `*pb.PutRequest`, a `*pb.RangeResponse`
and a read-only transaction's `*pb.TxnResponse` (the last two: unit P4, 2026-10-14).
-/
module

public import Spec.google_golang_org.protobuf.proto.Size

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

axiom proto.Size.wp_proof [_root_.Perennial.google_golang_org.protobuf.proto.Assumptions] : proto.Size.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

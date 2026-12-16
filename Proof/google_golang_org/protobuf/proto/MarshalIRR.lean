/-
The trust boundary: `proto.Marshal` of an `*etcdserverpb.InternalRaftRequest` (protobuf-go's
encoder, names-only; the decoding `irrDecode` is the instance's decoder read as `IRRModel`,
`apply/IrrModel.lean`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalIRR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

axiom proto.MarshalIRR.wp_proof [_root_.Perennial.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [_root_.Perennial.google_golang_org.protobuf.proto.Assumptions] : proto.MarshalIRR.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

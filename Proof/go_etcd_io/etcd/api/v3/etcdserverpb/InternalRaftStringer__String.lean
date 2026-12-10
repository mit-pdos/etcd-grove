/-
The trust boundary: `etcdserverpb.InternalRaftStringer.String` (protobuf's text format is not modeled).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftStringer__String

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

axiom etcdserverpb.InternalRaftStringer.String.wp_proof :
  etcdserverpb.InternalRaftStringer.String.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

/-
The trust boundary: `context.WithValue` at etcd's request-id key (Perennial translates `context`
without `WithValue`'s body; etcd#21401, pr-nocrash follow-up 3).
-/
module

public import Spec.context.WithValueReqId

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
variable [package_sem : context.Assumptions]

axiom context.WithValueReqId.wp_proof : context.WithValueReqId.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

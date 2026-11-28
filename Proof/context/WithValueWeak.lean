/-
The trust boundary: `context.WithValue` over a weak context at `TraceKey{}` (Perennial translates `context` without `WithValue`'s body; pr-nocrash/etcd-22774).
-/
module

public import Spec.context.WithValueWeak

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

axiom context.WithValue.wp_proofWeak : context.WithValue.specWeak (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

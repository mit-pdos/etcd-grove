/-
The trust boundary: `context.WithValue` (Perennial translates `context` without `WithValue`'s body).
-/
module

public import Spec.context.WithValue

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

axiom context.WithValue.wp_proof [_root_.Perennial.context.Assumptions] : context.WithValue.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

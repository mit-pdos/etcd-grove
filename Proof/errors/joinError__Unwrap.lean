/-
The trust boundary of `(*errors.joinError).Unwrap` (see its spec).
-/
module

public import Spec.errors.joinError__Unwrap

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

/-- **Trust boundary** (see the spec's file header): Go's `(*joinError).Unwrap` is `return e.errs`,
untranslated in Perennial's model of `errors`. -/
axiom errors.joinError.Unwrap.wp_proof : errors.joinError.Unwrap.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

/-
The trust boundary of `slices.Equal` on `[]string` (see its spec).
-/
module

public import Spec.slices.Equal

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

/-- **Trust-boundary assumption** (an axiom, not a proof): Go's `slices.Equal` on two `[]string`s
returns whether they hold the same strings, only reads them and never panics; why that is true of Go
is in the spec's file header. -/
axiom slices.Equal.wp_proof : slices.Equal.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

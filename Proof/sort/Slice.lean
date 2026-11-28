/-
The trust boundary of `sort.Slice` (see its spec).
-/
module

public import Spec.sort.Slice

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

/-- **Trust-boundary assumption** (an axiom, not a proof): Go's `sort.Slice` leaves the slice a
permutation of itself sorted by `less`, calling `less` only on indices of the slice while it holds
a permutation; why that is true of Go is in the spec's file header. -/
axiom sort.Slice.wp_proof : sort.Slice.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

/-
The trust boundary of `sort.SliceIsSorted` (see its spec).

(etcd-grove#94 pinP, 2026-12-16) The table entry is pinned by `sort`'s `Assumptions` (`SliceIsSorted_unfold`)
to Perennial's `opaque` body `sort.SliceIsSorted.impl` (goose `trusted`, `Perennial/TrustedCode/sort.lean`):
the axiom is `sort.SliceIsSorted.implOk`, of that body, and `sort.SliceIsSorted.wp_proof` is a theorem from
it. No witness: the loop calling `less` from `n-1` down needs `n`, the length of the slice behind the `any`
argument, for every element type `t`, which no closed GooseLang term reads (a `TypeAssert` names one type;
reflection is `reflectlite.Value.Len`, outside Perennial's model, or the reflection extension, not among the
axiom's classes): a shared model of `reflectlite.Value.Len` is needed (option (a),
`notes/axiom-review/pinP-e1.md`).
-/
module

public import Spec.sort.SliceIsSorted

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

/-- `sort.SliceIsSorted.spec` (`Spec/sort/SliceIsSorted.lean`) of a body `impl` in place of the table
entry. -/
abbrev sort.SliceIsSorted.implSpec (impl : val) : Prop :=
  ∀ (t : go.GoType) (s : GoSlice) (less : GoFunc) (P : IProp GF) (lt : Nat → Nat → Bool),
  {{ P ∗ □ (∀ (i j : w64) (Φ : val → IProp GF),
        ⌜0 ≤ sint.Z i ∧ sint.Z i < sint.Z s.len ∧ 0 ≤ sint.Z j ∧ sint.Z j < sint.Z s.len⌝ -∗
        P -∗ (P -∗ Φ #(lt (sint.nat i) (sint.nat j))) -∗
        WP (App (App (Val #less) (Val #i)) (Val #j)) {{ Φ }}) }}
    (App (App (Val impl)
      (Val #(interface.mkOk (go.GoType.SliceType t) #s))) (Val #less))
  {{ (b : Bool), RET #b;
      ⌜b = true ↔ ∀ i, 0 < i → i < sint.nat s.len → lt i (i - 1) = false⌝ ∗ P }}

include sem in
/-- **Trust-boundary assumption** (an axiom, not a proof): Go's `sort.SliceIsSorted` on a slice
returns whether no element is `less` than the one before it, calling `less` only on indices of
the slice; why that is true of Go is in the spec's file header (go1.26.11 `sort/slice.go`).

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `sort.SliceIsSorted.impl` (Perennial's
`TrustedCode/sort.lean`, goose `trusted`), to which `sort`'s `Assumptions` pin the table entry; until then
the axiom `sort.SliceIsSorted.wp_proof` over the entry itself, which an instance could bind to another
body. -/
axiom sort.SliceIsSorted.implOk [_root_.Perennial.sort.Assumptions] :
  sort.SliceIsSorted.implSpec (GF := GF) (hG := hG) _root_.Perennial.sort.SliceIsSorted.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

/-- `sort.SliceIsSorted.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem sort.SliceIsSorted.wp_proof : sort.SliceIsSorted.spec (GF := GF) (hG := hG) := by
  unfold sort.SliceIsSorted.spec
  simp only [func_unfold]
  exact sort.SliceIsSorted.implOk

end link

end EtcdGrove
end Perennial

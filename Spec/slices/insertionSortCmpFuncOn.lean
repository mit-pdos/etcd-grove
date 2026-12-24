/-
`insertionSortCmpFunc`'s spec over a comparison function that is right only on the elements that satisfy `P`
(`Proof/slices/SortOnDefs.lean`): Perennial's `slices.insertionSortCmpFunc.spec` with `cmpImplementsOn` for
`cmpImplements`.
-/
module

public import Perennial.Proof.slices.InsertionSortBasics
public import Proof.slices.SortOnDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

abbrev slices.insertionSortCmpFunc.specOn : Prop :=
  ∀ {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
    [IntoValTyped (GF := GF) E Et] (P : E → Prop) (R : E → E → Prop) [StrictWeakOrder R] (data : GoSlice)
    (a b : w64) (cmp : GoFunc) (xs : List E)
      (_HP : ∀ x ∈ xs, P x := by sort_on),
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗
        "Hxs" ∷ data ↦* xs ∗
        "#Hcmp" ∷ cmpImplementsOn P R cmp ∗
        "%Hab_bound" ∷ ⌜0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z b ∧ sint.Z b ≤ xs.length ∧
          xs.length ≤ 2 ^ 62⌝ }}
      (App (App (App (App (Val #(functions insertionSortCmpFunc [Et])) (Val #data)) (Val #a))
        (Val #b)) (Val #cmp))
    {{ (xs' : List E), RET #();
        data ↦* xs' ∗
        "%Hperm" ∷ ⌜xs ≡ₚ xs'⌝ ∗
        "%Hsorted" ∷ ⌜IsSortedSeg R xs' (sint.nat a) (sint.nat b)⌝ ∗
        "%Houtside" ∷ ⌜OutsideSame xs xs' (sint.nat a) (sint.nat b)⌝ }}

end spec

end Perennial

/-
`sets.String` (the deprecated string set, `string.go`, translated with its bodies): `NewString()`
and `String`'s methods `Has` and `Insert` (which convert to the generic `Set[string]`, `cast`, and
call its method), from the generic `Set[T]`'s specs (hypotheses). Lean-first; for
`field.ErrorList.ToAggregate` and `aggregate.Error`, which deduplicate their errors' messages with one.
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.sets.Set__Has
public import Spec.k8s_io.apimachinery.pkg.util.sets.Set__Insert
public import Spec.k8s_io.apimachinery.pkg.util.sets.New

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace sets

open Iris Iris.BI Iris.ProofMode k8s_io.apimachinery.pkg.util.sets

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apimachinery.pkg.util.sets.Assumptions]

/-- `sets.NewString()` (no items): a new empty set. -/
theorem NewString.wp_proofNilOf (wp_New : New.spec (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.sets }}
      (App (Val (@! NewString)) (Val #slice.nil))
    {{ (r : Loc), RET #r; r ↦$ (∅ : GMap GoString Elem) }} := by
  wp_start
  ihave Hn : (slice.nil ↦* ([] : List GoString) : IProp GF) $$ []
  · iapply ownSlice_nil
  wp_auto
  wp_apply (wp_New (K := GoString) (T := go.string) slice.nil (DFrac.own 1) [])
    $$ [$Hn] as %r ⟨Hr, -⟩
  simp only [show insertAll (∅ : GMap GoString Elem) [] = ∅ from rfl]
  iapply HΦ
  iexact Hr

/-- `String.Has`. -/
theorem String.Has.wp_proofOf (wp_Has : Set.Has.spec (GF := GF) (hG := hG))
    (m : Loc) (dq : DFrac) (s : GMap GoString Elem) (k : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.sets ∗ m ↦${dq} s }}
      (App (Val (m @!! String.ty @!! go!"Has")) (Val #k))
    {{ RET #(decide ((s !! k).isSome)); m ↦${dq} s }} := by
  wp_start as Hm
  wp_auto
  rw [func_unfold]
  wp_auto
  wp_apply (wp_Has (T := go.string)) $$ [$Hm] as Hm
  iapply HΦ; iframe

/-- `String.Insert`. -/
theorem String.Insert.wp_proofOf (wp_Insert : Set.Insert.spec (GF := GF) (hG := hG))
    (m : Loc) (s : GMap GoString Elem) (sl : GoSlice) (dq : DFrac)
    (ks : List GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.sets ∗ m ↦$ s ∗ sl ↦*{dq} ks }}
      (App (Val (m @!! String.ty @!! go!"Insert")) (Val #sl))
    {{ RET #m; m ↦$ insertAll s ks ∗ sl ↦*{dq} ks }} := by
  wp_start as ⟨Hm, Hsl⟩
  wp_auto
  rw [func_unfold]
  wp_auto
  wp_apply (wp_Insert (T := go.string)) $$ [$Hm $Hsl] as ⟨Hm, Hsl⟩
  iapply HΦ; iframe

end wps

end sets
end EtcdGrove
end Perennial

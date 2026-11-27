/-
`items.find` searching with an item (its persistent predicate), the form the tree's mutations
use: from `items.find.spec`, whose searched-with item may be a probe (`lessWith`).
-/
module
public import Spec.k8s_io.utils.third_party.forked.golang.btree.items__find

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace btree

open Iris Iris.BI Iris.ProofMode k8s_io.utils.third_party.forked.golang.btree

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.utils.third_party.forked.golang.btree.Assumptions]

/-- `items.find.spec` for an item. -/
def items.find.itemSpec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T] {K : Type} (o : ItemOrder GF V K)
    (sl : GoSlice) (is : List (V × K)) (dq : DFrac) (item : V) (k : K) (less : GoFunc),
  Sorted o.lt is →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.third_party.forked.golang.btree ∗
      sl ↦*{dq} is.map Prod.fst ∗ isLess o less ∗ o.item item k ∗ allItems o is }}
    (App (App (Val (sl @!! items.ty T @!! go!"find")) (Val #item)) (Val #less))
  {{ (index : w64) (found : Bool), RET (PairV #index #found);
      sl ↦*{dq} is.map Prod.fst ∗
      ⌜sint.nat index = countLt o.lt is k ∧ 0 ≤ sint.Z index ∧
        (found = true ↔ ∃ e, is[sint.nat index]? = some e ∧ e.2 = k)⌝ }}

theorem items.find.itemSpec_of (wp : items.find.spec (GF := GF) (hG := hG)) :
    items.find.itemSpec (GF := GF) (hG := hG) := by
  intro V _ _ T _ K o sl is dq item k less Hsorted
  wp_start_folded as ⟨Hsl, #Hless, #Hitem, #Hall⟩
  ihave #HLI := isLess_items o less $$ Hless
  ihave #HLW := lessWith_item o less item k $$ HLI
  iapply wp o sl is dq item k less (o.item item k) Hsorted $$ [Hsl]
  · iframe # ∗
  inext
  iintro %index %found ⟨Hsl, -, %H⟩
  iapply HΦ
  iframe
  ipureintro; exact H

end proof

end btree
end EtcdGrove
end Perennial

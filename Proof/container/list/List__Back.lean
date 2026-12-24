module

public import Spec.container.list.List__Back

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.Back.wp_proof : List.Back.spec (GF := GF) (hG := hG) := by
  intro l xs q
  unfold ownList
  wp_start as ⟨%h, Hlen, Hpath⟩
  icases path_last l q _ _ xs $$ Hpath with ⟨He, Hrestore⟩
  iunfold edge at He
  icases He with ⟨Hn, Hp⟩
  have hsz := h.2.2.1
  wp_auto
  wp_if_destruct
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    subst xs
    simp only [back]
    iapply HΦ
    iframe Hlen
    isplitr
    · ipureintro; exact h
    iapply Hrestore
    unfold edge; iframe Hn Hp
  · cases xs with
    | nil => simp at Hif
    | cons x xs =>
      simp only [back]
      iapply HΦ
      iframe Hlen
      isplitr
      · ipureintro; exact h
      iapply Hrestore
      unfold edge; iframe Hn Hp

end Perennial.EtcdGrove.list

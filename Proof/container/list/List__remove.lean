module

public import Spec.container.list.List__remove
public import Proof.container.list.Path

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.remove.wp_proof : List.remove.spec (GF := GF) (hG := hG) := by
  intro l pre post e v
  unfold ownList
  wp_start as ⟨%h, Hlen, Hpath⟩
  icases path_cut l _ _ pre post e v $$ Hpath with ⟨Hp, Hn, Hl, Hv, Hw⟩
  iunfold edge at Hp
  iunfold edge at Hn
  icases Hp with ⟨Hpn, Hep⟩
  icases Hn with ⟨Hen, Hnp⟩
  wp_auto
  iapply HΦ
  have hw : W64 (pre ++ (e,v) :: post).length - W64 1 = W64 (pre ++ post).length := by
    simp only [List.length_append, List.length_cons]; word
  rw [hw]
  iframe Hv Hlen
  isplitr
  · ipureintro
    obtain ⟨hn, hr, hlen, hd, hm⟩ := h
    have hs : List.Sublist (pre ++ post) (pre ++ (e,v) :: post) :=
      (List.Sublist.cons _ (List.Sublist.refl _)).append_left _
    have hs' := hs.map Prod.fst
    exact ⟨hn, hr, Nat.lt_of_le_of_lt hs.length_le hlen, hd.sublist (hs'.cons_cons _),
      fun h => hm (hs'.subset h)⟩
  iapply Hw
  unfold edge
  iframe Hpn Hnp

end Perennial.EtcdGrove.list

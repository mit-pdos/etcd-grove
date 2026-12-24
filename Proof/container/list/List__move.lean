module

public import Spec.container.list.List__move
public import Proof.container.list.Path

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.move.wp_proof : List.move.spec (GF := GF) (hG := hG) := by
  intro l pre post e v
  unfold ownList
  wp_start as ⟨%h, Hlen, Hpath⟩
  obtain ⟨hn, hr, hlen, hd, hm⟩ := h
  have he : e ≠ root (GF := GF) l := by
    intro heq
    apply (List.nodup_cons.1 hd).1
    simp [heq]
  icases path_cut l _ _ pre post e v $$ Hpath with ⟨Hp, Hn, Hl, Hv, Hw⟩
  iunfold edge at Hp
  iunfold edge at Hn
  icases Hp with ⟨Hpn, Hep⟩
  icases Hn with ⟨Hen, Hnp⟩
  wp_auto
  wp_if_destruct
  · exact absurd rfl he
  ihave Hpath := Hw $$ [Hpn Hnp]
  · unfold edge
    iframe Hpn Hnp
  icases path_first l 1 _ _ (pre ++ post) $$ Hpath with ⟨Hedge, Hrestore⟩
  iunfold edge at Hedge
  icases Hedge with ⟨Ha, Hb⟩
  wp_auto
  iapply HΦ
  have hp : List.Perm (pre ++ (e,v) :: post) ((e,v) :: (pre ++ post)) :=
    List.perm_middle
  rw [hp.length_eq] at hlen
  rw [hp.length_eq]
  simp only [path, edge]
  iframe Hlen Ha Hep Hl Hv
  isplitr
  · ipureintro
    have hp' := hp.map Prod.fst
    exact ⟨hn, hr, hlen, (hp'.cons _).nodup_iff.mp hd, fun h => hm (hp'.mem_iff.mpr h)⟩
  iapply Hrestore $$ %e
  iframe Hen Hb

end Perennial.EtcdGrove.list

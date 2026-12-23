module

public import Spec.container.list.List__MoveToFront
public import Spec.container.list.List__move
public import Proof.container.list.Path

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.MoveToFront.wp_proof
    (wp_move : List.move.spec (GF := GF) (hG := hG)) :
    List.MoveToFront.spec (GF := GF) (hG := hG) := by
  intro l pre post e v
  wp_start as Hlist
  iunfold ownList at Hlist
  icases Hlist with ⟨%h, Hlen, Hpath⟩
  icases path_member l 1 _ _ pre post e v $$ Hpath with ⟨Hl, Hv, Hw⟩
  wp_auto
  ihave Hpath := Hw $$ Hl Hv
  icases path_first l 1 _ _ (pre ++ (e,v) :: post) $$ Hpath with ⟨Hedge, Hrestore⟩
  iunfold edge at Hedge
  icases Hedge with ⟨Ha, Hb⟩
  wp_auto
  ihave Hpath := Hrestore $$ %(root (GF := GF) l) [Ha Hb]
  · unfold edge
    iframe Ha Hb
  wp_if_destruct
  · have hp : pre = [] := by
      cases pre with
      | nil => rfl
      | cons x xs =>
        have hd := (List.nodup_cons.1 (List.nodup_cons.1 h.2.2.2.1).2).1
        have he : x.1 = e := Hif
        simp [he] at hd
    subst pre
    iapply HΦ
    unfold ownList
    simp only [List.nil_append]
    iframe Hlen Hpath
    ipureintro; exact h
  wp_apply (wp_move l pre post e v) $$ [Hlen Hpath] as H
  · unfold ownList
    iframe Hlen Hpath
    ipureintro; exact h
  iapply HΦ
  iexact H

end Perennial.EtcdGrove.list

module

public import Spec.container.list.List__Remove
public import Proof.container.list.Path
public import Spec.container.list.List__remove

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.Remove.wp_proof
    (wp_remove : List.remove.spec (GF := GF) (hG := hG)) :
    List.Remove.spec (GF := GF) (hG := hG) := by
  intro l pre post e v
  wp_start as Hlist
  iunfold ownList at Hlist
  icases Hlist with ⟨%h, Hlen, Hpath⟩
  icases path_member l 1 _ _ pre post e v $$ Hpath with ⟨Hl, Hv, Hw⟩
  wp_auto
  ihave Hpath := Hw $$ Hl Hv
  wp_apply (wp_remove l pre post e v) $$ [Hlen Hpath] as ⟨Hlist, Hv⟩
  · unfold ownList
    iframe Hlen Hpath
    ipureintro; exact h
  iapply HΦ
  iframe Hlist Hv

end Perennial.EtcdGrove.list

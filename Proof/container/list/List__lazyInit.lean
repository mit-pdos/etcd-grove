module

public import Spec.container.list.List__lazyInit

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.lazyInit.wp_proof : List.lazyInit.spec (GF := GF) (hG := hG) := by
  intro l xs
  unfold ownList
  wp_start as ⟨%h, Hlen, Hpath⟩
  icases path_first l 1 _ _ xs $$ Hpath with ⟨He, Hrestore⟩
  iunfold edge at He
  icases He with ⟨Hn, Hp⟩
  have hf : front (root (GF := GF) l) xs ≠ null := by
    cases xs with
    | nil => exact h.2.1
    | cons x xs =>
      intro he
      apply h.2.2.2.2
      exact List.mem_cons.mpr (.inl he.symm)
  wp_auto
  wp_if_destruct
  · exact absurd Hif hf
  iapply HΦ
  iframe Hlen
  isplitr
  · ipureintro; exact h
  iapply Hrestore $$ %_
  unfold edge; iframe Hn Hp

end Perennial.EtcdGrove.list

module

public import Spec.container.list.List__Init

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.Init.wp_proof : List.Init.spec (GF := GF) (hG := hG) := by
  intro l v
  wp_start as Hl
  ihave %hn := typedPointsto_not_null _ _ _ $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hl
  ihave %hr := typedPointsto_not_null _ _ _ $$ root
  icases typedPointsto_split _ _ _ $$ root with Hr
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hr
  wp_auto
  iapply HΦ
  simp only [ownList, path, edge, list.root, List.length_nil]
  iframe next prev len
  ipureintro
  exact ⟨hn, hr, by decide, by simp, by simp⟩

end Perennial.EtcdGrove.list

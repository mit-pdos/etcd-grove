module

public import Spec.container.list.List__Len

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.Len.wp_proof : List.Len.spec (GF := GF) (hG := hG) := by
  intro l xs q
  unfold ownList
  wp_start as ⟨%h, Hlen, Hpath⟩
  wp_auto
  iapply HΦ
  iframe Hlen Hpath
  ipureintro; exact h

end Perennial.EtcdGrove.list

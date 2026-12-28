/-
`NewFlagSet` (see its spec).
-/
module

public import Spec.flag.NewFlagSet
public import Proof.flag.Lemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

theorem flag.NewFlagSet.wp_proof : flag.NewFlagSet.spec (GF := GF) (hG := hG) := by
  intro name eh
  wp_start
  wp_auto
  iapply HΦ
  unfold flag.ownFlagSet
  iexists _, ∅, ∅
  iframe «$r0»
  unfold flag.ownMapN
  isplitl
  · ileft; ipureintro; exact ⟨rfl, rfl⟩
  isplitl
  · ileft; ipureintro; exact ⟨rfl, rfl⟩
  isplitl
  · iapply ownSlice_nil
  isplitl
  · ipureintro
    exact ⟨rfl, rfl, ⟨by simp, by simp, by simp⟩⟩
  isplitl
  · ipureintro
    intro n; simp
  isplitl
  · ipureintro
    intro n l; simp
  isplitl
  · imodintro
    iintro %n %l %h
    simp at h
  · imodintro
    iintro %fl %h
    simp at h

end proof

end EtcdGrove
end Perennial

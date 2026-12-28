/-
The zero `flag.FlagSet` (klog's package variable `commandLine`), 2026-12-28.
-/
module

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

/-- **A zero `FlagSet` is an empty one** (`var fs flag.FlagSet`; Go's documentation: "The zero value of a FlagSet has no
name and has ContinueOnError error handling"). -/
theorem flag.ownFlagSet_zero (f : Loc) :
    f ↦ (zero_val _root_.Perennial.flag.FlagSet) ⊢ flag.ownFlagSet (GF := GF) f {} := by
  iintro Hf
  unfold flag.ownFlagSet
  iexists _, ∅, ∅
  iframe Hf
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

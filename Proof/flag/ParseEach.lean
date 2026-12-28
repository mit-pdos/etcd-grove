/-
The premise of `FlagSet.Parse` (`valueSets`, a chain of the caller's resources) from one pre and one post per argument:
what `Set` of the `i`-th argument takes and gives (`Pre i`, `Post i`), owned separately, so for arguments whose flags
share nothing.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.flag.Defs
public import Perennial.Proof.ProofPrelude

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section each
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

/-- Before the `i`-th argument: the posts of the ones done, the pres of the others. -/
def flag.eachState (Pre Post : Nat → IProp GF) (sets : List (GoString × GoString)) (i : Nat) : IProp GF :=
  iprop(([∗list] j ↦ _a ∈ sets.take i, Post j) ∗ ([∗list] j ↦ _a ∈ sets.drop i, Pre (i + j)))

theorem flag.eachState_zero (Pre Post : Nat → IProp GF) (sets : List (GoString × GoString)) :
    ([∗list] j ↦ _a ∈ sets, Pre j) ⊢ flag.eachState Pre Post sets 0 := by
  unfold flag.eachState
  simp only [List.take_zero, List.drop_zero, Nat.zero_add]
  iintro H
  iframe H
  iapply BigSepL.bigSepL_nil.2
  itrivial

theorem flag.eachState_length (Pre Post : Nat → IProp GF) (sets : List (GoString × GoString)) :
    flag.eachState Pre Post sets sets.length ⊢ [∗list] j ↦ _a ∈ sets, Post j := by
  unfold flag.eachState
  rw [List.take_length]
  iintro ⟨H, -⟩
  iexact H

/-- See the file header: `P := flag.eachState Pre Post sets`. -/
theorem flag.valueSets_each (flags : List _root_.Perennial.flag.Flag) (Pre Post : Nat → IProp GF)
    (sets : List (GoString × GoString)) :
    (□ ∀ (i : Nat) (a : GoString × GoString), ⌜sets[i]? = some a⌝ →
      ∃ fl, ⌜fl ∈ flags ∧ fl.Name' = a.1 ∧ a.1 ≠ []⌝ ∗ flag.valueSet fl.Value' a.2 (Pre i) (Post i)) ⊢
    flag.valueSets flags (flag.eachState Pre Post sets) sets := by
  unfold flag.valueSets
  iintro #H !> %i %a %ha
  ihave ⟨%fl, %hfl, #Hs⟩ := H $$ %i %a %ha
  iexists fl
  isplitr
  · ipureintro; exact hfl
  unfold flag.valueSet
  icases Hs with ⟨%ii, %hii, #Hs⟩
  iexists ii
  isplitr
  · ipureintro; exact hii
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 ha
  unfold flag.eachState
  rw [List.drop_eq_getElem_cons hlt, List.take_add_one, ha, he, show (some a).toList = [a] from rfl]
  iintro !> %Φ ⟨HPost, HPre⟩ HΦ
  icases BigSepL.bigSepL_cons.1 $$ HPre with ⟨Hi, HPre⟩
  iapply Hs $$ Hi
  inext
  iintro Hi
  iapply HΦ
  isplitl [HPost Hi]
  · iapply BigSepL.bigSepL_snoc.2
    iframe HPost
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    iexact Hi
  · simp only [Nat.add_assoc, Nat.add_comm 1]
    iexact HPre

end each

end EtcdGrove
end Perennial

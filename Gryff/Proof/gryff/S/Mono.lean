/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/S/Mono.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

Unit S: the replicas' `crtInstance` lower-bound authorities (`epaxosOwn`'s `[∗list] q ∈ finRange nR,
monoNatAuthOwn (ρ.crt q) 1 _`): a lower bound out, a lower bound below.
-/
module

public import Perennial.Ghost.MonoNat

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.gryff.unitS

open Iris Iris.BI ProofMode Perennial

variable {GF : BundledGFunctors} [AllG GF]

/-- A lower bound of row `q`'s authority. -/
theorem monos_lb {n : Nat} (f : Fin n → GName) (g : Fin n → Nat) (q : Fin n) :
    ([∗list] q' ∈ List.finRange n, (monoNatAuthOwn (f q') 1 (g q') : IProp GF)) ⊢
      ([∗list] q' ∈ List.finRange n, monoNatAuthOwn (f q') 1 (g q')) ∗
        monoNatLbOwn (f q) (g q) := by
  iintro H
  icases (BigSepL.bigSepL_mem_acc
    (Φ := fun q' : Fin n => (monoNatAuthOwn (GF := GF) (f q') 1 (g q') : IProp GF))
    (List.mem_finRange q)) $$ H with ⟨Hq, Hback⟩
  ihave #L := monoNatLbOwn_get (f q) 1 (g q) $$ Hq
  isplitl
  · iapply Hback; iexact Hq
  · iexact L

/-- One authority with a lower bound: the bound is below (the authority kept). -/
theorem auth_lb_le (γ : GName) (q : Qp) (a n : Nat) :
    (monoNatAuthOwn γ q a : IProp GF) ∗ monoNatLbOwn γ n ⊢ monoNatAuthOwn γ q a ∗ ⌜n ≤ a⌝ := by
  refine (persistent_entails_left (Q := iprop(⌜n ≤ a⌝)) ?_).trans ?_
  · iintro ⟨H, Hlb⟩
    icases monoNatLbOwn_valid γ q a n $$ H Hlb with %⟨-, h⟩
    ipureintro; exact h
  · iintro ⟨⟨H, -⟩, %h⟩
    iframe H; ipureintro; exact h

/-- A lower bound of row `q` is below its authority. -/
theorem monos_le {n' : Nat} (f : Fin n' → GName) (g : Fin n' → Nat) (q : Fin n') (n : Nat) :
    ([∗list] q' ∈ List.finRange n', (monoNatAuthOwn (f q') 1 (g q') : IProp GF)) ∗
        monoNatLbOwn (f q) n ⊢
      ([∗list] q' ∈ List.finRange n', monoNatAuthOwn (f q') 1 (g q')) ∗ ⌜n ≤ g q⌝ := by
  iintro ⟨H, Hlb⟩
  icases (BigSepL.bigSepL_mem_acc
    (Φ := fun q' : Fin n' => (monoNatAuthOwn (GF := GF) (f q') 1 (g q') : IProp GF))
    (List.mem_finRange q)) $$ H with ⟨Hq, Hback⟩
  icases auth_lb_le (f q) 1 (g q) n $$ [Hq Hlb] with ⟨Hq, %h⟩
  · iframe
  isplitl
  · iapply Hback; iexact Hq
  · ipureintro; exact h

/-- A wand from a pure premise into a persistent (absorbing) proposition is persistent
(`icoordOk`'s callbacks: `⌜..⌝ -∗ specT ..`). -/
theorem pureWand_persistent {PROP : Type _} [BI PROP] [BIPersistentlyForall PROP] (φ : Prop) (P : PROP) [Persistent P]
    [Absorbing P] : Persistent iprop(⌜φ⌝ -∗ P) :=
  ⟨pure_wand_forall.1.trans <| Persistent.persistent.trans (persistently_mono pure_wand_forall.2)⟩

end Perennial.gryff.unitS

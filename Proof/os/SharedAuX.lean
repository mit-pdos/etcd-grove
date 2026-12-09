/-
**PROTOTYPE (issue #92, M1's R1 correction; branch `robust-scaffold-wal/2026-12-09`).** `osAUnc` with a binder: an
atomic update whose opening receives the generation's `notCrashed` and gives it back at once (as `osAUnc`,
`SharedAu.lean`), and whose precondition is chosen at the opening (`∃ x, α x`, as an `AU`'s `∃∃`), the commit's
postcondition and result depending on that choice. The shape a client's update needs to be served from a
crash-aware invariant at an `os` step (R1, `logs/h7/n4b/r1-*`): the client opens its invariant with the token at
the opening, returns the token, and closes the invariant at the abort or the commit, which need no token. A plain
`AU` is one (`au_osAUncX`, the token ignored); one with the token is a plain `AU` whose commit returns it
(`osAUncX_au`). Untrusted.
-/
module

public import Proof.os.SharedAu

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace Fs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

section aux
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- The accessor of `osAUncX`, with `Ψ` the update itself (for the abort). -/
def osAUncXPre {X A : Type} (α : X → IProp GF) (β Q : X → A → IProp GF) (M : CoPset) (Ψ : Unit → IProp GF)
    (_ : Unit) : IProp GF :=
  iprop(notCrashed -∗ |={M, ∅}=> ∃ x, α x ∗ notCrashed ∗
    ((α x ={∅, M}=∗ Ψ ()) ∧ (∀ o, β x o ={∅, M}=∗ Q x o)))

instance osAUncXPre_mono {X A : Type} (α : X → IProp GF) (β Q : X → A → IProp GF) (M : CoPset) :
    BIMonoPred (osAUncXPre (L := L) α β Q M) where
  mono_pred := by
    intro _ _ _ _
    unfold osAUncXPre
    iintro #H %_ Hp Hnc
    imod Hp $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
    imodintro
    iexists x
    iframe Hα Hnc
    isplit
    · iintro Hα
      icases Hcl with ⟨Hcl, -⟩
      imod Hcl $$ Hα with Hp
      imodintro
      iapply H $$ Hp
    · icases Hcl with ⟨-, Hcl⟩
      iexact Hcl
  mono_pred_ne := ⟨fun _ _ _ _ => .rfl⟩

/-- **`osAUnc` with a binder**: precondition `α x` for an `x` the opening chooses, outcome `o` with `β x o`,
`Q x o`, outer mask `M`. -/
def osAUncX {X A : Type} (α : X → IProp GF) (β Q : X → A → IProp GF) (M : CoPset) : IProp GF :=
  bi_greatest_fixpoint (osAUncXPre (L := L) α β Q M) ()

theorem osAUncX_unfold {X A : Type} (α : X → IProp GF) (β Q : X → A → IProp GF) (M : CoPset) :
    osAUncX (L := L) α β Q M ⊢ osAUncXPre (L := L) α β Q M (fun _ => osAUncX (L := L) α β Q M) () :=
  greatest_fixpoint_unfold_mp _

/-- **Introducing `osAUncX`** (coinduction). -/
theorem osAUncX_coiter {X A : Type} (α : X → IProp GF) (β Q : X → A → IProp GF) (P : IProp GF) (M : CoPset) :
    ⊢ □ (P -∗ osAUncXPre (L := L) α β Q M (fun _ => P) ()) -∗ P -∗ osAUncX (L := L) α β Q M := by
  iintro #H HP
  unfold osAUncX
  iapply greatest_fixpoint_coiter (osAUncXPre (L := L) α β Q M) (fun _ => P) $$ [] %() HP
  iintro !> %_ HP
  iapply H $$ HP

/-- **A plain atomic update is an `osAUncX`** (its opening ignores the token): what lets a client with a plain
`AU` (no crash-aware state) call a spec taking `osAUncX`. -/
theorem au_osAUncX {X : Type} (α : X → IProp GF) (β Q : X → IProp GF) (M : CoPset) :
    AU <{ ∃∃ (x : X), α x }> @ M, ∅ <{ β x, COMM Q x }> ⊢
      osAUncX (L := L) α (fun x (_ : Unit) => β x) (fun x _ => Q x) M := by
  iintro Hau
  iapply osAUncX_coiter α (fun x (_ : Unit) => β x) (fun x _ => Q x)
    (iprop(AU <{ ∃∃ (x : X), α x }> @ M, ∅ <{ β x, COMM Q x }>)) M $$ [] Hau
  iintro !> Hau
  unfold osAUncXPre
  iintro Hnc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%x, Hα, Hcl⟩
  imodintro
  iexists x
  iframe Hnc
  isplitl [Hα]
  · irevert Hα
    dsimp only [Std.Tele.app]
    iintro Hα
    iexact Hα
  isplit
  · icases Hcl with ⟨Hab, -⟩
    iintro Hα
    iapply Hab
    irevert Hα
    dsimp only [Std.Tele.app]
    iintro Hα
    iexact Hα
  · icases Hcl with ⟨-, Hco⟩
    iintro %_ Hβ
    isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hco
    iapply Hco $$ Hβ

/-- **A plain atomic update with two binders gives `osAUncX`'s accessor** over the pair, the update itself as the
abort's result: the step of `au_osAUncX2`, and what a spec that hands the update back as given on an abort (a
resource `U` with `□ (U -∗ osAUncXPre … (fun _ => U) ())`) takes from a plain client. -/
theorem au_osAUncXPre2 {X1 X2 : Type} (α β Q : X1 → X2 → IProp GF) (M : CoPset) :
    AU <{ ∃∃ (x1 : X1) (x2 : X2), α x1 x2 }> @ M, ∅ <{ β x1 x2, COMM Q x1 x2 }> ⊢
      osAUncXPre (L := L) (fun p : X1 × X2 => α p.1 p.2) (fun p (_ : Unit) => β p.1 p.2)
        (fun p _ => Q p.1 p.2) M
        (fun _ => iprop(AU <{ ∃∃ (x1 : X1) (x2 : X2), α x1 x2 }> @ M, ∅ <{ β x1 x2, COMM Q x1 x2 }>)) () := by
  iintro Hau
  unfold osAUncXPre
  iintro Hnc
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil] at Hacc
  icases Hacc with ⟨%x1, %x2, Hα, Hcl⟩
  imodintro
  iexists (x1, x2)
  iframe Hnc
  isplitl [Hα]
  · irevert Hα
    dsimp only [Std.Tele.app]
    iintro Hα
    iexact Hα
  isplit
  · icases Hcl with ⟨Hab, -⟩
    iintro Hα
    iapply Hab
    irevert Hα
    dsimp only [Std.Tele.app]
    iintro Hα
    iexact Hα
  · icases Hcl with ⟨-, Hco⟩
    iintro %_ Hβ
    isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hco
    iapply Hco $$ Hβ

/-- **A plain atomic update with two binders is an `osAUncX`** over the pair. -/
theorem au_osAUncX2 {X1 X2 : Type} (α β Q : X1 → X2 → IProp GF) (M : CoPset) :
    AU <{ ∃∃ (x1 : X1) (x2 : X2), α x1 x2 }> @ M, ∅ <{ β x1 x2, COMM Q x1 x2 }> ⊢
      osAUncX (L := L) (fun p : X1 × X2 => α p.1 p.2) (fun p (_ : Unit) => β p.1 p.2) (fun p _ => Q p.1 p.2) M := by
  iintro Hau
  iapply osAUncX_coiter (fun p : X1 × X2 => α p.1 p.2) (fun p (_ : Unit) => β p.1 p.2) (fun p _ => Q p.1 p.2)
    (iprop(AU <{ ∃∃ (x1 : X1) (x2 : X2), α x1 x2 }> @ M, ∅ <{ β x1 x2, COMM Q x1 x2 }>)) M $$ [] Hau
  iintro !> Hau
  iapply au_osAUncXPre2 $$ Hau

/-- **An `osAUncX` with the token is a plain `AU`** whose commit gives the token back. -/
theorem osAUncX_au {X : Type} (α : X → IProp GF) (β Q : X → IProp GF) (M : CoPset) :
    notCrashed (GF := GF) ∗ osAUncX (L := L) α (fun x (_ : Unit) => β x) (fun x _ => Q x) M ⊢
      AU <{ ∃∃ (x : X), α x }> @ M, ∅ <{ β x, COMM notCrashed (GF := GF) ∗ Q x }> := by
  iintro ⟨Hnc, Hau⟩
  iauintro
  unfold atomic_acc
  ihave Hacc := osAUncX_unfold _ _ _ M $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  try isimp only [texist_cons, texist_nil, tforall_nil, Std.Tele.app]
  imodintro
  iexists x
  iframe Hα
  isplit
  · iintro Hα
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hau
    imodintro
    iframe Hnc Hau
  · iintro Hβ
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %() Hβ with HQ
    imodintro
    iframe Hnc HQ

/-- **Widening `osAUncX`'s outer mask.** -/
theorem osAUncX_mask_weaken {X A : Type} (α : X → IProp GF) (β Q : X → A → IProp GF) {M1 M2 : CoPset}
    (hM : M1 ⊆ M2) :
    osAUncX (L := L) α β Q M1 ⊢ osAUncX (L := L) α β Q M2 := by
  iintro Hau
  iapply osAUncX_coiter α β Q (osAUncX (L := L) α β Q M1) M2 $$ [] Hau
  iintro !> Hau
  ihave Hacc := osAUncX_unfold α β Q M1 $$ Hau
  unfold osAUncXPre
  iintro Hnc
  imod (fupd_mask_subseteq hM) with Hclose
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  imodintro
  iexists x
  iframe Hα Hnc
  isplit
  · iintro Hα
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hau
    imod Hclose
    imodintro
    iexact Hau
  · iintro %o Hβ
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %o Hβ with HQ
    imod Hclose
    imodintro
    iexact HQ

/-- **One crash-guarded invariant around an `osAUncX`** (#92 R1, the n-deep nesting: apply once per invariant). The
invariant `inv N (B ∨ crashed ∗ tok)` is opened with the token the outer opening lends, the inner update opened with the
same token (returned at once); the step `hStep` turns the body and the inner precondition into the outer one, and back
on an abort, or the outer postcondition into the body and the inner postcondition on a commit. The body must be
timeless (the invariant is opened without a later credit). -/
theorem osAUncX_layer {X Y A : Type} (N : Namespace) (B tok : IProp GF) [Timeless B] [Timeless tok]
    (αi : X → IProp GF) (βi Q : X → A → IProp GF) (α : Y → IProp GF) (β : Y → A → IProp GF) (Mi M : CoPset)
    (hN : (↑N : CoPset) ⊆ M) (hMi : Mi ⊆ M \ ↑N)
    (hStep : ∀ x, B ∗ αi x ⊢ ∃ y, α y ∗ ((α y -∗ B ∗ αi x) ∧ (∀ o, β y o ==∗ B ∗ βi x o))) :
    ⊢ inv N iprop(B ∨ crashed ∗ tok) -∗ osAUncX (L := L) αi βi Q Mi -∗
      osAUncX (L := L) α β (fun _ o => iprop(∃ x, Q x o)) M := by
  iintro #Hinv Hc
  iapply osAUncX_coiter α β (fun _ o => iprop(∃ x, Q x o)) (osAUncX (L := L) αi βi Q Mi) M $$ [] Hc
  iintro !> Hc
  unfold osAUncXPre
  iintro Hnc
  imod inv_acc hN $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (HB | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod (fupd_mask_subseteq hMi) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ Mi $$ Hc
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases hStep x $$ [HB Hα] with ⟨%y, Ho, Hback⟩
  · iframe HB Hα
  imodintro
  iexists y
  iframe Ho Hnc
  isplit
  · iintro Ho
    icases Hback with ⟨Hb, -⟩
    icases Hb $$ Ho with ⟨HB, Hα⟩
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hc
    imod Hmc with -
    imod Hclose $$ [HB] with -
    · inext; ileft; iexact HB
    imodintro
    iexact Hc
  · iintro %o Hβ
    icases Hback with ⟨-, Hf⟩
    imod Hf $$ %o Hβ with ⟨HB, Hβi⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %o Hβi with HQ
    imod Hmc with -
    imod Hclose $$ [HB] with -
    · inext; ileft; iexact HB
    imodintro
    iexists x
    iexact HQ

end aux

end Fs
end Perennial

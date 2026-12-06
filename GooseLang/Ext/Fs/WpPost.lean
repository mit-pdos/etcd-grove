/-
A weakest precondition of one operation of an extension, strengthened by what every step of the
semantics' operation returns (`wp_ext_post`): when each step of `o` on `v` (in the semantics the
program runs, which may be restricted by a premise, `Assumptions.lean`) ends in a value `r` with `Ψ r`,
a proof of `WP (ExternalOp X.name o v) {{ r, ⌜Ψ r⌝ -∗ Φ r }}` is one of `WP … {{ Φ }}`. It lets a
spec of the operation proved over any semantics (with its error arms) give, over a semantics whose
premise rules the errors out, a spec without them, from the spec itself. Untrusted.
-/
module

public import Perennial.GooseLang.Lifting

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode
open EctxLanguage

section post
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

/-- Every step of an extension's operation (in the program's semantics) is a step of the
extension's semantics. -/
theorem extOp_step_inv {X : GooseExt} [ExtSemantics X] [ExtInterp X] [hX : HasExt X] (o : String) (v : val)
    (hv : v.isPanic = false) {σ₁ : BcfgState} {obs e₂ σ₂ eₜ}
    (hst : PrimStep.primStep (ExternalOp X.name o (Val v), σ₁) obs (e₂, σ₂, eₜ)) :
    ∃ tf h g h' σ' g',
      ExtSemantics.step (E := X) tf o v h (hX.mem.get σ₁.1.1.world) g e₂ h' σ' g' := by
  have hsub : SubredexesAreValues (ExternalOp X.name o (Val v)) :=
    EctxItemLanguage.subredexes_are_values (fun Ki e' h => by
      cases Ki <;> (try simp only [fillItem] at h) <;> cases h <;> rfl)
  have hb := baseStep_of_primStep hst hsub
  rcases σ₁ with ⟨σ, f⟩
  obtain ⟨σ', -, hh⟩ := (boundedBaseStep_plain (σ := σ) (f := f) rfl).1 hb
  have hnu : ∀ p, ¬ Unwinds (ExternalOp X.name o (Val v)) p := by not_unwinds
  cases baseStep_of_headStep hnu hh with
  | ExternalOpS _ _ _ _ _ _ Hst =>
    obtain ⟨h', σ'', g', Hst', -⟩ := (extStep_named _ _ _ _ _).1 Hst
    exact ⟨_, _, _, h', σ'', g', (HasExt.step_iff ..).1 Hst'⟩

/-- `extOp_step_inv` with the state after: the step of the extension's semantics ends in the
extension's state of `σ₂`. -/
theorem extOp_step_invS {X : GooseExt} [ExtSemantics X] [ExtInterp X] [hX : HasExt X] (o : String)
    (v : val) (hv : v.isPanic = false) {σ₁ : BcfgState} {obs e₂ σ₂ eₜ}
    (hst : PrimStep.primStep (ExternalOp X.name o (Val v), σ₁) obs (e₂, σ₂, eₜ)) :
    ∃ tf h g h' g',
      ExtSemantics.step (E := X) tf o v h (hX.mem.get σ₁.1.1.world) g e₂ h'
        (hX.mem.get σ₂.1.1.world) g' := by
  have hsub : SubredexesAreValues (ExternalOp X.name o (Val v)) :=
    EctxItemLanguage.subredexes_are_values (fun Ki e' h => by
      cases Ki <;> (try simp only [fillItem] at h) <;> cases h <;> rfl)
  have hb := baseStep_of_primStep hst hsub
  rcases σ₁ with ⟨σ, f⟩
  obtain ⟨σ', rfl, hh⟩ := (boundedBaseStep_plain (σ := σ) (f := f) rfl).1 hb
  have hnu : ∀ p, ¬ Unwinds (ExternalOp X.name o (Val v)) p := by not_unwinds
  cases baseStep_of_headStep hnu hh with
  | ExternalOpS _ _ _ _ _ _ Hst =>
    obtain ⟨h', σ'', g', Hst', rfl⟩ := (extStep_named _ _ _ _ _).1 Hst
    show ∃ tf h g h'' g'', ExtSemantics.step (E := X) tf o v h (hX.mem.get σ.1.world) g e₂ h''
      (hX.mem.get (hX.mem.set σ.1.world σ'')) g''
    rw [ExtIn.get_set]
    exact ⟨_, _, _, _, _, (HasExt.step_iff ..).1 Hst'⟩

/-- **A weakest precondition of an extension's operation, strengthened by its steps** (see the file
header). -/
theorem wp_ext_post {X : GooseExt} [ExtSemantics X] [ExtInterp X] [hX : HasExt X] (o : String) (v : val)
    (hv : v.isPanic = false) (Ψ : val → Prop)
    (hΨ : ∀ {tf : GoTypeFns} h σ g e' h' σ' g', ExtSemantics.step (E := X) tf o v h σ g e' h' σ' g' →
      ∃ r, e' = Val r ∧ Ψ r)
    (Φ : val → IProp GF) :
    WP (ExternalOp X.name o (Val v)) @ s; E {{ r, ⌜Ψ r⌝ -∗ Φ r }} ⊢
      WP (ExternalOp X.name o (Val v)) @ s; E {{ Φ }} := by
  have h' : ToVal.toVal (Val := val) (ExternalOp X.name o (Val v)) = none := rfl
  iintro Hwp
  iapply wp_unfold.2
  ihave Hwp := wp_unfold.1 $$ Hwp
  unfold wp.pre
  rw [h']
  dsimp only
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  imod Hwp $$ %σ₁ %ns %obs %obs' %nt Hσ with ⟨%Hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact Hred
  iintro %e₂ %σ₂ %eₜ %Hstep Hcred
  obtain ⟨tf, h, g, h', σ', g', Hst⟩ := extOp_step_inv o v hv Hstep
  obtain ⟨r, rfl, hr⟩ := hΨ _ _ _ _ _ _ _ Hst
  ihave H := H $$ %(Val r) %σ₂ %eₜ %Hstep Hcred
  iapply step_fupdN_wand $$ H
  iintro H
  imod H with ⟨Hσ, Hwp, Hefs⟩
  imodintro
  iframe Hσ Hefs
  iapply wp_value_fupd'.2
  imod wp_value_fupd'.1 $$ Hwp with Hwp
  imodintro
  iapply Hwp
  ipureintro; exact hr

/-- The accessor that opens nothing: a resource the caller holds (`wp_ext_postS`). -/
theorem acc_self (P : IProp GF) :
    ⊢ P -∗ (notCrashed (GF := GF) -∗ |={E, E}=> notCrashed (GF := GF) ∗ P ∗ (P ={E, E}=∗ P)) := by
  iintro HP Hnc
  imodintro
  iframe Hnc HP
  iintro HP
  imodintro
  iexact HP

/-- **`wp_ext_post` with a fact of the state** from a resource `P` an accessor opens at the call
(`hP`: `P` and the extension's interpretation of its state `σ` give `R σ`); the step from such a
state ends in a value with `Ψ`, or goes to `e0`, whose weakest precondition holds (`He0`: the file
extension's stall, `e0 = stallLoop`, `World.lean`'s `wp_stallLoop`). The accessor (given
`notCrashed`, which it gives back; mask `E` to `Ei`) is opened, the fact read off the state the step
starts from (the operation being one step, the state is the step's), and closed with `P` unchanged,
giving `Q`, which goes to the proof of the operation's spec. A `P` the caller holds is the accessor
that opens nothing (`acc_self`, `Ei = E`, `Q = P`); a `P` in an invariant or an atomic update is
read without committing it. -/
theorem wp_ext_postS {X : GooseExt} [ExtSemantics X] [I : ExtInterp X] [hX : HasExt X]
    (o : String) (v : val) (hv : v.isPanic = false) (P : IProp GF) (R : X.LocalState → Prop)
    (hP : ∀ σ, iprop(P ∗ I.localCtx (extLocalGS X) σ) ⊢ ⌜R σ⌝) (Ψ : val → Prop) (e0 : Expr)
    (hΨ : ∀ {tf : GoTypeFns} h σ g e' h' σ' g', R σ →
      ExtSemantics.step (E := X) tf o v h σ g e' h' σ' g' →
      (∃ r, e' = Val r ∧ Ψ r) ∨ e' = e0)
    (Φ : val → IProp GF) (He0 : ⊢ WP e0 @ s; E {{ Φ }}) (Ei : CoPset) (Q : IProp GF) :
    ⊢ (notCrashed (GF := GF) -∗ |={E, Ei}=> notCrashed (GF := GF) ∗ P ∗ (P ={Ei, E}=∗ Q)) -∗
      (Q -∗ WP (ExternalOp X.name o (Val v)) @ s; E {{ r, ⌜Ψ r⌝ -∗ Φ r }}) -∗
      WP (ExternalOp X.name o (Val v)) @ s; E {{ Φ }} := by
  have h' : ToVal.toVal (Val := val) (ExternalOp X.name o (Val v)) = none := rfl
  iintro Hacc Hwp
  iapply wp_unfold.2
  unfold wp.pre
  rw [h']
  dsimp only
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  rcases σ₁ with ⟨σ, c⟩
  icases (goose_bstateInterp_eq σ c ns (obs ++ obs') nt).1 $$ Hσ with ⟨Hσ, Hc, Ht, Hnc⟩
  icases (goose_stateInterp_eq σ ns (obs ++ obs') nt).1 $$ Hσ with
    ⟨Hheap, Hext, Hgs, %Hlctx, Hgext, Hproph⟩
  icases HasExt.localCtx_acc (X := X) _ $$ Hext with ⟨Hl, Hlclose⟩
  imod Hacc $$ Hnc with ⟨Hnc, HP, Hclose⟩
  icases persistent_entails_right (hP (hX.mem.get σ.1.world)) $$ [HP Hl] with ⟨%hR, HP, Hl⟩
  · iframe
  imod Hclose $$ HP with HP
  ihave Hσ : stateInterp (GF := GF) ((σ, c) : BcfgState) ns (obs ++ obs') nt $$
    [Hheap Hl Hlclose Hgs Hgext Hproph Hc Ht Hnc]
  · iapply (goose_bstateInterp_eq σ c ns (obs ++ obs') nt).2
    iframe Hc Ht Hnc
    iapply (goose_stateInterp_eq σ ns (obs ++ obs') nt).2
    ihave Hl := Hlclose $$ Hl
    rw [ExtIn.set_get]
    iframe
    ipureintro; exact Hlctx
  ihave Hwp := Hwp $$ HP
  ihave Hwp := wp_unfold.1 $$ Hwp
  unfold wp.pre
  rw [h']
  dsimp only
  imod Hwp $$ %(σ, c) %ns %obs %obs' %nt Hσ with ⟨%Hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact Hred
  iintro %e₂ %σ₂ %eₜ %Hstep Hcred
  obtain ⟨tf, h, g, h', σ', g', Hst⟩ := extOp_step_inv o v hv Hstep
  rcases hΨ _ _ _ _ _ _ _ hR Hst with ⟨r, rfl, hr⟩ | he
  · ihave H := H $$ %(Val r) %σ₂ %eₜ %Hstep Hcred
    iapply step_fupdN_wand $$ H
    iintro H
    imod H with ⟨Hσ, Hwp, Hefs⟩
    imodintro
    iframe Hσ Hefs
    iapply wp_value_fupd'.2
    imod wp_value_fupd'.1 $$ Hwp with Hwp
    imodintro
    iapply Hwp
    ipureintro; exact hr
  · subst he
    ihave H := H $$ %_ %σ₂ %eₜ %Hstep Hcred
    iapply step_fupdN_wand $$ H
    iintro H
    imod H with ⟨Hσ, -, Hefs⟩
    imodintro
    iframe Hσ Hefs
    iapply He0

/-- **A call every step of which goes to `e0`** (from a state that `P` pins down, `R`) has the
weakest precondition of `e0`, any postcondition: the given weakest precondition of the call only
says that it can step (as `wp_ext_postS`). The file extension's stalls (`stallLoop`,
`World.lean`'s `wp_stallLoop`) are the case: a call that only stalls. -/
theorem wp_ext_stallS {X : GooseExt} [ExtSemantics X] [I : ExtInterp X] [hX : HasExt X]
    (o : String) (v : val) (hv : v.isPanic = false) (P : IProp GF) (R : X.LocalState → Prop)
    (hP : ∀ σ, iprop(P ∗ I.localCtx (extLocalGS X) σ) ⊢ ⌜R σ⌝) (e0 : Expr)
    (h0 : ∀ {tf : GoTypeFns} h σ g e' h' σ' g', R σ →
      ExtSemantics.step (E := X) tf o v h σ g e' h' σ' g' → e' = e0)
    (Φ Ψ : val → IProp GF) (He0 : ⊢ WP e0 @ s; E {{ Φ }}) :
    ⊢ P -∗ (P -∗ WP (ExternalOp X.name o (Val v)) @ s; E {{ Ψ }}) -∗
      WP (ExternalOp X.name o (Val v)) @ s; E {{ Φ }} := by
  have h' : ToVal.toVal (Val := val) (ExternalOp X.name o (Val v)) = none := rfl
  iintro HP Hwp
  iapply wp_unfold.2
  unfold wp.pre
  rw [h']
  dsimp only
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  rcases σ₁ with ⟨σ, c⟩
  icases (goose_bstateInterp_eq σ c ns (obs ++ obs') nt).1 $$ Hσ with ⟨Hσ, Hc, Ht, Hnc⟩
  icases (goose_stateInterp_eq σ ns (obs ++ obs') nt).1 $$ Hσ with
    ⟨Hheap, Hext, Hgs, %Hlctx, Hgext, Hproph⟩
  icases HasExt.localCtx_acc (X := X) _ $$ Hext with ⟨Hl, Hlclose⟩
  icases persistent_entails_right (hP (hX.mem.get σ.1.world)) $$ [HP Hl] with ⟨%hR, HP, Hl⟩
  · iframe
  ihave Hσ : stateInterp (GF := GF) ((σ, c) : BcfgState) ns (obs ++ obs') nt $$
    [Hheap Hl Hlclose Hgs Hgext Hproph Hc Ht Hnc]
  · iapply (goose_bstateInterp_eq σ c ns (obs ++ obs') nt).2
    iframe Hc Ht Hnc
    iapply (goose_stateInterp_eq σ ns (obs ++ obs') nt).2
    ihave Hl := Hlclose $$ Hl
    rw [ExtIn.set_get]
    iframe
    ipureintro; exact Hlctx
  ihave Hwp := Hwp $$ HP
  ihave Hwp := wp_unfold.1 $$ Hwp
  unfold wp.pre
  rw [h']
  dsimp only
  imod Hwp $$ %(σ, c) %ns %obs %obs' %nt Hσ with ⟨%Hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact Hred
  iintro %e₂ %σ₂ %eₜ %Hstep Hcred
  obtain ⟨tf, h, g, h', σ', g', Hst⟩ := extOp_step_inv o v hv Hstep
  have he := h0 _ _ _ _ _ _ _ hR Hst
  subst he
  ihave H := H $$ %_ %σ₂ %eₜ %Hstep Hcred
  iapply step_fupdN_wand $$ H
  iintro H
  imod H with ⟨Hσ, -, Hefs⟩
  imodintro
  iframe Hσ Hefs
  iapply He0

end post

end Perennial

end

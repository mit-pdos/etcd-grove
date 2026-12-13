/- Lean-first (no Rocq counterpart). Proof of `Spec/github_com/anishathalye/porcupine/fillDefaultP.lean`.

`fillDefault.lean`'s proof, for a model whose `Partition` is not `nil` (`isModelP`): the first `if`
is not taken, so the cell keeps `m`'s `Partition` (`KeepP`), and its `partSpec` is `m`'s.
-/
module

public import Spec.github_com.anishathalye.porcupine.fillDefaultP
public import Perennial.Spec.context.Background
public import Perennial.Proof.context.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace porcupine

open Iris Iris.BI Iris.ProofMode github_com.anishathalye.porcupine

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.anishathalye.porcupine.Assumptions]

/-- What `fillDefault` keeps of the model `m` in `m1`, `Partition` included. -/
def KeepP (m m1 : Model) : Prop :=
  m1.Partition' = m.Partition' ∧
  m1.Init' = m.Init' ∧ m1.Step' = m.Step' ∧ m1.StepContext' = m.StepContext' ∧
  m1.Equal' = m.Equal' ∧ m1.Hash' = m.Hash'

/-- The model `fillDefault` returns, from what it keeps of `m` and the spec of its
`StepContext`. -/
theorem filledP_of {σ : Type}
    (S : ModelSpec GF σ) (m m' : Model)
    (hP : m'.Partition' = m.Partition')
    (hI : m'.Init' = m.Init') (hE : m'.Equal' = m.Equal') (hH : m'.Hash' = m.Hash') :
    partSpec S m.Partition' ∗ initSpec S m.Init' ∗
      isEqHash S m ∗ stepCtxSpec S m'.StepContext' ⊢
      isModelFilled S m' ∗ partSpec S m'.Partition' := by
  iintro ⟨#Hpart, #Hinit, #Heh, #Hsc⟩
  unfold isModelFilled isEqHash
  rw [hP, hI, hE, hH]
  isplitl []
  · iframe #
  · iexact Hpart

theorem fillDefault.wp_proofP :
    fillDefault.specP (GF := GF) (hG := hG) :=
  fun σ S m => by
  wp_start as #Hm
  iunfold isModelP at Hm
  icases Hm with ⟨%HpartNN, #Hpart, #Hinit, #Hstep, #Heh⟩
  wp_auto
  wp_if_destruct
  · exact absurd Hif HpartNN
  wp_join (iprop(∃ m1 : Model, model_ptr ↦ m1 ∗ ⌜KeepP m m1⌝) : IProp GF)
    with [model] as ⟨%m1, model, %Hk⟩
  · iexists _; iframe model; ipureintro; simp [KeepP]
  · iexists _; iframe model; ipureintro; simp [KeepP]
  ihave #Heh2 := Heh
  iunfold isEqHash at Heh2
  icases Heh2 with ⟨%HeqNil, -, -⟩
  wp_if_destruct
  · exact absurd (Hk.2.2.2.2.1 ▸ Hif) HeqNil
  wp_join (iprop(∃ m1 : Model, model_ptr ↦ m1 ∗ ⌜KeepP m m1⌝) : IProp GF)
    with [model] as ⟨%m2, model, %Hk2⟩
  · iexists _; iframe model; ipureintro; simp only [KeepP] at *; exact Hk
  · iexists _; iframe model; ipureintro; exact Hk
  wp_join (iprop(∃ m1 : Model, model_ptr ↦ m1 ∗ ⌜KeepP m m1⌝) : IProp GF)
    with [model] as ⟨%m3, model, %Hk3⟩
  · iexists _; iframe model; ipureintro; simp only [KeepP] at *; exact Hk2
  · iexists _; iframe model; ipureintro; exact Hk2
  wp_join (iprop(∃ m1 : Model, model_ptr ↦ m1 ∗ ⌜KeepP m m1⌝) : IProp GF)
    with [model] as ⟨%m4, model, %Hk4⟩
  · iexists _; iframe model; ipureintro; simp only [KeepP] at *; exact Hk3
  · iexists _; iframe model; ipureintro; exact Hk3
  obtain ⟨hP4, hI4, hS4, hSC4, hE4, hH4⟩ := Hk4
  icases Hstep with (⟨%HscNN, #Hsc⟩ | ⟨%HscN2, #Hst⟩)
  · rw [hS4]
    wp_if_destruct
    · -- `Step` nil: a closure over `StepContext`
      rw [hSC4]
      simp only [HscNN, decide_false]
      wp_auto
      simp only [hS4, Hif, _root_.decide_true]
      wp_auto
      wp_apply context.wp_Background
      iapply HΦ
      iapply (filledP_of S m _ ?hP ?hI ?hE ?hH)
      case hP => exact hP4
      case hI => exact hI4
      case hE => exact hE4
      case hH => exact hH4
      simp only
      rw [hSC4]
      iframe #
    · simp only [hS4, Hif, decide_false]
      wp_auto
      simp only [hSC4, HscNN, decide_false]
      wp_auto
      iapply HΦ
      iapply (filledP_of S m _ ?hP ?hI ?hE ?hH)
      case hP => exact hP4
      case hI => exact hI4
      case hE => exact hE4
      case hH => exact hH4
      rw [hSC4]
      iframe #
  · rw [hS4]
    wp_if_destruct
    · exact absurd Hif HscN2.2
    simp only [hS4, Hif, decide_false]
    wp_auto
    simp only [hSC4, HscN2.1, _root_.decide_true]
    wp_pures
    wp_func_lits
    wp_store
    ipersist model
    wp_auto
    iapply HΦ
    iapply (filledP_of S m _ ?hP ?hI ?hE ?hH)
    case hP => exact hP4
    case hI => exact hI4
    case hE => exact hE4
    case hH => exact hH4
    iframe #
    -- the closure `func(ctx, state, input, output) { return model.Step(state, input, output) }`
    simp only
    unfold stepCtxSpec
    iintro %c %cs %k %v %st %i %o
    iintro !> %Φ' ⟨-, %Hk, Hrep, Hio⟩ HΦ'
    ihave #M := model
    iStructNamedPrefix M "M"
    wp_auto
    rw [hS4]
    iunfold stepSpec at Hst
    wp_apply Hst $$ %k %v %st %i %o [$Hrep $Hio] as %ok %v' ⟨Hrep, %Hok, Hpost⟩
    · ipureintro; exact Hk
    iapply HΦ'
    iframe Hrep
    ileft
    iframe
    ipureintro; exact Hok

end proof

end porcupine
end EtcdGrove
end Perennial

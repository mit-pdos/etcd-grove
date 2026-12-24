/-
Proof of `Spec/go_uber_org/zap/Logger__WithOptions.lean` over zap's code (v1.28.0 `logger.go:169-175`):
`clone()` (`logger.go:317-320`, the struct loaded whole from `zap.loggerB`'s persistent field
points-tos and copied), then the range loop over the options, each `apply` moving the clone's
`callerSkip` (`zap.callerSkipOpt`); the clone's other fields are made persistent before the loop, its
`callerSkip` after it.
-/
module

public import Spec.go_uber_org.zap.Logger__WithOptions

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_uber_org.zap.Assumptions]

attribute [-instance] pure_wp_slice_for_range

private theorem w64_succ (j : Nat) : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word

theorem zap.Logger.WithOptions.wp_proof : zap.Logger.WithOptions.spec (GF := GF) (hG := hG) := by
  intro l s os dq
  wp_start as ⟨#Hok, Hs, #Hos⟩
  unfold zapLoggerN zap.loggerB
  icases Hok with ⟨%Hnn, #⟨⟨%co, %mc, #Hcore, #Hcok, %Hmc, #Hwr⟩, #Hdev, ⟨%ac, #Hac⟩, #Hpan, #Hfat, ⟨%nm, #Hname, %Hnm⟩, ⟨%c, #Hclk⟩,
    ⟨%eo, #Heo⟩, ⟨%ast, #Hast⟩, ⟨%k, #Hk⟩⟩⟩
  ihave #Hl : (typedPointsto l (go_uber_org.zap.Logger.mk
      co
      false ac GoInterface.nil GoInterface.nil nm eo ast k
      (interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c)) DFrac.discard : IProp GF) $$ []
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe #
  wp_auto
  -- `log.clone()`
  wp_method_call
  wp_call
  wp_auto
  ihave %HnnC := typedPointsto_not_null _ _ _ $$ clone
  iStructNamedSuffix clone "C"
  ipersist coreC
  ipersist developmentC
  ipersist addCallerC
  ipersist onPanicC
  ipersist onFatalC
  ipersist nameC
  ipersist clockC
  ipersist errorOutputC
  ipersist addStackC
  ihave #HwrC := zap.writerOk_clone _ l clone_ptr eo ast $$ [$Heo $Hast $errorOutputC $addStackC $Hwr]
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "Hs" ∷ s ↦*{dq} os ∗
      "Hcs" ∷ (∃ k' : w64, clone_ptr.[go_uber_org.zap.Logger, go!"callerSkip"] ↦ k') ∗
      "Hopt" ∷ (∃ v : GoInterface, opt_ptr ↦ v) ∗
      "%Hj" ∷ ⌜j ≤ os.length⌝ : IProp GF) $$ [i Hs callerSkipC opt]
  · iexists 0
    iframe
    isplitl [callerSkipC]
    · iexists _; iexact callerSkipC
    isplitl [opt]
    · iexists _; iexact opt
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < os.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z s.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, os[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := go_uber_org.zap.Option.ty) s (sint.Z (W64 (j : Int))) os dq x h0)
      $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    icases Hopt with ⟨%v0, opt⟩
    ihave #Hx := BigSepL.bigSepL_lookup hx $$ Hos
    iunfold zap.callerSkipOpt at Hx
    icases Hx with ⟨%oi, %Hoi, #Happly⟩
    subst Hoi
    icases Hcs with ⟨%k', Hcs⟩
    wp_auto
    wp_apply Happly $$ [Hcs] as Hcs
    · iexact Hcs
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    rw [w64_succ j]
    have hj1 : j + 1 ≤ os.length := hj
    iframe
    isplitl [opt]
    · iexists _; iexact opt
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z s.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    iapply wp_fupd
    wp_auto
    icases Hcs with ⟨%k', Hcs⟩
    ipersist Hcs
    imodintro
    iapply HΦ
    iframe
    isplitr
    · ipureintro; exact HnnC
    imodintro
    iframe #
    ipureintro
    exact ⟨Hmc, Hnm, c, trivial⟩

end proof

end EtcdGrove
end Perennial

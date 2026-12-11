/-
The proof of `Spec/fmt/ErrorfErrsWrap.lean` (herr F16 step 1b, 2026-12-11), from Perennial's `fmt.wp_Errorf` through
`fmt.wp_Errorf_wrap1`: `fmt.ErrorfErrsNot.wp_proof`'s, keeping the `*fmt.wrapError`'s `err` field.
-/
module

public import Spec.fmt.ErrorfErrsWrap
public import Proof.fmt.ErrorfArgs
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [_root_.Perennial.fmt.Assumptions] [_root_.Perennial.errors.Assumptions]

/-- See the spec's file header. -/
theorem fmt.ErrorfErrsWrap.wp_proof :
    fmt.ErrorfErrsWrap.spec (GF := GF) (hG := hG) := by
  intro format args_sl args errs e t hwf hw he ht
  iintro %Φ ⟨#Hpkg, Hsl, #Herrs, #Hn, #Ht⟩ HΦ
  wp_apply (fmt.wp_Errorf_wrap1 format args_sl args errs e hwf hw he) $$ [$Hpkg $Hsl $Herrs]
    as %l ⟨#Hok, #Hc⟩
  have hne : interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l ≠ t := by
    intro h
    cases t with
    | nil => cases h
    | ok tii =>
      exact (ht tii rfl).2 (by cases h; rfl)
  iapply HΦ
  iframe Hok Hc
  isplitl []
  · iapply errTreeNot_wrapError l (GoInterface.ok e) t hne
    iframe Hc Hn
  · iapply errTreeTerm_wrapError l (GoInterface.ok e)
    iframe Hc Ht

end proof

end EtcdGrove
end Perennial

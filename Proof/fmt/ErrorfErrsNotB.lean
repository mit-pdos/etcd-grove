/-
The proof of `Spec/fmt/ErrorfErrsNotB.lean`: as `ErrorfErrsNot.lean`, over `fmt.wp_Errorf_wrap1B`
(`Proof/fmt/ErrorfBytes.lean`, from Perennial's `fmt.wp_Errorf_bytes`).
-/
module

public import Spec.fmt.ErrorfErrsNotB
public import Proof.fmt.ErrorfBytes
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
theorem fmt.ErrorfErrsNotB.wp_proof :
    fmt.ErrorfErrsNotB.spec (GF := GF) (hG := hG) := by
  intro B dqb format args_sl args errs e t hwf hw he ht
  iintro %Φ ⟨#Hpkg, Hsl, Hbs, #Herrs, #Hn, #Ht⟩ HΦ
  wp_apply (fmt.wp_Errorf_wrap1B B dqb format args_sl args errs e hwf hw he) $$ [$Hpkg $Hsl $Hbs $Herrs]
    as %l ⟨Hbs, #Hok, #Hc⟩
  have hne : interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l ≠ t := by
    intro h
    cases t with
    | nil => cases h
    | ok tii =>
      exact (ht tii rfl).2 (by cases h; rfl)
  iapply HΦ
  iframe Hok Hbs
  isplitl []
  · iapply errTreeNot_wrapError l (GoInterface.ok e) t hne
    iframe Hc Hn
  · iapply errTreeTerm_wrapError l (GoInterface.ok e)
    iframe Hc Ht

end proof

end EtcdGrove
end Perennial

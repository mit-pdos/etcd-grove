/-
The proof of `Spec/fmt/ErrorfWraps.lean`, from Perennial's `fmt.wp_Errorf` (`fmt.wp_Errorf_wrap1`): with one `%w`
of the error argument `e`, the result is a `*fmt.wrapError` holding `e`.
-/
module

public import Spec.fmt.ErrorfWraps
public import Proof.fmt.ErrorfArgs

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
theorem fmt.ErrorfWraps.wp_proof :
    fmt.ErrorfWraps.spec (GF := GF) (hG := hG) := by
  intro format args_sl args errs e hwf hw he
  iintro %Φ ⟨#Hpkg, Hsl, #Herrs⟩ HΦ
  wp_apply (fmt.wp_Errorf_wrap1 format args_sl args errs e hwf hw he) $$ [$Hpkg $Hsl $Herrs]
    as %l ⟨#Hok, #Hc⟩
  iapply HΦ
  iframe Hok
  unfold fmt.wrapsTo
  iexists l
  iframe Hc
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial

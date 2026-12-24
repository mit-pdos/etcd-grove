/-
The proof of `Spec/fmt/ErrorfPlainRd.lean`, over `fmt.ErrorfPlain.spec`: the result is an `*errors.errorString`
(`errReadable_errorString`).
-/
module

public import Spec.fmt.ErrorfPlainRd
public import Spec.fmt.ErrorfPlain
public import Proof.fmt.ErrorfArgs
public import Proof.errors.ErrReadable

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
theorem fmt.ErrorfPlainRd.wp_proof (wp_Plain : fmt.ErrorfPlain.spec (GF := GF) (hG := hG)) :
    fmt.ErrorfPlainRd.spec (GF := GF) (hG := hG) := by
  intro format args_sl args errs hwf hnw
  obtain ⟨-, ds, hds, hargs⟩ := hwf
  iintro %Φ ⟨#Hpkg, Hsl, #Herrs⟩ HΦ
  ihave Hargs := fmt.argsOkAt_of_errArgsAt (GF := GF) errs ds args hargs $$ Herrs
  ihave Hok := _root_.Perennial.fmt.argsOk_intro (GF := GF) (mv := fmt.errorfVerbs) hds $$ Hargs
  wp_apply (wp_Plain format args_sl args (DFrac.own 1) hnw) $$ [$Hpkg $Hsl $Hok] as %x ⟨-, %msg, -, -, #HE⟩
  iapply HΦ
  isplitl
  rotate_left
  · iapply errTreeTerm_errorString x
  iapply errReadable_errorString x
  iapply errorString_fmtErrorOk x msg
  iexact HE

end proof

end EtcdGrove
end Perennial

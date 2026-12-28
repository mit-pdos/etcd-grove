/-
`fmt.Errorf` with what a start-up spec says of the error it returns (`Spec/errors/ErrOf.lean`; p2-su-err, 2026-12-24):
`fmt.ErrorfWrap.specErr E Er`, a `%w` of an error `E` holds of; `fmt.Errorf.specErr Er`, a format with no `%w`.
Proved in `Proof/fmt/ErrorfErr.lean` from Perennial's model of `Errorf`.
-/
module

public import Spec.errors.ErrOf
public import Spec.fmt.ErrorfPlain
public import Spec.fmt.ErrorfWrap
public import Spec.fmt.Errorf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- **`fmt.Errorf(pre ++ "%w", inner)`**, `pre` with no `%` and no `#`, `inner` an error `E` holds of: an error `Er` holds of. -/
abbrev fmt.ErrorfWrap.specErr (E Er : GoInterface → IProp GF) : Prop :=
  ∀ (pre : GoString) (args_sl : GoSlice) (inner : GoInterfaceOk),
  (W8 37 : w8) ∉ pre → (W8 35 : w8) ∉ pre →
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* [GoInterface.ok inner] ∗ E (GoInterface.ok inner) }}
    (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #(pre ++ go!"%w"))) (Val #args_sl))
  {{ (err : GoInterfaceOk), RET #(GoInterface.ok err); Er (GoInterface.ok err) }}

/-- **`fmt.Errorf(format, args...)`** of a format with no `%w`: an error `Er` holds of. -/
abbrev fmt.Errorf.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (format : GoString) (args_sl : GoSlice) (xs : List GoInterface) (dq : DFrac),
  (∃ ds, fmt.fmtDirectives format = some ds ∧ ∀ d ∈ ds, d.verb ≠ W8 119) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} xs ∗ fmt.argsOk fmt.errorfVerbs format xs }}
    (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
  {{ (err : GoInterfaceOk), RET #(interface.ok err); args_sl ↦*{dq} xs ∗ Er (GoInterface.ok err) }}

/-- At `errNe`, from the specs of `Errorf` that the callers of the older specs take. -/
theorem fmt.ErrorfWrap.specErr_errNe (h : fmt.ErrorfWrap.spec (GF := GF) (hG := hG)) :
    fmt.ErrorfWrap.specErr fmtErrorOk errNe (GF := GF) (hG := hG) := by
  intro pre args_sl inner hpre _
  iintro %Φ Hpre HΦ
  wp_apply (h pre args_sl inner (DFrac.own 1) hpre) $$ Hpre as %err -
  iapply HΦ
  ipureintro; intro h; cases h

theorem fmt.Errorf.specErr_errNe (h : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    fmt.Errorf.specErr errNe (GF := GF) (hG := hG) := by
  intro format args_sl xs dq _
  iintro %Φ Hpre HΦ
  wp_apply (h format args_sl xs dq) $$ Hpre as %err ⟨Hsl, -⟩
  iapply HΦ
  iframe Hsl
  ipureintro; intro h; cases h

/-- At `fmtErrorOk`, from `Errorf`'s spec. -/
theorem fmt.Errorf.specErr_fmtErrorOk (h : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    fmt.Errorf.specErr fmtErrorOk (GF := GF) (hG := hG) := by
  intro format args_sl xs dq _
  iintro %Φ Hpre HΦ
  wp_apply (h format args_sl xs dq) $$ Hpre as %err ⟨Hsl, #Hes, %hem, -⟩
  iapply HΦ
  iframe Hsl
  iapply fmtErrorOk_of_errorf _ hem $$ Hes

end spec

/-- A literal format has no `%w`. -/
macro "fmt_no_w" : tactic => `(tactic| exact ⟨_, rfl, by decide⟩)

end EtcdGrove
end Perennial

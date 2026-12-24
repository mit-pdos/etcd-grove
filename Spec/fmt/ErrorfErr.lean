/-
`fmt.Errorf` with what a start-up spec says of the error it returns (`Spec/errors/ErrOf.lean`; p2-su-err, 2026-12-24):
`fmt.ErrorfWrap.specErr E Er`, a `%w` of an error `E` holds of; `fmt.Errorf.specErr Er`, a format with no `%w`.
Proved in `Proof/fmt/ErrorfErr.lean` from Perennial's model of `Errorf`.
-/
module

public import Spec.errors.ErrOf
public import Spec.fmt.ErrorfPlain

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

end spec

/-- A literal format has no `%w`. -/
macro "fmt_no_w" : tactic => `(tactic| exact ⟨_, rfl, by decide⟩)

end EtcdGrove
end Perennial

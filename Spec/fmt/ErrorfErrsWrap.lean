/-
`fmt.Errorf(format, args...)` wrapping one error argument (`%w`): `fmt.ErrorfErrsNot.spec`'s call, and its result is
Go's `*fmt.wrapError` of that argument (its `err` field holds it, read-only), so that `errors.Is` on the result can
reach the wrapped error itself (herr F16 step 1b, 2026-12-11: the WAL decoder's `fmt.Errorf("%w: ...",
io.ErrUnexpectedEOF, ...)`, decoder.go:115-116, :150, on which `errors.Is(_, io.ErrUnexpectedEOF)` answers `true`).
Proved from Perennial's `fmt.wp_Errorf` (`Proof/fmt/ErrorfErrsWrap.lean`), as `fmt.ErrorfErrsNot.spec`. Lean-first.
-/
module

public import Spec.fmt.ErrorfErrsNot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev fmt.ErrorfErrsWrap.spec : Prop :=
  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoAny) (errs : List GoInterfaceOk)
    (e : GoInterfaceOk) (t : GoInterface),
  fmt.errArgsWf errs format args → fmt.wrapsErr format args e → e ∈ errs →
  (∀ tii, t = interface.ok tii → _root_.Perennial.errors.IsPointerError tii ∧
    tii.ty ≠ go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗
        ([∗list] e ∈ errs, errOk e) ∗ errTreeNot (GoInterface.ok e) t ∗ errTreeTerm (GoInterface.ok e) }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l);
        errOk ⟨go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty, #l⟩ ∗
        errTreeNot (interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l) t ∗
        errTreeTerm (interface.mkOk (go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty) #l) ∗
        l.[_root_.Perennial.fmt.wrapError, go!"err"] ↦□ GoInterface.ok e }}

end spec

end EtcdGrove
end Perennial

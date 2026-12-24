/-
`fmt.Errorf` of a format without a `w` verb, with `fmt.ErrorfErrs.spec`'s arguments: the error is one a program can
read (`errReadable`: `fmt/errors.go` returns `&errorString{s}` when nothing is wrapped). `fmt.ErrorfErrs.spec` gives
only `errOk`, from which nothing follows of the result's error tree. For a format with one `%w`,
`fmt.ErrorfWraps.spec` and `errReadable_wrapsTo` give the same. Proved in `Proof/fmt/ErrorfPlainRd.lean` over
`fmt.ErrorfPlain.spec`. (p2-su-walerr, 2026-12-24.) Lean-first.
-/
module

public import Spec.fmt.ErrorfErrs
public import Spec.errors.ErrReadable
public import Spec.errors.ErrTree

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
abbrev fmt.ErrorfPlainRd.spec : Prop :=
  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoAny) (errs : List GoInterfaceOk),
  fmt.errArgsWf errs format args →
  (∃ ds, fmt.fmtDirectives format = some ds ∧ ∀ d ∈ ds, d.verb ≠ W8 119) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗ ([∗list] e ∈ errs, errOk e) }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); errReadable (GoInterface.ok err) ∗ errTreeTerm (GoInterface.ok err) }}

end spec

end EtcdGrove
end Perennial

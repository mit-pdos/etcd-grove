/-
`fmt.Errorf(format, args...)` whose arguments are basic values, `[]string`s or `io/fs.FileMode`s: what
`fileutil.CheckDirPermission` (`%q` of the directory, of its mode and of the expected one), `fileutil.RemoveMatchFile` (`%s` of the
directory, `%v` of the names it could not remove) and the deployments' `WellFormed` checks (`%d`, `%q`) pass. It returns a non-`nil` error whose
`Error()` returns a string (`errOk`), of one of three types; the message is not described.

Two premises keep the call where the model of `fmt` is defined (`notes/axiom-review/translated-bodies.md`, F9): the format parses
(`fmt.fmtDirectives`: no `*`, no argument index, no width or precision over 7 digits), and each argument suits its directive
(`fmt.strArgsAt`, `Proof/fmt/StrArgs.lean`). A slice argument's contents are lent (`fmt.bytesOwn`, all at the fraction `dqb`) and given back.
Go only reads them. A `FileMode`'s `String()` is called; it has a proved spec (`Spec/io/fs/FileMode__String.lean`).

Proved in `Proof/fmt/ErrorfStrs.lean` over Perennial's `fmt.wp_Errorf_bytes` (2026-12-23; a trust-boundary axiom before, with neither
premise). (`wal-leaf5`.) Lean-first.
-/
module

public import Spec.fmt.ErrorfErrs
public import Proof.fmt.StrArgs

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

/-- See the file header. (#94 `dyn`, 2026-12-15) The post also pins the error's dynamic type to the
three Go's `Errorf` returns (go1.27.3 `src/fmt/errors.go`): `errors.New(format)` when there is nothing
to format (`:31`, `errors.go:64-65` of `src/errors`: `&errorString{text}`), else `errors.New(s)` with no
`%w` directive (`:46`), a `*wrapError` with one (`:48-50`) and a `*wrapErrors` with several (`:64`).
`doPrintf` records every `%w` directive's argument in `wrappedErrs` whatever the argument
(`src/fmt/print.go:1052`, `:1147`), so a `%w` of one of this spec's non-error arguments still gives a
`*wrapError` (holding a nil `err`): all three are reachable. Each type's `Error` is translated
(`errors.errorString.Error`, `fmt.wrapError.Error`, `fmt.wrapErrors.Error`, pinned by `fmt.Assumptions`
and its `errors` import), so `errOk err`'s `Error()` is a claim about those bodies. -/
abbrev fmt.ErrorfStrs.spec : Prop :=
  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoInterface) (dq dqb : DFrac)
    (B : GoInterface → Option _root_.Perennial.fmt.Lent) (ds : List _root_.Perennial.fmt.Directive),
    _root_.Perennial.fmt.fmtDirectives format = some ds → fmt.strArgsAt B ds args →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} args ∗
        _root_.Perennial.fmt.bytesOwn dqb B args }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); args_sl ↦*{dq} args ∗
        _root_.Perennial.fmt.bytesOwn dqb B args ∗ errOk err ∗
        ⌜err.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty ∨
          err.ty = go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty ∨
          err.ty = go.GoType.PointerType _root_.Perennial.fmt.wrapErrors.ty⌝ }}

end spec

end EtcdGrove
end Perennial

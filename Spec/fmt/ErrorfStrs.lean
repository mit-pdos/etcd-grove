/-
`fmt.Errorf(format, args...)` whose arguments are basic values, `[]string`s or `io/fs.FileMode`s:
what `fileutil.CheckDirPermission` (`%q` of the directory, of its mode and of the expected one) and
`fileutil.CreateDirAll` (`%q` of the directory and of the names it found) pass. Perennial's
`fmt.Errorf.spec` admits only basic arguments (`fmt.ArgsWf`) and arguments whose `Error()`/`String()`
has a spec; a `[]string` is neither (`FileMode.String` has one since 2026-11-18,
`Spec/io/fs/FileMode__String.lean`, which this spec, older, does not use).

Proved in `Proof/fmt/ErrorfStrs.lean` over Perennial's model of `Errorf` (`errors.New(format)`,
the arguments ignored), as `fmt.ErrorfErrs.wp_proof` is. Why the model may be used for these
arguments: it departs from Go only in not formatting them, and Go's formatting of them calls nothing
that could panic or have an effect: a `[]string` under `%q`/`%v` is printed element by element (Go's
`printValue` over the slice, each string quoted; strings have no methods), reading the slice, which the
caller holds a fraction of (given back); a `FileMode` has a `String()` method (`io/fs/fs.go`), which
`fmt` calls under `%q`/`%v`: it writes at most 13 + 1 + 9 = 23 bytes into its own `[32]byte` and returns
`string(buf[:w])`, never panicking and touching nothing else. Go then returns an `*errors.errorString`
(no `%w`), a `*fmt.wrapError` or a `*fmt.wrapErrors` (a `%w` directive, of any argument: the spec), non-nil,
whose `Error()` returns a string (`errOk`), and which of the three it is: all the post says. (`wal-leaf5`.)
Lean-first.
-/
module

public import Spec.fmt.ErrorfErrs
public import Code.io.fs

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

/-- **An argument `fmt` formats without calling anything unsafe** (see the file header): `nil`, a
basic value (`fmt.ArgWf`), an `io/fs.FileMode`, or a `[]string` whose contents the caller holds a
fraction of. -/
def fmt.strArgOk : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => iprop(⌜fmt.ArgWf ii ∨ (ii.ty = _root_.Perennial.io.fs.FileMode.ty ∧ ∃ m : w32, ii.v = #m)⌝ ∨
      ∃ (sl : GoSlice) (q : DFrac) (vs : List GoString),
        ⌜ii.ty = go.GoType.SliceType go.string ∧ ii.v = #sl⌝ ∗ sl ↦*{q} vs)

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
  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoInterface) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} args ∗
        [∗list] a ∈ args, fmt.strArgOk a }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); args_sl ↦*{dq} args ∗
        ([∗list] a ∈ args, fmt.strArgOk a) ∗ errOk err ∗
        ⌜err.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty ∨
          err.ty = go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty ∨
          err.ty = go.GoType.PointerType _root_.Perennial.fmt.wrapErrors.ty⌝ }}

end spec

end EtcdGrove
end Perennial

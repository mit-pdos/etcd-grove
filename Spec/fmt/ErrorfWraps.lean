/-
`fmt.Errorf(format, args...)` wrapping one error argument (`%w`): its result is a `*fmt.wrapError` whose `Unwrap`
returns that argument (`fmt.wrapsTo`), from which a client builds the result's error trees at any targets
(`errTreeNot_wrapsTo`, `errTreeTerm_wrapsTo`) and `errors.Is`'s `true` at the wrapped error itself when it is a
leaf `*errors.errorString` (`errIsYes_wrapsTo`, `Proof/errors/ErrTree.lean`). `fmt.ErrorfErrsNot.spec`'s premises
on the format; its post at one target is a consequence. Go's `*fmt.wrapError` (`fmt/errors.go:46-49`), which
Perennial's `fmt` model returns since fmtmodel (2026-11-20); proved from `fmt.wp_Errorf`
(`Proof/fmt/ErrorfWraps.lean`). F12 (D1), 2026-12-10 (ledger, "the WAL reader's soft-stop hole"): the decoder's
errors answer `errors.Is(_, io.ErrUnexpectedEOF)` by their stop. Lean-first.
-/
module

public import Spec.fmt.ErrorfErrsNot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`errors.Is(e, t)` answers `true`** (persistent). -/
def errIsYes (e t : GoInterface) : IProp GF :=
  iprop(□ {{ (True : IProp GF) }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #e)) (Val #t))
    {{ RET #true; True }})

instance errIsYes_persistent (e t : GoInterface) : Persistent (errIsYes (GF := GF) e t) := by
  unfold errIsYes; infer_instance

/-- **`err` is a `*fmt.wrapError` of `c`** (persistent): its `err` field holds `c` for good. -/
def fmt.wrapsTo (err : GoInterfaceOk) (c : GoInterface) : IProp GF :=
  iprop(∃ l : Loc, ⌜err = ⟨go.GoType.PointerType _root_.Perennial.fmt.wrapError.ty, #l⟩⌝ ∗
    l.[fmt.wrapError, go!"err"] ↦□ c)

instance fmt.wrapsTo_persistent (err : GoInterfaceOk) (c : GoInterface) :
    Persistent (fmt.wrapsTo (GF := GF) err c) := by
  unfold fmt.wrapsTo; infer_instance

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev fmt.ErrorfWraps.spec : Prop :=
  ∀ (format : GoString) (args_sl : GoSlice) (args : List GoAny) (errs : List GoInterfaceOk)
    (e : GoInterfaceOk),
  fmt.errArgsWf errs format args → fmt.wrapsErr format args e → e ∈ errs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗ ([∗list] e ∈ errs, errOk e) }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); errOk err ∗ fmt.wrapsTo err (GoInterface.ok e) }}

end spec

end EtcdGrove
end Perennial

/-
`fmt.Appendln`'s spec, over Perennial's translation of `fmt` (`Appendln`: a printer from the pool,
`doPrintln`, `append(b, p.buf...)`, `p.free()`), whose `doPrintln` is Perennial's Go model of it
(`goose/model/overlay/fmt/print.go`: it calls of each operand what Go's `printArg` calls under
`%v`, and appends unspecified strings). Lean-first (no Rocq counterpart).
-/
module

public import Perennial.Proof.fmt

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
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- **`fmt.Appendln(b, args...)`** prints each operand under `%v` (`fmt.printArgOk R`: Go calls at
most its `Error()` or `String()`, whose spec may need the resource `R` the caller lends, given
back), and returns a slice holding `b`'s bytes followed by some string `s` (the output is not
specified), owning its capacity, as `append` returns it. The operands' slice comes back. -/
abbrev fmt.Appendln.spec : Prop :=
  ∀ (b : GoSlice) (bs : GoString) (args_sl : GoSlice) (xs : List GoInterface) (dq : DFrac)
    (R : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗
      args_sl ↦*{dq} xs ∗ ([∗list] x ∈ xs, _root_.Perennial.fmt.printArgOk R x) ∗ R }}
    (App (App (Val (@! _root_.Perennial.fmt.Appendln)) (Val #b)) (Val #args_sl))
  {{ (b' : GoSlice), RET #b'; ∃ s : GoString,
      b' ↦* (bs ++ s) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ args_sl ↦*{dq} xs ∗ R }}

end spec

end EtcdGrove
end Perennial

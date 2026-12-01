/-
`fmt.Appendf`'s spec, over Perennial's translation of the real `fmt` (`Appendf`: a printer from
the pool, `doPrintf`, `append(b, p.buf...)`, `p.free()`). Lean-first (no Rocq counterpart).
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

/-- **`fmt.Appendf(b, format, args...)`**, for a format made of the pieces `ps` and arguments that
are the `args` (`fmt.isArg`), in the verified subset (`fmt.Fits`, as `fmt.Sprintf`'s): returns a
slice holding `b`'s bytes followed by `s`, with `fmt.Out ps args s` (the pieces' outputs in order),
and owning its capacity, as `append` returns it. The arguments' slice and what `isArg` holds come
back. -/
abbrev fmt.Appendf.spec : Prop :=
  ∀ (b : GoSlice) (bs : GoString) (format : GoString) (ps : List _root_.Perennial.fmt.Piece)
    (args_sl : GoSlice) (xs : List GoInterface) (args : List _root_.Perennial.fmt.Arg) (dq : DFrac),
  format = _root_.Perennial.fmt.encode ps → _root_.Perennial.fmt.Fits ps args →
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗
      args_sl ↦*{dq} xs ∗ [∗list] x;a ∈ xs;args, _root_.Perennial.fmt.isArg x a }}
    (App (App (App (Val (@! _root_.Perennial.fmt.Appendf)) (Val #b)) (Val #format)) (Val #args_sl))
  {{ (b' : GoSlice), RET #b'; ∃ s : GoString, ⌜_root_.Perennial.fmt.Out ps args s⌝ ∗
      b' ↦* (bs ++ s) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ args_sl ↦*{dq} xs ∗
      [∗list] x;a ∈ xs;args, _root_.Perennial.fmt.isArg x a }}

end spec

end EtcdGrove
end Perennial

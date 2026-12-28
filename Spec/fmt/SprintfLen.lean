/-
`fmt.Sprintf` (`fmt/print.go`), with the length of its result bounded. Lean-first (2026-12-28; no Rocq counterpart).
-/
module

public import Perennial.Spec.fmt.Sprintf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open _root_.Perennial.fmt (Piece Arg Fits Out isArg encode)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- **`fmt.Sprintf(format, args...)`**: Perennial's spec, and the result is shorter than the address space (`maxAddr`,
`2^47`), as the printer builds it in memory. What joins several results needs it: `strings.Join` panics on an overlong
output. (`notes/perennial-changes.md`: a general fact, to go to Perennial.) -/
abbrev fmt.SprintfLen.spec : Prop :=
  ∀ (format : GoString) (ps : List Piece) (args_sl : GoSlice) (xs : List GoInterface) (args : List Arg) (dq : DFrac),
    format = encode ps → Fits ps args →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦*{dq} xs ∗
        [∗list] x;a ∈ xs;args, isArg x a }}
      (App (App (Val (@! fmt.Sprintf)) (Val #format)) (Val #args_sl))
    {{ (s : GoString), RET #s; args_sl ↦*{dq} xs ∗ ([∗list] x;a ∈ xs;args, isArg x a) ∗
        ⌜Out ps args s ∧ (s.length : Int) < maxAddr⌝ }}

end spec

end EtcdGrove
end Perennial

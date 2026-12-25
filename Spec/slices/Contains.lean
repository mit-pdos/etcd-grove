/-
`slices.Contains(s, v)` on strings. Lean-first (real start-up, 2026-12-24; no Rocq counterpart); Perennial translates
the function and has no spec of it.
-/
module

public import Perennial.Proof.slices.Base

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
variable [package_sem : _root_.Perennial.slices.Assumptions]
/-- See the file header. -/
abbrev slices.Contains.spec : Prop :=
  ∀ {S : go.GoType} [S ↓u go.SliceType go.string] (s : GoSlice) (dq : DFrac) (xs : List GoString) (v : GoString),
  {{ (s ↦*{dq} xs : IProp GF) }}
    (App (App (Val #(functions _root_.Perennial.slices.Contains [S, go.string])) (Val #s)) (Val #v))
  {{ (b : Bool), RET #b; s ↦*{dq} xs ∗ ⌜b = true ↔ v ∈ xs⌝ }}

end spec

end EtcdGrove
end Perennial

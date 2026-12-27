/-
`slices.Compact(s)` on strings (`slices.go:371`): each run of equal elements is replaced by one of them, in place; the
elements between the new length and the old one are zeroed; the slice returned has the same array and capacity.

**No proof here**: Perennial has the function's name only, and goose refuses its body
(`notes/perennial-changes.md`, "`slices.Compact` is not translated"). A hypothesis of `logutil.mergePaths`' proof.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Perennial.Proof.slices.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `xs` with each run of equal elements replaced by one of them. -/
def slices.compact : List GoString → List GoString
  | [] => []
  | [x] => [x]
  | x :: y :: l => if x = y then slices.compact (y :: l) else x :: slices.compact (y :: l)

example : slices.compact [go!"a", go!"a", go!"b", go!"a", go!"a", go!"a"] = [go!"a", go!"b", go!"a"] := by decide

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.slices.Assumptions]
/-- See the file header. -/
abbrev slices.Compact.spec : Prop :=
  ∀ {S : go.GoType} [S ↓u go.SliceType go.string] (s : GoSlice) (xs : List GoString),
  {{ (s ↦* xs : IProp GF) }}
    (App (Val #(functions _root_.Perennial.slices.Compact [S, go.string])) (Val #s))
  {{ RET #(slice.mk s.ptr (W64 (slices.compact xs).length) s.cap);
      s ↦* (slices.compact xs ++ List.replicate (xs.length - (slices.compact xs).length) go!"") }}

end spec

end EtcdGrove
end Perennial

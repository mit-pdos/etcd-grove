/-
`slices.Equal(s1, s2)` on `[]string` (names-only in Perennial: `Perennial/Code/slices.toml`
translates no `Equal`): the spec says that it returns, without panicking, whether the two slices hold
the same strings, and only reads them. The trust boundary: an axiom, `Proof/slices/Equal.lean`. True
of Go (`slices/slices.go`, go1.27.3): `if len(s1) != len(s2) { return false }; for i := range s1 {
if s1[i] != s2[i] { return false } }; return true`, a read of both slices within their lengths (so no
index panics), comparing the elements with `!=`, which for `string` is byte equality (so a nil and an
empty slice are equal, as two empty lists are). Needed by etcd's `EtcdServer.hasPublishedAttributes`
(etcd-io/etcd#22525, pr-nocrash/etcd-22525), on the applied member's client URLs and the server's.
Lean-first (no Rocq counterpart).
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

/-- See the file header. -/
abbrev slices.Equal.spec : Prop :=
  ∀ (s1 s2 : GoSlice) (dq1 dq2 : DFrac) (l1 l2 : List GoString),
  {{ (s1 ↦*{dq1} l1 ∗ s2 ↦*{dq2} l2 : IProp GF) }}
    (App (App (Val #(functions _root_.Perennial.slices.Equal
        [go.GoType.SliceType go.string, go.string])) (Val #s1)) (Val #s2))
  {{ (b : Bool), RET #b; s1 ↦*{dq1} l1 ∗ s2 ↦*{dq2} l2 ∗ ⌜b = decide (l1 = l2)⌝ }}

end spec

end EtcdGrove
end Perennial

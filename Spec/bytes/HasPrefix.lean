/-
`bytes.HasPrefix(s, prefix)` (go1.27.3 `bytes/bytes.go`: `len(s) >= len(prefix) && Equal(s[:len(prefix)],
prefix)`): whether `prefix` is a prefix of `s`; both slices only read.

Perennial translates `bytes.HasPrefix` names-only (no body), so this spec has no proof yet: it is a callee
hypothesis, with the statement Perennial's proof would have, as `internal.stringslite.HasPrefix.spec` was
until Perennial translated it (`notes/perennial-changes.md`, "`bytes.HasPrefix` without a body"). Its caller
here: the WAL's `UnmarshalSnapDrop` (R3-38, wal.go:1000 at the fork's `fc5c79be4`). Lean-first.
-/
module

public import Perennial.Proof.bytes.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [bytes.Assumptions]

/-- See the file header. -/
abbrev bytes.HasPrefix.spec : Prop :=
  ∀ (s pre : GoSlice) (ds dp : DFrac) (bs ps : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ s ↦*{ds} bs ∗ pre ↦*{dp} ps }}
    (App (App (Val (@! _root_.Perennial.bytes.HasPrefix)) (Val #s)) (Val #pre))
  {{ RET #(decide (ps <+: bs)); s ↦*{ds} bs ∗ pre ↦*{dp} ps }}

end spec

end EtcdGrove
end Perennial

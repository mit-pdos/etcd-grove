/-
`logutil.mergePaths(old)` (`zap.go:80`): the paths sorted, without duplicates, or `/dev/null` alone if it is one of them.
The result is a fresh non-nil slice. Lean-first (real start-up, 2026-12-24).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- `ys` are the paths `xs` merged: `/dev/null` alone if it is one of them, else `xs`'s paths, each once, in order. -/
def logutil.mergedPaths (xs ys : List GoString) : Prop :=
  if go!"/dev/null" ∈ xs then ys = [go!"/dev/null"] else (∀ p, p ∈ ys ↔ p ∈ xs) ∧ ys.Pairwise go.GoStringLt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev logutil.mergePaths.spec : Prop :=
  ∀ (old : GoSlice) (dq : DFrac) (xs : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗ old ↦*{dq} xs }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.mergePaths)) (Val #old))
  {{ (s : GoSlice) (ys : List GoString), RET #s;
      old ↦*{dq} xs ∗ s ↦* ys ∗ ⌜s ≠ slice.nil ∧ logutil.mergedPaths xs ys⌝ }}

end spec

end EtcdGrove
end Perennial

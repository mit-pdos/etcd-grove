/-
`semver.Version.Equal`: translated with its body since 2026-12-02 (bootstrap restart S4-A, for schema's
`newPlan`), proved over `Compare`'s spec (recover-proof, 2026-12-03, for etcdserver/version's
`isValidDowngrade`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.Masterminds.semver.v3.Version__LessThan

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

/-- `v.Equal(o)` of the versions `v` and `o` point to, at any fractions, kept, returns whether they
compare equal (`semver.compare x y = 0`) when they are distinct pointers (`version.go`: `true` at once
if `v == o`, `false` if one is nil, else `v.Compare(o) == 0`; the points-tos exclude nil). -/
abbrev semver.Version.Equal.spec : Prop :=
  ∀ (v o : Loc) (dv dw : DFrac) (x y : github_com.Masterminds.semver.v3.Version),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 ∗ v ↦{dv} x ∗ o ↦{dw} y }}
    (App (Val (v @!! go.GoType.PointerType github_com.Masterminds.semver.v3.Version.ty @!! go!"Equal")) (Val #o))
  {{ (b : Bool), RET #b; ⌜v ≠ o → b = decide (semver.compare x y = W64 0)⌝ ∗ v ↦{dv} x ∗ o ↦{dw} y }}

end spec

end EtcdGrove
end Perennial

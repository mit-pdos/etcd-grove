/-
`semver.containsOnly` (`version.go:733-737`). Lean-first.
-/
module

public import Proof.github_com.Masterminds.semver.v3.PkgInit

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
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

/-- `containsOnly(s, comp)`, for an ASCII `comp` of a length a Go string has (its callers' `num` and `allowed`): whether every byte of `s`
is one of `comp`'s. -/
abbrev semver.containsOnly.spec : Prop :=
  ∀ (s comp : GoString), (∀ b ∈ comp, uint.Z b < 0x80) → comp.length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
    (App (App (Val (@! github_com.Masterminds.semver.v3.containsOnly)) (Val #s)) (Val #comp))
  {{ RET #(decide (∀ b ∈ s, b ∈ comp)); True }}

end spec

end EtcdGrove
end Perennial

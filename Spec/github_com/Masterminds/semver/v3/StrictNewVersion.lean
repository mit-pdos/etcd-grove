/-
`semver.StrictNewVersion`: the trust boundary (as `NewVersion`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.Masterminds.semver.v3.PkgInit
public import Proof.github_com.Masterminds.semver.v3.ParseStrict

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

/-- `semver.StrictNewVersion(s)`: if `s` parses strictly (`semver.parseStrict s = some x`), a fresh version, not
nil, read-only, holding `x`, and a nil error; else `nil` and a non-nil error. -/
abbrev semver.StrictNewVersion.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
    (App (Val (@! github_com.Masterminds.semver.v3.StrictNewVersion)) (Val #s))
  {{ (v : Loc) (err : GoInterface), RET (PairV #v #err);
      (⌜v ≠ null ∧ err = GoInterface.nil⌝ ∗
        ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜semver.parseStrict s = some x⌝) ∨
      ⌜semver.parseStrict s = none ∧ v = null ∧ err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial

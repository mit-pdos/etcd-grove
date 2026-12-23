/-
The trust boundary: `semver.StrictNewVersion` (#102 item 11, 2026-12-22), as `NewVersion.lean`: the table entry is
pinned by the package's `Assumptions` to an `opaque` body (`TrustedCode/`, goose `trusted`), the axiom is
`semver.StrictNewVersion.implOk`, of that body, and `semver.StrictNewVersion.wp_proof` is a theorem from it.
-/
module

public import Spec.github_com.Masterminds.semver.v3.StrictNewVersion

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `semver.StrictNewVersion.spec` of a body `impl` in place of the table entry. -/
abbrev semver.StrictNewVersion.implSpec (impl : val) : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
    (App (Val impl) (Val #s))
  {{ (v : Loc) (err : GoInterface), RET (PairV #v #err);
      (⌜v ≠ null ∧ err = GoInterface.nil⌝ ∗
        ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜semver.parseStrict s = some x⌝) ∨
      ⌜semver.parseStrict s = none ∧ v = null ∧ err ≠ GoInterface.nil⌝ }}

include sem in
/-- **Trust boundary**: `StrictNewVersion(s)` (semver v3.5.0's `version.go:98-170`) returns `nil` and an error
(`ErrEmptyString`, `ErrVersionTooLong`, `ErrInvalidSemVer`, `ErrInvalidCharacters`, `ErrSegmentStartsZero`, the
metadata's or the prerelease's, or `strconv.ParseUint`'s), or a fresh `&Version{...}` and `nil`; it does not panic
(`parts` has three elements past `:112`, and each `extra` two, its separator being in the string split). Which, and
the version, is `semver.parseStrict s` (`ParseStrict.lean`, checked against the real function by
`examples/axiomcx/semverparse`). -/
axiom semver.StrictNewVersion.implOk [github_com.Masterminds.semver.v3.Assumptions] :
  semver.StrictNewVersion.implSpec (GF := GF) (hG := hG) github_com.Masterminds.semver.v3.StrictNewVersion.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

/-- `semver.StrictNewVersion.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem semver.StrictNewVersion.wp_proof : semver.StrictNewVersion.spec (GF := GF) (hG := hG) := by
  unfold semver.StrictNewVersion.spec
  simp only [func_unfold]
  exact semver.StrictNewVersion.implOk

end link

end EtcdGrove
end Perennial

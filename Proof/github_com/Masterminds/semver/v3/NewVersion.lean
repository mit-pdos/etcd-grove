/-
The trust boundary: `semver.NewVersion` (`github.com/Masterminds/semver/v3`'s parser, a regular
expression over `regexp`, is untranslated). Since 2026-11-22 (prove-ps2-client) in place of the
axioms of `MustParse` and `version.Cluster`, both proved over it.

(etcd-grove#94 batch S, 2026-12-16) The table entry is pinned by the package's `Assumptions` to an `opaque` body
(`TrustedCode/`, goose `trusted`): the axiom is `semver.NewVersion.implOk`, of that body, and
`semver.NewVersion.wp_proof` is a theorem from it. No witness: the post is functional (`semver.parse s`), so a
model is a GooseLang implementation of `semver.parse` (the expression, `ParseUint`, `validatePrerelease`): **witness
needs a GooseLang model of `semver.parse`** (`notes/axiom-review/pinS-misc.md`).
-/
module

public import Spec.github_com.Masterminds.semver.v3.NewVersion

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

/-- `semver.NewVersion.spec` (`Spec/github_com/Masterminds/semver/v3/NewVersion.lean`) of a body `impl` in place of
the table entry. -/
abbrev semver.NewVersion.implSpec (impl : val) : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
    (App (Val impl) (Val #s))
  {{ (v : Loc) (err : GoInterface), RET (PairV #v #err);
      (⌜v ≠ null ∧ err = GoInterface.nil⌝ ∗
        ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜semver.parse s = some x⌝) ∨
      ⌜semver.parse s = none ∧ err ≠ GoInterface.nil⌝ }}

include sem in
/-- **Trust boundary**: `NewVersion(s)` (semver v3.5.0's `version.go:176`) returns `nil` and
`ErrVersionTooLong` past `MaxVersionLen`; else (`CoerceNewVersion`, true by default) the result of
`coerceNewVersion` (`version.go:249`), or of `StrictNewVersion`: on a match of its regular expression a fresh
`&Version{...}` and `nil`, else `nil` and a non-nil error (`ErrInvalidSemVer`, or a
`fmt.Errorf` of a number that does not parse); it does not panic. The version is `semver.parse s`
(`Parse.lean`, the model of `coerceNewVersion`, checked against the real `NewVersion` by
`examples/axiomcx/semverparse`; B7, 2026-12-04, `notes/axiom-review/semver-parse.md`), the error
exactly when `semver.parse s = none`. Holds while nothing writes `CoerceNewVersion` (a goose
`[[skip]]`: no translated code can).

(etcd-grove#94 batch S, 2026-12-16) Stated of the `opaque` body `github_com.Masterminds.semver.v3.NewVersion.impl`
(`TrustedCode/`, goose `trusted`), to which the package's `Assumptions` pin the table entry; until then the axiom
`semver.NewVersion.wp_proof` over the entry itself, which an instance could bind to another body.

(#102, 2026-12-23) No witness: the post names the exact version `semver.parse s`, so one needs `semver.parse` (a regular
expression, number parsing, prerelease rules) written as a GooseLang program. (A body that loops forever satisfies the statement, which shows only that it is consistent; it is not counted as a witness.) -/
axiom semver.NewVersion.implOk [github_com.Masterminds.semver.v3.Assumptions] :
  semver.NewVersion.implSpec (GF := GF) (hG := hG) github_com.Masterminds.semver.v3.NewVersion.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

/-- `semver.NewVersion.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem semver.NewVersion.wp_proof : semver.NewVersion.spec (GF := GF) (hG := hG) := by
  unfold semver.NewVersion.spec
  simp only [func_unfold]
  exact semver.NewVersion.implOk

end link

end EtcdGrove
end Perennial

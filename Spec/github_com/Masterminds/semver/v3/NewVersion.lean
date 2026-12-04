/-
`semver.NewVersion`: the trust boundary (`github.com/Masterminds/semver/v3`'s parser, a regular
expression, is untranslated). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.Masterminds.semver.v3.PkgInit
public import Proof.github_com.Masterminds.semver.v3.Parse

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

/-- `semver.NewVersion(s)`: if `s` parses (`semver.parse s = some x`), a fresh version, not nil,
read-only (nothing else holds it), holding `x` (`semver.parse`, `Parse.lean`: the regular expression,
`ParseUint` and `validatePrerelease` at `CoerceNewVersion`'s default, which no translated code can
change, with `s` as `original`), and a nil error; else (`semver.parse s = none`) a non-nil error
(`ErrVersionTooLong`, `ErrInvalidSemVer`, or a `fmt.Errorf` of a bad number). Since 2026-11-22
(prove-ps2-client) the trust boundary in place of `MustParse` (its body: `NewVersion`, then
`panic(err)` on an error) and `version.Cluster`. (B7, 2026-12-04, `notes/axiom-review/semver-parse.md`:
until then the version only `apply.semverIs v s`, an opaque core, and success the opaque
`apply.semverValid s`.) -/
abbrev semver.NewVersion.spec : Prop :=
  ∀ (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
    (App (Val (@! github_com.Masterminds.semver.v3.NewVersion)) (Val #s))
  {{ (v : Loc) (err : GoInterface), RET (PairV #v #err);
      (⌜v ≠ null ∧ err = GoInterface.nil⌝ ∗
        ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜semver.parse s = some x⌝) ∨
      ⌜semver.parse s = none ∧ err ≠ GoInterface.nil⌝ }}

end spec

end EtcdGrove
end Perennial

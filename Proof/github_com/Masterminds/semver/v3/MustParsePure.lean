/-
**`semver.MustParse`'s pure outcome** (2026-10-24, the merge of the rafthttp work into `lean`):
since D22 (2026-10-23) its spec also gives the version (since B7, 2026-12-04, `semver.parse s = some x`);
whether it parses is `apply.semverValid s` (`semverValid_iff_parse`); the stream reader's and the
handlers' proofs need only whether it parsed (`MustParse.pure`), and the version's read-only
points-to (`MustParse.ver`, 2026-11-20: `Version`'s methods read it). Lean-first.
-/
module

public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.Masterminds.semver.v3.Assumptions]

/-- `semver.MustParse(s)`: a version, not nil, if `s` parses, else a panic. -/
theorem semver.MustParse.pure (hMP : semver.MustParse.spec (GF := GF) (hG := hG)) (s : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
      (App (Val (@! github_com.Masterminds.semver.v3.MustParse)) (Val #s))
    {{ (r : val), RET r;
        ⌜(apply.semverValid s ∧ ∃ v : Loc, r = #v ∧ v ≠ null) ∨
          (¬ apply.semverValid s ∧ ∃ p : val, r = PanicV p)⌝ }} := by
  iintro %Φ #Hp HΦ
  wp_apply hMP s as %r Hr
  icases Hr with (⟨%v, %x, %Hrv, -, %Hp⟩ | %Hn)
  · iapply HΦ; ipureintro
    exact Or.inl ⟨apply.semverValid_of_parse Hp, v, Hrv⟩
  · iapply HΦ; ipureintro
    exact Or.inr ⟨apply.not_semverValid_of_parse Hn.1, Hn.2⟩

/-- `semver.MustParse(s)`: a version, not nil, read-only, if `s` parses, else a panic. -/
theorem semver.MustParse.ver (hMP : semver.MustParse.spec (GF := GF) (hG := hG)) (s : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
      (App (Val (@! github_com.Masterminds.semver.v3.MustParse)) (Val #s))
    {{ (r : val), RET r;
        (∃ (v : Loc) (x : github_com.Masterminds.semver.v3.Version),
          ⌜apply.semverValid s ∧ r = #v ∧ v ≠ null⌝ ∗ v ↦□ x) ∨
        ⌜¬ apply.semverValid s ∧ ∃ p : val, r = PanicV p⌝ }} := by
  iintro %Φ #Hp HΦ
  wp_apply hMP s as %r Hr
  icases Hr with (⟨%v, %x, %Hrv, #Hx, %Hp⟩ | %Hn)
  · iapply HΦ; ileft; iexists v, x; iframe Hx; ipureintro
    exact ⟨apply.semverValid_of_parse Hp, Hrv⟩
  · iapply HΦ; iright; ipureintro
    exact ⟨apply.not_semverValid_of_parse Hn.1, Hn.2⟩

/-- `semver.MustParse(s)` of a string that parses: a version, not nil, read-only. -/
theorem semver.MustParse.valid (hMP : semver.MustParse.spec (GF := GF) (hG := hG)) (s : GoString)
    (hs : apply.semverValid s) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 }}
      (App (Val (@! github_com.Masterminds.semver.v3.MustParse)) (Val #s))
    {{ (v : Loc) (x : github_com.Masterminds.semver.v3.Version), RET #v; ⌜v ≠ null⌝ ∗ v ↦□ x }} := by
  iintro %Φ #Hp HΦ
  wp_apply hMP s as %r Hr
  icases Hr with (⟨%v, %x, %Hrv, #Hx, -⟩ | %Hn)
  · obtain ⟨rfl, hnn⟩ := Hrv
    iapply HΦ; iframe Hx; ipureintro; exact hnn
  · exact absurd hs (apply.not_semverValid_of_parse Hn.1)

end proof

end EtcdGrove
end Perennial

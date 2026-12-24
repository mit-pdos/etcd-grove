/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/newPlan.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.fmt.ErrorfErr
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.newPlan
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.trimToMinor
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.schemaChangesForVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.newMigrationStep
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.Version__Equal
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.fmt.Errorf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- `schema.newPlan.wp_proof` for any predicate of the error (p2-su-err). -/
theorem schema.newPlan.wp_proofErr (Er : GoInterface → IProp GF)
    (hTrim : schema.trimToMinor.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hEq : semver.Version.Equal.spec (GF := GF) (hG := hG))
    (hSCV : schema.schemaChangesForVersion.specErr Er (GF := GF) (hG := hG))
    (hNMS : schema.newMigrationStep.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hZStr : zap.String.spec (GF := GF) (hG := hG))
    (hZErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.specErr Er (GF := GF) (hG := hG)) :
    schema.newPlan.specErr Er (GF := GF) (hG := hG) := by
  intro lg current target
  wp_start as #Hlg
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply hTrim as %c1 -
  (try wp_auto)
  wp_apply hTrim as %t1 -
  (try wp_auto)
  wp_apply hMaj
  (try wp_auto)
  wp_apply hMaj
  (try wp_auto)
  wp_if_destruct
  · -- the same major: the loop
    ihave Hinv : (∃ (cur : github_com.Masterminds.semver.v3.Version) (pl : GoSlice) (l : List migrationStep)
        (e : GoInterface),
        "current" ∷ current_ptr ↦ cur ∗ "target" ∷ target_ptr ↦ t1 ∗ "plan" ∷ plan_ptr ↦ pl ∗
        "Hpl" ∷ pl ↦* l ∗ "Hcap" ∷ ownSliceCap migrationStep pl (DFrac.own 1) ∗ "err" ∷ err_ptr ↦ e ∗
        "HΦ" ∷ (∀ (p : GoSlice) (err : GoInterface), errOrNil Er err -∗ Φ (PairV #p #err)) : IProp GF) $$ [current target plan err HΦ]
    · iexists c1, slice.nil, [], GoInterface.nil
      iframe
      isplitr
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_for Hinv
    wp_apply hEq $$ [$current $target] as %b ⟨-, current, target⟩
    (try wp_auto)
    cases b
    · simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
      wp_auto
      wp_apply hMin
      (try wp_auto)
      wp_apply hMin
      (try wp_auto)
      wp_apply hSCV as %chs %e2 ⟨Hchs, He2⟩
      (try wp_auto)
      cases e2 with
      | ok e2 =>
        (try wp_auto)
        iapply wp_for_post_return
        (try wp_auto)
        iapply HΦ; iexact He2
      | nil =>
        (try wp_auto)
        wp_apply hNMS $$ [$Hchs] as %st -
        (try wp_auto)
        wp_apply wp_slice_literal (V := migrationStep)
        isplitr
        · ipureintro; rfl
        iintro %lit ⟨Hlit, -⟩
        wp_apply wp_slice_append $$ [$Hpl $Hcap $Hlit] as %pl' ⟨Hpl, Hcap, -⟩
        (try wp_auto)
        iapply wp_for_post_do
        (try wp_auto)
        iexists st.target', pl', l ++ [st], e
        iframe
    · simp only [Bool.not_true]
      simp
      rw [if_neg false_neq_true]
      (try wp_auto)
      iapply HΦ; iapply errOrNil_nil
  · -- different majors: logged, and an error
    wp_apply hStr
    (try wp_auto)
    wp_apply hZStr as %f1 -
    wp_apply hStr
    (try wp_auto)
    wp_apply hZStr as %f2 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
    isplitr
    · ipureintro; rfl
    iintro %fs ⟨Hfs, -⟩
    (try wp_auto)
    wp_apply hZErr $$ []
    · iframe #
    (try wp_auto)
    wp_apply hErrorf _ _ _ DFrac.discard (by fmt_no_w) $$ [] as %e ⟨-, He⟩
    · iframe #
      isplitl
      · iapply ownSlice_nil
      fmt_args_ok
    (try wp_auto)
    iapply HΦ; iapply errOrNil_of; iexact He

theorem schema.newPlan.wp_proof
    (hTrim : schema.trimToMinor.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hEq : semver.Version.Equal.spec (GF := GF) (hG := hG))
    (hSCV : schema.schemaChangesForVersion.spec (GF := GF) (hG := hG))
    (hNMS : schema.newMigrationStep.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hZStr : zap.String.spec (GF := GF) (hG := hG))
    (hZErr : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    schema.newPlan.spec (GF := GF) (hG := hG) := by
  intro lg current target
  iintro %Φ Hpre HΦ
  wp_apply (schema.newPlan.wp_proofErr errNe hTrim hMaj hMin hEq (schema.schemaChangesForVersion.specErr_errNe hSCV) hNMS hStr
    hZStr hZErr (fmt.Errorf.specErr_errNe hErrorf) lg current target) $$ Hpre as %p %err -
  iapply HΦ
  itrivial


end proof

end EtcdGrove
end Perennial

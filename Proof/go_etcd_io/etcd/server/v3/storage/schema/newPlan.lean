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

/-- Two owned `uint64` cells are at different addresses. -/
private theorem schema.w64_ne (l : Loc) (v w : w64) :
    (l ↦ v ∗ l ↦ w : IProp GF) ⊢ False := by
  iintro ⟨H1, H2⟩
  ihave H1 := typedPointsto_split $$ H1
  ihave H2 := typedPointsto_split $$ H2
  simp only [TypedPointsto.typedPointstoDef] at *
  have h8 : ∀ n : Nat, ∃ b bs, natBytes 8 n = b :: bs := fun n => ⟨_, _, rfl⟩
  obtain ⟨b1, bs1, e1⟩ := h8 (BitVec.toNat v)
  obtain ⟨b2, bs2, e2⟩ := h8 (BitVec.toNat w)
  rw [e1, e2]
  iunfold bytesPointsto at H1 H2
  icases H1 with ⟨H1, -⟩
  icases H2 with ⟨H2, -⟩
  iunfold heapPointsto at H1 H2
  icases H1 with ⟨-, H1⟩
  icases H2 with ⟨-, H2⟩
  icombine H1 H2 gives %Hv
  obtain ⟨Hv, -⟩ := Hv
  have h1 := DFrac.valid_own_op Hv
  exact absurd h1 (by simp)

/-- Two owned versions are at different addresses. -/
private theorem schema.ptr_ne (p q : Loc) (x y : github_com.Masterminds.semver.v3.Version) :
    (p ↦ x ∗ q ↦ y : IProp GF) ⊢ ⌜p ≠ q⌝ := by
  by_cases h : p = q
  · subst h
    iintro ⟨H1, H2⟩
    iexfalso
    iStructNamed H1
    iStructNamedSuffix H2 "'"
    iapply schema.w64_ne _ x.major' y.major'
    isplitl [major]
    · iexact major
    · iexact major'
  · iintro -; ipureintro; exact h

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
  wp_apply hTrim as %c1 ⟨%oc, %hc1⟩
  (try wp_auto)
  wp_apply hTrim as %t1 ⟨%ot, %ht1⟩
  (try wp_auto)
  wp_apply hMaj
  (try wp_auto)
  wp_apply hMaj
  (try wp_auto)
  wp_if_destruct
  · -- the same major: the loop
    have hmaj : current.major' = target.major' := by first | assumption | (simp_all; done)
    ihave Hinv : (∃ (cur : github_com.Masterminds.semver.v3.Version) (pl : GoSlice) (l : List migrationStep)
        (e : GoInterface),
        "current" ∷ current_ptr ↦ cur ∗ "target" ∷ target_ptr ↦ t1 ∗ "plan" ∷ plan_ptr ↦ pl ∗
        "%Hcur" ∷ ⌜cur.major' = target.major' ∧ (cur.minor' = current.minor' ∨
          (uint.Z target.minor' < uint.Z current.minor' → scKey current ∧ 5 ≤ uint.Z cur.minor'))⌝ ∗
        "#Hsts" ∷ (□ ∀ st, ⌜st ∈ l⌝ -∗ schema.migStepOk st) ∗
        "Hpl" ∷ pl ↦* l ∗ "Hcap" ∷ ownSliceCap migrationStep pl (DFrac.own 1) ∗ "err" ∷ err_ptr ↦ e ∗
        "HΦ" ∷ (∀ (p : GoSlice) (err : GoInterface), ((∃ sts : List migrationStep, p ↦*□ sts ∗
          □ ∀ st, ⌜st ∈ sts⌝ -∗ schema.migStepOk st) ∗
          errOrNil Er err ∗ ⌜err = GoInterface.nil → schema.planAccepts current target⌝) -∗ Φ (PairV #p #err)) : IProp GF) $$ [current target plan err HΦ]
    · iexists c1, slice.nil, [], GoInterface.nil
      iframe
      isplitr
      · ipureintro; subst hc1; exact ⟨hmaj, Or.inl rfl⟩
      isplitl []
      · iintro !> %st %h; exfalso; simp at h
      isplitl []
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_for Hinv
    ihave %hne : ⌜current_ptr ≠ target_ptr⌝ $$ [current target]
    · iapply schema.ptr_ne $$ [$current $target]
    wp_apply hEq $$ [$current $target] as %b ⟨%hb, current, target⟩
    have hb := hb hne
    (try wp_auto)
    cases b
    · simp only [Bool.not_false, _root_.decide_true, ↓reduceIte]
      wp_auto
      wp_apply hMin
      (try wp_auto)
      wp_apply hMin
      (try wp_auto)
      wp_apply hSCV as %chs %e2 ⟨Hchs, He2, %hkey⟩
      (try wp_auto)
      cases e2 with
      | ok e2 =>
        ipersist Hpl
        (try wp_auto)
        iapply wp_for_post_return
        (try wp_auto)
        iapply HΦ
        iframe He2
        isplitl []
        · iexists l; iframe Hpl Hsts
        · ipureintro; intro h; cases h
      | nil =>
        (try wp_auto)
        wp_apply hNMS $$ [$Hchs] as %st ⟨#Hst, %ost, %htgt⟩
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
        isplitr
        · ipureintro
          rw [htgt]
          have hk := hkey rfl
          refine ⟨Hcur.1, Or.inr fun hlt => ?_⟩
          have hT : t1.minor' = target.minor' := by rw [ht1]
          by_cases hup : uint.Z cur.minor' < uint.Z t1.minor'
          · rcases Hcur.2 with hm | hp
            · exfalso; rw [hm, hT] at hup; omega
            · obtain ⟨h1, h2⟩ := hp hlt
              refine ⟨h1, ?_⟩
              simp only [_root_.decide_eq_true hup, ↓reduceIte]
              word
          · have hnu : decide (uint.Z cur.minor' < uint.Z t1.minor') = false := decide_eq_false hup
            simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hk ⊢
            unfold scKey at hk ⊢
            simp only at hk
            refine ⟨?_, by obtain ⟨-, h6, -⟩ := hk; word⟩
            rcases Hcur.2 with hm | hp
            · rw [hmaj, ← Hcur.1, ← hm]; exact hk
            · exact (hp hlt).1
        · iintro !> %st' %h
          rcases List.mem_append.1 h with h | h
          · iapply Hsts $$ %st' %h
          · obtain rfl := List.mem_singleton.1 h
            iexact Hst
    · simp only [Bool.not_true]
      simp
      rw [if_neg false_neq_true]
      ipersist Hpl
      (try wp_auto)
      have hm : cur.minor' = target.minor' := by
        have := semver.minor_of_compare (of_decide_eq_true hb.symm)
        rw [this, ht1]
      iapply HΦ
      isplitl []
      · iexists l; iframe Hpl Hsts
      isplitl []
      · iapply errOrNil_nil
      · ipureintro; intro _
        rcases Hcur.2 with h | h
        · exact ⟨hmaj, fun hlt => by rw [← h, hm] at hlt; omega⟩
        · exact ⟨hmaj, fun hlt => by rw [← hm]; exact h hlt⟩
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
    iapply HΦ
    isplitl []
    · iexists []
      isplitl []
      · iapply ownSlice_nil
      · iintro !> %st %h; exfalso; simp at h
    isplitl [He]
    · iapply errOrNil_of; iexact He
    · ipureintro; intro h; cases h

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
  exact schema.newPlan.wp_proofErr fmtErrorOk hTrim hMaj hMin hEq hSCV hNMS hStr hZStr hZErr (fmt.Errorf.specErr_fmtErrorOk hErrorf)

end proof

end EtcdGrove
end Perennial

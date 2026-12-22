/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/UnsafeMigrate.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeMigrate
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeDetectSchemaVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.newPlan
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.migrationPlan__unsafeExecute
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan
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

theorem schema.UnsafeMigrate.wp_proof
    (hUD : schema.UnsafeDetectSchemaVersion.spec (GF := GF) (hG := hG))
    (hPlan : schema.newPlan.spec (GF := GF) (hG := hG))
    (hLT : semver.Version.LessThan.spec (GF := GF) (hG := hG))
    (hEx : schema.migrationPlan.unsafeExecute.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    schema.UnsafeMigrate.spec (GF := GF) (hG := hG) := by
  intro lg tx w target SV Tok hle
  wp_start as ⟨#Hlg, #Hrd, #Hsv, #Hp, #Hd, HT⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  -- the reads over a ghost view of the last value read (`InvCindexAny.lean`)
  imod metaAnyView_alloc (GF := GF) ⊤ with ⟨%γ, #Hinv, Hg⟩
  ihave #Hrd' := metaReaderAny_view tx γ Tok $$ Hinv Hrd
  ihave #Ho := metaAnyView_open γ $$ Hinv
  ihave #Hsv' : □ schema.svRangeSpecIn tx SV iprop(Tok ∗ ∃ m : MetaCI, metaAnyView γ m) $$ []
  · iintro !>
    iapply schema.svRangeSpecIn_frame $$ Hsv
  wp_apply (hUD lg tx (⊤ \ ↑metaAnyN) (metaAnyView γ) SV iprop(Tok ∗ ∃ m : MetaCI, metaAnyView γ m))
    $$ [HT Hg] as %cur %err ⟨⟨HT, -⟩, #He, %hdet⟩
  · iframe HT Hg; iframe #
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply hErrorf _ _ _ _ $$ [$Hfmt $Hsl] as %e' -
    · fmt_args_intro
      isplitl []
      · iapply fmt.argOkAt_of_fmtErrorOkOrNil
        isplitr
        · ipureintro; decide
        · iexact He
      · itrivial
    (try wp_auto)
    iapply HΦ; iexact HT
  | nil =>
  (try wp_auto)
  iclear He
  wp_apply (hPlan lg cur target) $$ [] as %p %err ⟨⟨%sts, #Hps, #Hsts⟩, #He, %hacc⟩
  · iframe #
  (try wp_auto)
  cases err with
  | ok e =>
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply hErrorf _ _ _ _ $$ [$Hfmt $Hsl] as %e' -
    · fmt_args_intro
      isplitl []
      · iapply fmt.argOkAt_of_fmtErrorOkOrNil
        isplitr
        · ipureintro; decide
        · iexact He
      · itrivial
    (try wp_auto)
    iapply HΦ; iexact HT
  | nil =>
  (try wp_auto)
  wp_apply hLT $$ [$target $current] as ⟨target, current⟩
  -- the plan is accepted, so what was detected is not above the target: no downgrade, `MinimalEtcdVersion` not called
  rw [decide_eq_false (hle cur (hdet rfl) (hacc rfl))]
  (try wp_auto)
  wp_method_call
  wp_call
  (try wp_auto)
  wp_apply (hEx lg tx p sts SV Tok) $$ [$HT] as HT
  · iframe #
  (try wp_auto)
  iapply HΦ; iexact HT

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/UnsafeDetectSchemaVersion.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeDetectSchemaVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadConsistentIndex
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

theorem schema.UnsafeDetectSchemaVersion.wp_proof
    (hRSV : schema.UnsafeReadStorageVersion.spec (GF := GF) (hG := hG))
    (hRCI : schema.UnsafeReadConsistentIndex.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    schema.UnsafeDetectSchemaVersion.spec (GF := GF) (hG := hG) := by
  intro lg r E View SV Tok
  wp_start as ⟨#Hsv, #Hrd, #Ho, HT⟩
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
      (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨-, -, -, -, ⟨%v5, #Hv5⟩, -⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply hRSV $$ [$HT] as %vp ⟨HT, Hvp⟩
  · iexact Hsv
  icases Hvp with (%Hn | ⟨%x, #Hx, %hx⟩)
  · subst Hn
    (try wp_auto)
    wp_apply_core (hRCI r E View (fun _ => iprop(True)) Tok) $$ [HT] [-]
    · iframe Hpkg Hrd HT
    iapply readCIAU_A
    iapply readCIAU_of_open $$ Ho
    iintro %m HT
    (try wp_auto)
    wp_if_destruct
    · wp_apply hErrorf _ _ _ DFrac.discard $$ [] as %e ⟨-, #Hes, %hem, -⟩
      · iframe #
        isplitl
        · iapply ownSlice_nil
        fmt_args_ok
      (try wp_auto)
      iapply HΦ; iframe HT
      isplitl []
      · iapply fmtErrorOkOrNil_of; iapply fmtErrorOk_of_errorf _ hem $$ Hes
      · ipureintro; intro h; cases h
    · (try wp_auto)
      iapply HΦ; iframe HT
      isplitl []
      · unfold fmtErrorOkOrNil; itrivial
      · ipureintro; exact fun _ => Or.inr ⟨_, rfl⟩
  · ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hx
    (try wp_auto)
    wp_if_destruct
    all_goals first
      | (exfalso; simp_all; done)
      | ((try wp_auto); iapply HΦ; iframe HT; isplitl []
         · unfold fmtErrorOkOrNil; itrivial
         · ipureintro; exact fun _ => Or.inl hx)

end proof

end EtcdGrove
end Perennial

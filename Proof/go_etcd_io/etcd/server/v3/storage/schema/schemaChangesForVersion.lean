/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/schemaChangesForVersion.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.schemaChangesForVersion
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.fmt.Errorf
public import Proof.github_com.Masterminds.semver.v3.MapKey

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

/-- A lookup in `schemaChanges`' map: a `scSlice` (the entry's, or `nil`), and whether it was found. -/
private theorem wp_sc_lookup (msc : Loc) (m : GMap github_com.Masterminds.semver.v3.Version GoSlice) (k : github_com.Masterminds.semver.v3.Version) :
    {{ (msc ↦$□ m ∗ schemaChangesOk m : IProp GF) }}
      (App (App (Val (map.lookup2 github_com.Masterminds.semver.v3.Version.ty (go.GoType.SliceType schemaChange.ty))) (Val #msc)) (Val #k))
    {{ (cs : GoSlice) (b : Bool), RET (PairV #cs #b); scSlice cs }} := by
  iintro %Φ ⟨#Hm, #Hok⟩ HΦ
  wp_apply (wp_map_lookup2 (K := github_com.Masterminds.semver.v3.Version) (V := GoSlice) _ _ msc m k DFrac.discard) $$ [Hm] as -
  · iexact Hm
  iunfold schemaChangesOk at Hok
  icases Hok with #Hok
  cases hk : m !! k with
  | some cs =>
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ
    iapply Hok $$ %k %cs %hk
  | none =>
    simp only [Option.getD_none, Option.isSome_none]
    iapply HΦ
    unfold scSlice
    iexists []
    isplitr
    · iapply ownSlice_nil
    · ipureintro; intro c hc; simp at hc

theorem schema.schemaChangesForVersion.wp_proof
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.Errorf.spec (GF := GF) (hG := hG)) :
    schema.schemaChangesForVersion.spec (GF := GF) (hG := hG) := by
  intro v isUpgrade
  wp_start
  ihave Hsi : (schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%msc, %m, #HSC, #Hm, #Hok⟩, -⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hnil : scSlice (GF := GF) (zero_val GoSlice) $$ []
  · unfold scSlice
    iexists []
    isplitr
    · iapply ownSlice_nil
    · ipureintro; intro c hc; simp at hc
  cases isUpgrade
  · -- not an upgrade: `v`'s entry
    wp_auto
    (try wp_auto)
    wp_apply (wp_sc_lookup msc m _) $$ [Hm Hok] as %cs %found #Hcs
    · iframe Hm Hok
    (try wp_auto)
    cases found
    all_goals first
      | ((try wp_auto); iapply HΦ; iexact Hcs; done)
      | ((try wp_auto)
         wp_apply hStr $$ [$v] as v
         wp_apply wp_slice_literal (V := GoInterface)
         isplitr
         · ipureintro; rfl
         iintro %asl ⟨Hasl, -⟩
         wp_apply hErrorf _ _ _ _ $$ [Hasl] as %e -
         · iframe #; iframe Hasl
           fmt_args_ok
         (try wp_auto)
         iapply HΦ; iexact Hnil)
  · -- an upgrade: the next minor's entry
    wp_auto
    wp_apply hMaj $$ [$v] as v
    wp_apply hMin $$ [$v] as v
    wp_apply hNew as %nv ⟨%Hnv, %o, #Hnx⟩
    (try wp_auto)
    wp_apply (wp_sc_lookup msc m _) $$ [Hm Hok] as %cs %found #Hcs
    · iframe Hm Hok
    (try wp_auto)
    cases found
    all_goals first
      | ((try wp_auto); iapply HΦ; iexact Hcs; done)
      | ((try wp_auto)
         wp_apply hStr $$ [$higherV] as higherV
         wp_apply wp_slice_literal (V := GoInterface)
         isplitr
         · ipureintro; rfl
         iintro %asl ⟨Hasl, -⟩
         wp_apply hErrorf _ _ _ _ $$ [Hasl] as %e -
         · iframe #; iframe Hasl
           fmt_args_ok
         (try wp_auto)
         iapply HΦ; iexact Hnil)

end proof

end EtcdGrove
end Perennial

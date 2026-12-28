/-
`setUnsetAlphaGates` (see its spec): the range over `known`, `enabled` holding `E` over the features of the stage among
the keys taken (`stageGates` of `maps.copyPrefix K ∅`).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.setUnsetAlphaGates
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

theorem featuregate.setUnsetAlphaGates.wp_proof :
    featuregate.setUnsetAlphaGates.spec (GF := GF) (hG := hG) := by
  intro km em dq K E b
  wp_start as ⟨HK, HE⟩
  wp_auto
  wp_apply (wp_map_for_range (fun keys i => iprop(
      "enabled" ∷ enabled_ptr ↦ em ∗ "val" ∷ val_ptr ↦ b ∗
      "HE" ∷ em ↦$ (E ∪ featuregate.stageGates (maps.copyPrefix K ∅ (keys.take i.toNat)) go!"ALPHA" b) ∗
      "v" ∷ (∃ sv : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec, v_ptr ↦ sv) ∗
      "k" ∷ (∃ nv : GoString, k_ptr ↦ nv) ∗
      "%Hi" ∷ ⌜0 ≤ i⌝))) $$ HK
  iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
  isplitl [enabled val HE v k]
  · iframe
    isplitl [HE]
    · simp only [Int.toNat_zero, List.take_zero, maps.copyPrefix_nil]
      have h0 : E ∪ featuregate.stageGates (∅ : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) go!"ALPHA" b = E := by
        apply GMap.map_eq; intro f
        simp [featuregate.lookup_stageGates]
      rw [h0]
      iexact HE
    isplitl [v]
    · iexists _; iframe
    isplitl [k]
    · iexists _; iframe
    ipureintro; simp
  isplitr
  · imodintro
    iintro %i %key %vl ⟨%Hkey, %Hlook⟩ ⟨enabled, val, HE, ⟨%sv, v⟩, ⟨%nv, k⟩, %Hi⟩
    wp_auto
    have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
    have hnotin := maps.nodup_getElem_notin_take keys i.toNat key Hnd Hkey
    have hnone : maps.copyPrefix K ∅ (keys.take i.toNat) !! key = none := by
      rw [maps.copyPrefix_lookup_notin _ _ _ _ hnotin]; simp
    have hstep := maps.copyPrefix_snoc K ∅ (keys.take i.toNat) key vl Hlook
    wp_if_destruct
    · wp_apply +noauto wp_map_lookup2 $$ HE as HE
      have hlk : (E ∪ featuregate.stageGates (maps.copyPrefix K ∅ (keys.take i.toNat)) go!"ALPHA" b) !! key
          = E !! key := by
        rw [GMap.lookup_union, featuregate.lookup_stageGates, hnone]; simp
      rw [hlk]
      cases hE : E !! key with
      | none =>
        simp only [Option.isSome_none, Option.getD_none]
        wp_auto
        wp_apply wp_mapInsert $$ HE as HE
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe
        isplitl [HE]
        · rw [htake, ← hstep, featuregate.stageGates_insert_unset _ _ _ _ _ _ Hif hE]
          iexact HE
        isplitl [v]
        · iexists _; iframe
        isplitl [k]
        · iexists _; iframe
        ipureintro; omega
      | some x =>
        simp only [Option.isSome_some, Option.getD_some]
        wp_auto
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe
        isplitl [HE]
        · rw [htake, ← hstep, featuregate.stageGates_insert_set _ _ _ _ _ _ (by rw [hE]; rfl)]
          iexact HE
        isplitl [v]
        · iexists _; iframe
        isplitl [k]
        · iexists _; iframe
        ipureintro; omega
    · unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iframe
      isplitl [HE]
      · rw [htake, ← hstep, featuregate.stageGates_insert_other _ _ _ _ _ _ Hif hnone]
        iexact HE
      isplitl [v]
      · iexists _; iframe
      isplitl [k]
      · iexists _; iframe
      ipureintro; omega
  · iintro ⟨enabled, val, HE, v, k, %Hi⟩ HK
    rw [show ((GMap.size K : Nat) : Int).toNat = keys.length by omega, List.take_length,
      maps.copyPrefix_all K ∅ keys Hmem, GMap.map_union_empty]
    wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

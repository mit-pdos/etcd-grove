/-
`(*featureGate).OverrideDefault` (see its spec; #99 option A, 2026-12-19): under the gate's lock (no
invariant: the caller owns the gate), `known` loaded and copied by a `for name, spec := range` loop into a
fresh map (`wp_map_for_range`; invariant: the fresh map holds `maps.copyPrefix K ∅` of the keys taken), then
`name` looked up (`K !! f = some s`), the switch's arms ruled out by the premises (registered, not locked,
neither deprecated nor GA: no `Errorf`, no `Warn`), the field store `spec.Default = override`, the insert,
the `Store` (a map of the same type, so it does not panic) and the deferred `Unlock`.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__OverrideDefault
public import Proof.maps.CopyPrefix
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.sync.Link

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

theorem featuregate.featureGate.OverrideDefault.wp_proof :
    featuregate.featureGate.OverrideDefault.spec (GF := GF) (hG := hG) := by
  intro p K E f b s Hs Hlock Hga Hdep
  unfold featuregate.ownGate featuregate.ownGateAt featuregate.gateMaps
  wp_start
  icases Hpre with ⟨#Hmu, ⟨%km, %em, Hk, #HK, He, #HE⟩, Hcl⟩
  wp_alloc res as Hres
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock _ _ _ $$ [$Hmu] as ⟨Hlocked, -⟩
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec)
    _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.Feature.ty
    _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec.ty) as %nm Hnm
  try wp_auto
  wp_apply_core sync.atomic.Value.wp_Load _ (DFrac.own 1) $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists _
  iframe Hk
  iintro Hk
  imod Hclose with -
  imodintro
  try wp_auto
  wp_apply (wp_map_for_range (fun keys i => iprop(
      "known" ∷ known_ptr ↦ nm ∗
      "Hnm" ∷ nm ↦$ (maps.copyPrefix K ∅ (keys.take i.toNat)) ∗
      "spec" ∷ (∃ sv : _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec, spec_ptr ↦ sv) ∗
      "name" ∷ (∃ nv : GoString, name_ptr ↦ nv) ∗
      "%Hi" ∷ ⌜0 ≤ i⌝))) $$ HK
  iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
  isplitl [known Hnm spec name]
  · iframe
    isplitl [Hnm]
    · simp only [Int.toNat_zero, List.take_zero, maps.copyPrefix_nil]
      iexact Hnm
    isplitl [spec]
    · iexists _; iframe
    isplitl [name]
    · iexists _; iframe
    ipureintro; simp
  isplitr
  · imodintro
    iintro %i %key %vl ⟨%Hkey, %Hlook⟩ ⟨known, Hnm, ⟨%sv, spec⟩, ⟨%nv, name⟩, %Hi⟩
    wp_auto
    have htake : keys.take (i + 1).toNat = keys.take i.toNat ++ [key] := by
      rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hkey]; rfl
    wp_apply wp_mapInsert $$ Hnm as Hnm
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iframe
    isplitl [Hnm]
    · rw [htake, ← maps.copyPrefix_snoc K ∅ _ key vl Hlook]
      iexact Hnm
    isplitl [spec]
    · iexists _; iframe
    isplitl [name]
    · iexists _; iframe
    ipureintro; omega
  · iintro ⟨known, Hnm, spec, name, %Hi⟩ -
    rw [show ((GMap.size K : Nat) : Int).toNat = keys.length by omega, List.take_length,
      maps.copyPrefix_all K ∅ keys Hmem, GMap.map_union_empty]
    wp_auto
    wp_apply +noauto wp_map_lookup2 $$ Hnm as Hnm
    rw [Hs]
    simp only [Option.isSome_some, Option.getD_some]
    wp_auto
    rw [Hlock]
    simp only [Bool.true_eq_false, decide_false]
    wp_auto
    rw [decide_eq_false Hdep]
    simp only [Bool.true_eq_false, decide_false]
    wp_auto
    rw [decide_eq_false Hga]
    simp only [Bool.true_eq_false, decide_false]
    wp_auto
    wp_apply wp_mapInsert $$ Hnm as Hnm
    try wp_auto
    wp_apply_core sync.atomic.Value.wp_Store _ _ (by simp) $$ [] [-]
    · iPkgInit
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    inext
    iexists _
    iframe Hk
    isplitr
    · ipureintro; rfl
    iintro Hk
    imod Hclose with -
    imodintro
    ipersist Hnm
    wp_auto
    wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hmu $Hlocked]
    · itrivial
    try wp_auto
    iapply HΦ
    isplitl []
    · iexists _; iexact Hmu
    iframe Hcl
    iexists nm, em
    iframe
    isplitl []
    · rw [Hlock]; iexact Hnm
    · iexact HE

end proof

end EtcdGrove
end Perennial

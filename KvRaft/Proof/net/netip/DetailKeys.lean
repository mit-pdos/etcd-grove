-- The copy for the part `KvRaft/` of `Proof/net/netip/DetailKeys.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`unique`'s map (the model's) at keys that are boxed `addrDetail`s: comparing two of them, and the lock invariant opened.
`net/netip`'s initializer runs `unique.Make` twice; its steps are in the generated `Init.lean` (`etc/gen-init.py`).
-/
module
public import KvRaft.Proof.net.netip.PkgInit

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace unique
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

deriving instance DecidableEq for net.netip.addrDetail

/-- A deterministic field load: equal values have equal fields. -/
theorem field_eq {V F : Type} {t : _} {op : _} (g : V → F)
    (H : ∀ z : V, go.IsGoStepPureDetTagged t op #z (Val #(g z))) {x y : V} (h : #x = #y) :
    #(g x) = #(g y) := by
  have e1 := (H x).isGoStep_det_internal.isGoStep_pure_det
  rw [h, (H y).isGoStep_det_internal.isGoStep_pure_det] at e1
  have h2 : Val #(g y) = Val #(g x) := cast (congrFun e1 (Val #(g x))).symm rfl
  injection h2 with h3
  exact h3.symm

include hG sem package_sem' in
theorem detail_intoVal_inj : Function.Injective (intoVal (V := net.netip.addrDetail)) := by
  intro x y h
  have f1 := go.intoVal_inj (field_eq (GF := GF) net.netip.addrDetail.isV6' net.netip.addrDetail.TypeAssumptions.get_isV6 h)
  have f2 := go.intoVal_inj (field_eq (GF := GF) net.netip.addrDetail.zoneV6' net.netip.addrDetail.TypeAssumptions.get_zoneV6 h)
  cases x; cases y
  simp_all

include hG sem package_sem' in
theorem detailKey_inj (d d' : net.netip.addrDetail) : detailKey d = detailKey d' ↔ d = d' := by
  constructor
  · intro h
    rw [interface_mkOk_inj] at h
    exact detail_intoVal_inj (GF := GF) (field_eq (GF := GF) (V := unique.box net.netip.addrDetail) unique.box.v'
      (unique.box.TypeAssumptions.get_v net.netip.addrDetail.ty net.netip.addrDetail) h.2)
  · rintro rfl; rfl

attribute [local instance high] unique.detailKeys

theorem detailKey_safe (d : net.netip.addrDetail) : SafeMapKey (GF := GF) go.any (detailKey d) where
  key_ok := ⟨d, rfl⟩
  wp_go_eq_map_key k' hk' st E Φ := by
    obtain ⟨d', rfl⟩ := hk'
    have hd : decide (detailKey d = detailKey d') = decide (d = d') :=
      decide_eq_decide.mpr (detailKey_inj (GF := GF) d d')
    rw [hd]
    obtain ⟨a, b⟩ := d
    obtain ⟨a', b'⟩ := d'
    have he : decide ((⟨a, b⟩ : net.netip.addrDetail) = ⟨a', b'⟩) = (decide (a = a') && decide (b = b')) := by
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
    rw [he]
    iintro HΦ
    wp_auto
    by_cases h1 : a = a'
    · rw [decide_eq_true h1]
      wp_auto
      rw [Bool.true_and]
      iapply HΦ
    · rw [decide_eq_false h1]
      wp_auto
      rw [Bool.false_and]
      iapply HΦ

theorem handlesInv_open (mref : Loc) : handlesInv (GF := GF) mref ⊣⊢
    iprop(∃ m : GMap GoInterface GoInterface, mref ↦$ m ∗
      □ ∀ (d : net.netip.addrDetail) (v : GoInterface), ⌜m !! (detailKey d) = some v⌝ →
        ∃ p : Loc, ⌜v = interface.mkOk (go.GoType.PointerType net.netip.addrDetail.ty) #p⌝ ∗ handleOf p d) := .rfl

end unique
end Perennial

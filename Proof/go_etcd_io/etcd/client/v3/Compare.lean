/-
Proof of `Spec/go_etcd_io/etcd/client/v3/Compare.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Spec.go_etcd_io.etcd.client.v3.Cmp__Clone
public import Spec.go_etcd_io.etcd.client.v3.Cmp__ensureCompare
public import Spec.go_etcd_io.etcd.client.v3.mustInt64
public import Spec.go_etcd_io.etcd.client.v3.mustInt64orLeaseID
public import Proof.go_etcd_io.etcd.client.v3.InvCmpTypes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem Compare.wp_proof (wp_Clone : Cmp.Clone.spec (GF := GF) (hG := hG))
    (wp_ensureCompare : Cmp.ensureCompare.spec (GF := GF) (hG := hG))
    (wp_mustInt64 : mustInt64.spec (GF := GF) (hG := hG))
    (wp_mustInt64orLeaseID : mustInt64orLeaseID.spec (GF := GF) (hG := hG)) :
    Compare.spec (GF := GF) (hG := hG) := by
  intro c m result op v x
  wp_start as ⟨#Hc, %Hop, %Harg⟩
  unfold cmpOpOf at Hop
  have Hr : (result = go!"=" ∧ op = .eq) ∨ (result ≠ go!"=" ∧ result = go!"!=" ∧ op = .neq) ∨
      (result ≠ go!"=" ∧ result ≠ go!"!=" ∧ result = go!">" ∧ op = .gt) ∨
      (result ≠ go!"=" ∧ result ≠ go!"!=" ∧ result ≠ go!">" ∧ result = go!"<" ∧ op = .lt) := by
    by_cases h1 : result = go!"="
    · rw [ite_eq_left h1] at Hop; cases Hop; exact Or.inl ⟨h1, rfl⟩
    rw [ite_eq_right h1] at Hop
    by_cases h2 : result = go!"!="
    · rw [ite_eq_left h2] at Hop; cases Hop; exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
    rw [ite_eq_right h2] at Hop
    by_cases h3 : result = go!">"
    · rw [ite_eq_left h3] at Hop; cases Hop; exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩))
    rw [ite_eq_right h3] at Hop
    by_cases h4 : result = go!"<"
    · rw [ite_eq_left h4] at Hop; cases Hop
      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, rfl⟩))
    rw [ite_eq_right h4] at Hop; cases Hop
  clear Hop
  iapply wp_fupd
  wp_auto
  rcases Hr with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, h4, rfl⟩
  all_goals (simp only [*, decide_true, etcdserverpb.Compare_EQUAL,
    etcdserverpb.Compare_NOT_EQUAL, etcdserverpb.Compare_GREATER, etcdserverpb.Compare_LESS,
    etcdserverpb.Compare_VALUE, etcdserverpb.Compare_VERSION, etcdserverpb.Compare_CREATE,
    etcdserverpb.Compare_MOD, etcdserverpb.Compare_LEASE]; wp_auto)
  all_goals (
    wp_apply wp_Clone $$ [$cmp $Hc] as %c' ⟨cmp, %Hnn, Hown⟩
    try wp_auto
    wp_apply wp_ensureCompare $$ [$cmp] as cmp
    · iframe %
    icases compareOwnFresh_unfold (GF := GF) c'.c' _ $$ Hown with
      ⟨%v, %t, %d3, %d4, %du, %dt, %db, Hv, Hk, He, -, Hu, %hv⟩
    obtain ⟨hres, htgt, -, -, -⟩ := hv
    rcases v with ⟨vst, vrs, vtg, vks, viu, ves, vus, vsc⟩
    simp only at hres htgt
    subst hres htgt
    iStructNamed Hv
    ihave %Hcn := typedPointsto_not_null _ _ _ $$ cmp
    iStructNamed cmp
    try wp_auto)
  all_goals (
    obtain ⟨key, rangeEnd, tgt, op0, num, val⟩ := m
    unfold cmpArgOf at Harg
    cases tgt <;> dsimp only [CmpTarget.code] at Harg ⊢
    case value =>
      obtain ⟨sv, rfl, rfl⟩ := Harg
      try wp_auto
      wp_apply wp_string_to_bytes sv as %vsl ⟨Hvs, -⟩
      try wp_auto
      wp_alloc w as Hw
      try wp_auto
      ihave Hcmp : (cmp_ptr ↦ c' : IProp GF) $$ [c]
      · iapply typedPointsto_combine _ _ _ Hcn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      try wp_auto
      ihave Htu := cmpTUAt_value_intro (GF := GF) w vsl sv $$ Hw Hvs
      imod (cmpRoC_fields (GF := GF) c'.c' (some (.value sv)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⊤)
        $$ [state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu] with #Hr
      · iframe state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu
        ipureintro; exact Hnn
      imodintro
      iapply HΦ
      unfold cmpAt
      isplitl []
      · ipureintro; exact Hnn
      dsimp only [compareM]
      iapply compareFrozenAt_of_roC
      isplitl
      · iexact Hr
      ipureintro
      exact ⟨rfl, rfl, trivial, rfl, rfl⟩
    case version =>
      obtain ⟨n, hv, rfl⟩ := Harg
      try wp_auto
      wp_apply wp_mustInt64 $$ [$Hpkg]
      · ipureintro
        rcases hv with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
            exact Or.inr rfl
      iintro -
      try wp_auto
      wp_alloc w as Hw
      try wp_auto
      ihave Hcmp : (cmp_ptr ↦ c' : IProp GF) $$ [c]
      · iapply typedPointsto_combine _ _ _ Hcn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      try wp_auto
      ihave Htu := cmpTUAt_version_intro (GF := GF) w n (DFrac.own 1) $$ Hw
      imod (cmpRoC_fields (GF := GF) c'.c' (some (.version n)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⊤)
        $$ [state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu] with #Hr
      · iframe state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu
        ipureintro; exact Hnn
      imodintro
      iapply HΦ
      unfold cmpAt
      isplitl []
      · ipureintro; exact Hnn
      dsimp only [compareM]
      iapply compareFrozenAt_of_roC
      isplitl
      · iexact Hr
      ipureintro
      exact ⟨rfl, rfl, trivial, rfl, rfl⟩
    case create =>
      obtain ⟨n, hv, rfl⟩ := Harg
      try wp_auto
      wp_apply wp_mustInt64 $$ [$Hpkg]
      · ipureintro
        rcases hv with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
            exact Or.inr rfl
      iintro -
      try wp_auto
      wp_alloc w as Hw
      try wp_auto
      ihave Hcmp : (cmp_ptr ↦ c' : IProp GF) $$ [c]
      · iapply typedPointsto_combine _ _ _ Hcn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      try wp_auto
      ihave Htu := cmpTUAt_createRevision_intro (GF := GF) w n (DFrac.own 1) $$ Hw
      imod (cmpRoC_fields (GF := GF) c'.c' (some (.createRevision n)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⊤)
        $$ [state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu] with #Hr
      · iframe state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu
        ipureintro; exact Hnn
      imodintro
      iapply HΦ
      unfold cmpAt
      isplitl []
      · ipureintro; exact Hnn
      dsimp only [compareM]
      iapply compareFrozenAt_of_roC
      isplitl
      · iexact Hr
      ipureintro
      exact ⟨rfl, rfl, trivial, rfl, rfl⟩
    case mod =>
      obtain ⟨n, hv, rfl⟩ := Harg
      try wp_auto
      wp_apply wp_mustInt64 $$ [$Hpkg]
      · ipureintro
        rcases hv with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
            exact Or.inr rfl
      iintro -
      try wp_auto
      wp_alloc w as Hw
      try wp_auto
      ihave Hcmp : (cmp_ptr ↦ c' : IProp GF) $$ [c]
      · iapply typedPointsto_combine _ _ _ Hcn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      try wp_auto
      ihave Htu := cmpTUAt_modRevision_intro (GF := GF) w n (DFrac.own 1) $$ Hw
      imod (cmpRoC_fields (GF := GF) c'.c' (some (.modRevision n)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⊤)
        $$ [state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu] with #Hr
      · iframe state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu
        ipureintro; exact Hnn
      imodintro
      iapply HΦ
      unfold cmpAt
      isplitl []
      · ipureintro; exact Hnn
      dsimp only [compareM]
      iapply compareFrozenAt_of_roC
      isplitl
      · iexact Hr
      ipureintro
      exact ⟨rfl, rfl, trivial, rfl, rfl⟩
    case lease =>
      obtain ⟨n, hv, rfl⟩ := Harg
      try wp_auto
      wp_apply wp_mustInt64orLeaseID $$ [$Hpkg]
      · ipureintro
        rcases hv with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
            exact Or.inr rfl
      iintro -
      try wp_auto
      wp_alloc w as Hw
      try wp_auto
      ihave Hcmp : (cmp_ptr ↦ c' : IProp GF) $$ [c]
      · iapply typedPointsto_combine _ _ _ Hcn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      try wp_auto
      ihave Htu := cmpTUAt_lease_intro (GF := GF) w n (DFrac.own 1) $$ Hw
      imod (cmpRoC_fields (GF := GF) c'.c' (some (.lease n)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⊤)
        $$ [state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu] with #Hr
      · iframe state sizeCache unknownFields Hu Result Target Key Hk RangeEnd He TargetUnion Htu
        ipureintro; exact Hnn
      imodintro
      iapply HΦ
      unfold cmpAt
      isplitl []
      · ipureintro; exact Hnn
      dsimp only [compareM]
      iapply compareFrozenAt_of_roC
      isplitl
      · iexact Hr
      ipureintro
      exact ⟨rfl, rfl, trivial, rfl, rfl⟩)


end proof

end EtcdGrove
end Perennial

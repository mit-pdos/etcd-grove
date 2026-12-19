/-
Proof of `Spec/go_etcd_io/etcd/client/v3/namespace/kvPrefix__prefixCmps.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixCmps
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixInterval
public import Spec.go_etcd_io.etcd.client.v3.Cmp__Clone
public import Spec.go_etcd_io.etcd.client.v3.Cmp__KeyBytes
public import Spec.go_etcd_io.etcd.client.v3.Cmp__GetCompare
public import Spec.go_etcd_io.etcd.client.v3.Cmp__WithKeyBytes
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__GetRangeEnd
public import Proof.go_etcd_io.etcd.client.v3.InvCmpFrozen
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem kvPrefix.prefixCmps.wp_proof
    (wp_PI : kvPrefix.prefixInterval.spec (GF := GF) (hG := hG))
    (wp_Clone : Cmp.Clone.spec (GF := GF) (hG := hG))
    (wp_KeyBytes : Cmp.KeyBytes.spec (GF := GF) (hG := hG))
    (wp_GetCompare : Cmp.GetCompare.spec (GF := GF) (hG := hG))
    (wp_WithKeyBytes : Cmp.WithKeyBytes.spec (GF := GF) (hG := hG))
    (wp_GetRangeEnd : Compare.GetRangeEnd.spec (GF := GF) (hG := hG)) :
    kvPrefix.prefixCmps.spec (GF := GF) (hG := hG) := by
  intro kv q csl ms
  wp_start as ⟨#Hq, #Hcs, %Hok⟩
  iunfold cmpsAt at Hcs
  icases Hcs with ⟨%cs, #Hcsl, %Hlen, #Hcm⟩
  ihave %Hcsll := ownSlice_len _ _ _ $$ Hcsl
  wp_auto
  wp_apply (wp_slice_make2 (V := go_etcd_io.etcd.client.v3.Cmp) _) as %ns ⟨Hns, Hcap⟩
  · ipureintro; word
  try wp_auto
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  have hnsl : sint.nat csl.len = cs.length := by omega
  rw [hnsl]
  wp_apply (nsWp_slice_range_ro (V := go_etcd_io.etcd.client.v3.Cmp) _ csl cs DFrac.discard _
    (fun j => iprop(∃ (x : w64) (ncs : List go_etcd_io.etcd.client.v3.Cmp), i_ptr ↦ x ∗ newCmps_ptr ↦ ns ∗
      kv_ptr ↦ kv ∗ cs_ptr ↦ csl ∗ ns ↦* ncs ∗ ⌜ncs.length = cs.length⌝ ∗
      □ (∀ (k : Nat) (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel), ⌜k < j⌝ -∗ ⌜ncs[k]? = some c⌝ -∗
        ⌜ms[k]? = some m⌝ -∗ cmpAt c (m.pfx q)))))
    $$ Hcsl [i newCmps kv cs Hns]
  · iexists _, _
    iframe
    isplitr
    · ipureintro; simp
    imodintro
    iintro %k %c %m %hk
    omega
  · imodintro
    iintro %j %c %hc ⟨%x, %ncs, Hi, HnewCmps, Hkv, Hcs, Hns, %Hnl, #Hold⟩ Hcsl'
    have hj : j < cs.length := (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨m, hm⟩ : ∃ m, ms[j]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hcm1 := Hcm $$ %j %c %m %hc %hm
    ihave ⟨%Hcn, #Hca⟩ := cmpAt_compareAt (GF := GF) c m $$ Hcm1
    iunfold compareAt at Hca
    icases Hca with ⟨%ksl, %esl, %u, -, -, #HKey, #Hk, #HRE, #He, -, -⟩
    ihave %Hel := ownSlice_len _ _ _ $$ He
    have hmok := Hok.2 m (List.mem_of_getElem? hm)
    have Hbnd : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z csl.len := by
      constructor <;> word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    icases (ownSlice_elem_acc (sint.Z (W64 (j : Int))) c csl DFrac.discard cs Hbnd.1 (by rw [hsj]; exact hc))
      $$ Hcsl' with ⟨#Hce, -⟩
    wp_auto
    try simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_Clone $$ [$Hce $Hcm1] as %c' ⟨-, %Hnn, Hown⟩
    ihave %Hnsl := ownSlice_len _ _ _ $$ Hns
    have Hbnd2 : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z ns.len := by
      constructor <;> word
    obtain ⟨z, hz⟩ : ∃ z, ncs[j]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hacc := ownSlice_elem_acc (GF := GF) (sint.Z (W64 (j : Int))) z ns (DFrac.own 1) ncs Hbnd2.1
      (by rw [hsj]; exact hz)
    rw [hsj] at hacc
    icases hacc $$ Hns with ⟨Hne, Hback⟩
    try simp only [Hbnd2, _root_.and_self, ite_true]
    wp_auto
    try simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_KeyBytes $$ [$Hce $HKey] as -
    · iframe %
    try wp_auto
    try simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_GetCompare $$ [$Hce] as -
    · iframe %
    try wp_auto
    wp_apply wp_GetRangeEnd $$ [$HRE]
    · iframe %
    try wp_auto
    wp_apply (wp_PI kv q ksl esl m.key m.rangeEnd DFrac.discard DFrac.discard) $$ [$Hq $Hk $He] as %k' %e' ⟨-, -, Hk', He', %He0⟩
    · ipureintro; exact hmok
    try wp_auto
    icases compareOwnFresh_unfold (GF := GF) c'.c' m $$ Hown with
      ⟨%v, %t, %d3, %d4, %du, %dt, %db, Hv, Hkc, Hec, Ht, Hu, %hv⟩
    try simp only [Hbnd2, _root_.and_self, ite_true]
    wp_apply wp_WithKeyBytes $$ [$Hne $Hv] as ⟨Hne, Hv⟩
    try wp_auto
    try simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_GetCompare $$ [$Hce] as -
    · iframe %
    try wp_auto
    wp_apply wp_GetRangeEnd $$ [$HRE]
    · iframe %
    try wp_auto
    have hset : ∀ k c2, (ncs.set j c')[k]? = some c2 → (k = j ∧ c2 = c') ∨ (k ≠ j ∧ ncs[k]? = some c2) := by
      intro k c2 h
      by_cases hkj : k = j
      · subst hkj
        left
        rw [List.getElem?_set_self (by omega)] at h
        exact ⟨rfl, (Option.some.inj h).symm⟩
      · right
        rw [List.getElem?_set_ne (Ne.symm hkj)] at h
        exact ⟨hkj, h⟩
    by_cases hre : m.rangeEnd = []
    · have hz0 : esl.len = W64 0 := by
        rw [hre] at Hel; simp at Hel; word
      simp only [hz0, decide_true, Bool.not_true]
      iapply wp_fupd
      wp_auto
      have hpe : pfxEnd q m.rangeEnd = m.rangeEnd := by rw [hre]; rfl
      imod (compareFrozenAt_struct (GF := GF) c'.c' _ (m.pfx q) t (DFrac.own 1) d4 du dt db ⊤)
        $$ [Hv Hk' Hec Ht Hu] with #Hf
      · dsimp only [CmpModel.pfx]
        rw [hpe]
        iframe Hv Hk' Hec Ht Hu
        ipureintro; exact hv
      imodintro
      ihave Hns := Hback $$ %c' Hne
      isplitr
      · ipureintro; rfl
      iframe
      isplitr
      · isplitr
        · ipureintro; simp [Hnl]
        imodintro
        iintro %k %c2 %m2 %hk %hc2 %hm2
        rcases hset k c2 hc2 with ⟨rfl, rfl⟩ | ⟨hkj, hc2'⟩
        · rw [hm] at hm2; cases hm2
          iunfold cmpAt
          iframe Hf
          ipureintro; exact Hnn
        · iapply Hold $$ %k %c2 %m2 %(by omega) %hc2' %hm2
      · iexact Hcsl
    · have hz0 : esl.len ≠ W64 0 := by
        intro h0; apply hre
        have h1 : m.rangeEnd.length = 0 := by have := Hel.1; rw [h0] at this; word
        exact List.eq_nil_of_length_eq_zero h1
      simp only [hz0, decide_false, Bool.not_false]
      wp_auto
      try simp only [Hbnd2, _root_.and_self, ite_true]
      ihave %Hvn := typedPointsto_not_null _ _ _ $$ Hv
      iapply wp_fupd
      wp_apply wp_GetCompare $$ [$Hne] as Hne
      · iframe %
      imod (compareFrozenAt_struct (GF := GF) c'.c' _ (m.pfx q) t (DFrac.own 1) (DFrac.own 1) du dt db ⊤)
        $$ [Hv Hk' He' Ht Hu] with #Hf
      · dsimp only [CmpModel.pfx]
        rw [← nsEndGo_ok q _ Hok.1]
        iframe Hv Hk' He' Ht Hu
        ipureintro; exact hv
      imodintro
      ihave Hns := Hback $$ %c' Hne
      isplitr
      · ipureintro; rfl
      iframe
      isplitr
      · isplitr
        · ipureintro; simp [Hnl]
        imodintro
        iintro %k %c2 %m2 %hk %hc2 %hm2
        rcases hset k c2 hc2 with ⟨rfl, rfl⟩ | ⟨hkj, hc2'⟩
        · rw [hm] at hm2; cases hm2
          iunfold cmpAt
          iframe Hf
          ipureintro; exact Hnn
        · iapply Hold $$ %k %c2 %m2 %(by omega) %hc2' %hm2
      · iexact Hcsl
  · iintro ⟨%x, %ncs, Hi, HnewCmps, Hkv, Hcs, Hns, %Hnl, #Hold⟩ Hcsl
    imod (ownSlice_persist _ _ _) $$ Hns with #Hns
    wp_auto
    iapply HΦ
    iunfold cmpsAt
    iexists ncs
    iframe Hns
    isplitr
    · ipureintro; simp [Hnl, Hlen]
    imodintro
    iintro %k %c2 %m2 %hc2 %hm2
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hm2
    obtain ⟨m0, hm0, rfl⟩ := hm2
    have hk : k < cs.length := by have := (List.getElem?_eq_some_iff.1 hc2).1; omega
    iapply Hold $$ %k %c2 %m0 %hk %hc2 %hm0

end proof

end EtcdGrove
end Perennial

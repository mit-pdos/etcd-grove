/-
Lean-first (no Rocq counterpart).

# `kvPrefix.prefixOps`' loop over a `prefixOp` triple (#100, 2026-12-19)

`prefixOp` and `prefixOps` call each other (a nested transaction's branches). `prefixOps_wp_of N` is
`prefixOps`' triple for trees of size below `N` (`OpT.psizeL`) given `prefixOp`'s for trees of size below `N`:
`prefixOp`'s proof applies it to its branches by induction on `N`, `prefixOps`' to `prefixOp`'s spec.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOp
public import Spec.go_etcd_io.etcd.client.v3.namespace.kvPrefix__prefixOps
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

attribute [-instance] pure_wp_slice_for_range

/-- Trees given position by position. -/
theorem opListAtC_false_of_get : ∀ (vs : List go_etcd_io.etcd.client.v3.Op) (ts : List OpT),
    vs.length = ts.length →
    (□ ∀ (k : Nat) (v : go_etcd_io.etcd.client.v3.Op) (t : OpT), ⌜vs[k]? = some v⌝ -∗ ⌜ts[k]? = some t⌝ -∗
      opTAtC false v t) ⊢ opListAtC (GF := GF) false vs ts
  | [], [], _ => by iintro -; unfold opListAtC; ipureintro; trivial
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | v :: vs, t :: ts, h => by
    iintro #H
    unfold opListAtC
    isplitl []
    · iapply H $$ %0 %v %t %rfl %rfl
    · iapply opListAtC_false_of_get vs ts (by simpa using h)
      imodintro
      iintro %k %v' %t' %hv %ht
      iapply H $$ %(k + 1) %v' %t' %(by simpa using hv) %(by simpa using ht)

/-- The prefixed-op triple of `kvPrefix.prefixOp` for trees of size below `N`. -/
abbrev prefixOpBelow (N : Nat) : Prop :=
  ∀ (kv : Loc) (q : GoString) (op : go_etcd_io.etcd.client.v3.Op) (t : OpT), OpT.psize t < N →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗ opTAtC false op t ∗
      ⌜nsPfxOk q ∧ OpT.lenBnd q.length t⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"prefixOp")) (Val #op))
  {{ (op' : go_etcd_io.etcd.client.v3.Op), RET #op'; opTAtC false op' (t.pfx q) }}

theorem prefixOps_wp_of (N : Nat) (hOp : prefixOpBelow (GF := GF) (hG := hG) N) :
    ∀ (kv : Loc) (q : GoString) (sl : GoSlice) (ts : List OpT), OpT.psizeL ts < N →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗ opsTAt sl ts ∗
      ⌜nsPfxOk q ∧ OpT.lenBndL q.length ts⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"prefixOps")) (Val #sl))
  {{ (sl' : GoSlice), RET #sl'; opsTAt sl' (OpT.pfxL q ts) }} := by
  intro kv q sl ts hN
  wp_start as ⟨#Hq, #Hts, %Hok⟩
  iunfold opsTAt at Hts
  icases Hts with ⟨%vs, #Hsl, #Hvs⟩
  ihave %Hlen := opListAtC_length false vs ts $$ Hvs
  ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_apply (wp_slice_make2 (V := go_etcd_io.etcd.client.v3.Op) _) as %ns ⟨Hns, Hcap⟩
  · ipureintro; word
  try wp_auto
  have hnsl : sint.nat sl.len = vs.length := by omega
  rw [hnsl]
  wp_apply (nsWp_slice_range_ro (V := go_etcd_io.etcd.client.v3.Op) _ sl vs DFrac.discard _
    (fun j => iprop(∃ (x : w64) (nvs : List go_etcd_io.etcd.client.v3.Op), i_ptr ↦ x ∗ newOps_ptr ↦ ns ∗
      kv_ptr ↦ kv ∗ ops_ptr ↦ sl ∗ ns ↦* nvs ∗ ⌜nvs.length = vs.length⌝ ∗
      □ (∀ (k : Nat) (v : go_etcd_io.etcd.client.v3.Op) (t : OpT), ⌜k < j⌝ -∗ ⌜nvs[k]? = some v⌝ -∗
        ⌜ts[k]? = some t⌝ -∗ opTAtC false v (t.pfx q)))))
    $$ Hsl [i newOps kv ops Hns]
  · iexists _, _
    iframe
    isplitr
    · ipureintro; simp
    imodintro
    iintro %k %c %m %hk
    omega
  · imodintro
    iintro %j %v %hv ⟨%x, %nvs, Hi, HnewOps, Hkv, Hops, Hns, %Hnl, #Hold⟩ Hsl'
    have hj : j < vs.length := (List.getElem?_eq_some_iff.1 hv).1
    obtain ⟨t, ht⟩ : ∃ t, ts[j]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave ⟨#Ht, -⟩ := opListAtC_get false vs ts j v t hv ht $$ Hvs
    have hbig : OpT.psize t < N := by
      have := OpT.psize_le_psizeL ts t (List.mem_of_getElem? ht); omega
    have hsz : OpT.lenBnd q.length t := (OpT.lenBndL_iff q.length ts).1 Hok.2 t (List.mem_of_getElem? ht)
    have Hbnd : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z sl.len := by
      constructor <;> word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    ihave %Hnsl := ownSlice_len _ _ _ $$ Hns
    have Hbnd2 : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z ns.len := by
      constructor <;> word
    obtain ⟨z, hz⟩ : ∃ z, nvs[j]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hacc := ownSlice_elem_acc (GF := GF) (sint.Z (W64 (j : Int))) z ns (DFrac.own 1) nvs Hbnd2.1
      (by rw [hsj]; exact hz)
    rw [hsj] at hacc
    icases hacc $$ Hns with ⟨Hne, Hback⟩
    wp_auto
    try simp only [Hbnd, _root_.and_self, ite_true]
    wp_apply wp_load_slice_index sl (sint.Z (W64 (j : Int))) vs DFrac.discard v Hbnd.1 $$ [Hsl'] as Hsl'
    · iframe Hsl'; ipureintro; rw [hsj]; exact hv
    try wp_auto
    wp_apply (hOp kv q v t hbig) $$ [$Ht] as %v' #Hv'
    · iframe #; ipureintro; exact ⟨Hok.1, hsz⟩
    try wp_auto
    try simp only [Hbnd2, _root_.and_self, ite_true]
    wp_auto
    ihave Hns := Hback $$ %v' Hne
    have hset : ∀ k c2, (nvs.set j v')[k]? = some c2 → (k = j ∧ c2 = v') ∨ (k ≠ j ∧ nvs[k]? = some c2) := by
      intro k c2 h
      by_cases hkj : k = j
      · subst hkj
        left
        rw [List.getElem?_set_self (by omega)] at h
        exact ⟨rfl, (Option.some.inj h).symm⟩
      · right
        rw [List.getElem?_set_ne (Ne.symm hkj)] at h
        exact ⟨hkj, h⟩
    isplitr
    · ipureintro; rfl
    iframe
    isplitr
    · ipureintro; simp [Hnl]
    imodintro
    iintro %k %c2 %t2 %hk %hc2 %ht2
    rcases hset k c2 hc2 with ⟨rfl, rfl⟩ | ⟨hkj, hc2'⟩
    · rw [ht] at ht2; cases ht2
      iexact Hv'
    · iapply Hold $$ %k %c2 %t2 %(by omega) %hc2' %ht2
  · iintro ⟨%x, %nvs, Hi, HnewOps, Hkv, Hops, Hns, %Hnl, #Hold⟩ Hsl
    imod (ownSlice_persist _ _ _) $$ Hns with #Hns
    wp_auto
    iapply HΦ
    iunfold opsTAt
    iexists nvs
    iframe Hns
    iapply opListAtC_false_of_get nvs (OpT.pfxL q ts) (by rw [OpT.pfxL_eq_map]; simp; omega)
    imodintro
    iintro %k %v %t %hv %ht
    rw [OpT.pfxL_eq_map, List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨t0, ht0, rfl⟩ := ht
    have hk : k < vs.length := by have := (List.getElem?_eq_some_iff.1 hv).1; omega
    iapply Hold $$ %k %v %t0 %hk %hv %ht0

end proof

end EtcdGrove
end Perennial

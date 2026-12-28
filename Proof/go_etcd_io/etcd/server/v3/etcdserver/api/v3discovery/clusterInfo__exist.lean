/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/clusterInfo__exist.lean`. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__exist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3discovery

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.Assumptions]

-- the loops are proved over the slice, element by element
attribute [-instance] pure_wp_slice_for_range

theorem clusterInfo.exist.wp_proof  :
    clusterInfo.exist.spec (GF := GF) (hG := hG) := by
  intro l tok ms key
  wp_start as Hc
  iunfold ownCls at Hc
  icases Hc with ⟨%sl, Htok, Hms, Hsl, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hsl
  wp_auto
  unfold slice.forRange
  try wp_auto
  ihave HI : (∃ (n : Nat) (mv : memberInfo) , "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "m" ∷ m_ptr ↦ mv ∗
      "%Hn" ∷ ⌜n ≤ ms.length ∧ key ∉ (ms.take n).map (·.peerRegKey')⌝ : IProp GF) $$ [i m]
  · iexists 0, _
    iframe
    ipureintro; simp
  wp_for HI
  by_cases hn : n < ms.length
  · have hc : sint.Z (W64 (n : Int)) < sint.Z sl.len := by have := Hl.1; have := Hl.2; word
    have h0 : 0 ≤ sint.Z (W64 (n : Int)) := by have := Hl.1; have := Hl.2; word
    have hsn : (sint.Z (W64 (n : Int))).toNat = n := by have := Hl.1; have := Hl.2; word
    simp only [decide_eq_true hc, ↓reduceIte]
    try wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨e, he⟩ : ∃ e, ms[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
    have ht : ms.take (n + 1) = ms.take n ++ [e] := by rw [List.take_add_one, he]; rfl
    wp_apply (wp_load_slice_index (t := memberInfo.ty) sl (sint.Z (W64 (n : Int))) ms (DFrac.own 1) e h0) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [hsn]; exact he
    try wp_auto
    by_cases hk : key = e.peerRegKey'
    · simp only [hk, _root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_for_post
      rw [show decide (e.peerRegKey' ∈ ms.map (·.peerRegKey')) = true from
        decide_eq_true (List.mem_map_of_mem (List.mem_of_getElem? he))]
      iapply HΦ
      iunfold ownCls
      iexists sl
      iframe
    · simp only [hk, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_for_post
      iframe
      iexists n + 1, _
      rw [show W64 (((n + 1 : Nat) : Int)) = W64 (n : Int) + W64 1 by word]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [ht, List.map_append, List.mem_append]
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      exact fun h => h.elim Hn.2 hk
  · have hc : ¬ sint.Z (W64 (n : Int)) < sint.Z sl.len := by have := Hl.1; have := Hl.2; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    rw [List.take_of_length_le (by omega)] at Hn
    rw [show decide (key ∈ ms.map (·.peerRegKey')) = false from decide_eq_false Hn.2]
    iapply HΦ
    iunfold ownCls
    iexists sl
    iframe
end proof

end v3discovery
end EtcdGrove
end Perennial

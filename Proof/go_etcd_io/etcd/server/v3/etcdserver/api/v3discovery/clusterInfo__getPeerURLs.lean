/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery/clusterInfo__getPeerURLs.lean`. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.clusterInfo__getPeerURLs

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

theorem clusterInfo.getPeerURLs.wp_proof  :
    clusterInfo.getPeerURLs.spec (GF := GF) (hG := hG) := by
  intro l tok ms
  wp_start as Hc
  iunfold ownCls at Hc
  icases Hc with ⟨%sl, Htok, Hms, Hsl, Hcap⟩
  ihave %Hl := ownSlice_len $$ Hsl
  wp_auto
  unfold slice.forRange
  try wp_auto
  ihave HI : (∃ (n : Nat) (mv : memberInfo) (us : GoSlice), "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "peer" ∷ peer_ptr ↦ mv ∗
      "peerURLs" ∷ peerURLs_ptr ↦ us ∗ "Hus" ∷ us ↦* (ms.take n).map (·.peerURLsMap') ∗
      "Hucap" ∷ ownSliceCap GoString us (DFrac.own 1) ∗ "%Hn" ∷ ⌜n ≤ ms.length⌝ : IProp GF) $$ [i peer peerURLs]
  · iexists 0, _, _
    iframe
    simp only [List.take_zero, List.map_nil]
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    ipureintro; omega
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
    wp_apply wp_slice_literal (V := GoString) (l := [e.peerURLsMap'])
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    try wp_auto
    wp_apply wp_slice_append $$ [$Hus $Hucap $Hl1] as %us' ⟨Hus, Hucap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists n + 1, _, us'
    rw [show W64 (((n + 1 : Nat) : Int)) = W64 (n : Int) + W64 1 by word, ht, List.map_append]
    iframe
    ipureintro; omega
  · have hc : ¬ sint.Z (W64 (n : Int)) < sint.Z sl.len := by have := Hl.1; have := Hl.2; word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    rw [List.take_of_length_le (by omega)]
    iapply HΦ
    iframe Hus
    iunfold ownCls
    iexists sl
    iframe
end proof

end v3discovery
end EtcdGrove
end Perennial

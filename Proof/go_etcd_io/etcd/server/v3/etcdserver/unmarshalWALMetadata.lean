/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/unmarshalWALMetadata.lean`. On `walMetaEnc id cid`
(`0x08`, `id`'s varint, `0x10`, `cid`'s varint: `walMetaEnc_bytes`) the loop runs two rounds and opens no
group: the invariant is one of three states of `(i, nodeID, clusterID)`: the start `(0, 0, 0)`, after field
1 `(1 + |varintEnc id|, id, 0)`, after field 2 `(len b, id, cid)`. Each round reads a one-byte tag
(field 1 or 2, wire type 0: `walMeta_readTag`) and the field's varint (`walMeta_readVal`); no value is
skipped, so `walMetaSkipFixed` is not called. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.unmarshalWALMetadata
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.walMetaReadVarint
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalMetaBytes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem unmarshalWALMetadata.wp_proof
    (hRead : walMetaReadVarint.spec (GF := GF) (hG := hG)) :
    unmarshalWALMetadata.spec (GF := GF) (hG := hG) := by
  intro b dq id cid
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  obtain ⟨Hbl, Hpos⟩ := Hlen
  rw [walMetaEnc_bytes] at Hbl ⊢
  generalize hv1 : varintEnc (uint.nat id) = v1 at Hbl ⊢
  generalize hv2 : varintEnc (uint.nat cid) = v2 at Hbl ⊢
  have Hlt : ([W8 8] ++ v1 ++ [W8 16] ++ v2).length < 2 ^ 63 := by rw [Hbl]; word
  have Hbn : uint.nat b.len = ([W8 8] ++ v1 ++ [W8 16] ++ v2).length := by rw [Hbl]; word
  simp only [List.length_append, List.length_singleton] at Hlt Hbn
  wp_auto
  ihave HI : (∃ (i nid cl : w64), "i" ∷ i_ptr ↦ i ∗ "nodeID" ∷ nodeID_ptr ↦ nid ∗
      "clusterID" ∷ clusterID_ptr ↦ cl ∗
      "%Hst" ∷ ⌜(uint.nat i = 0 ∧ nid = W64 0 ∧ cl = W64 0) ∨
        (uint.nat i = 1 + v1.length ∧ nid = id ∧ cl = W64 0) ∨
        (uint.nat i = 1 + v1.length + 1 + v2.length ∧ nid = id ∧ cl = cid)⌝ : IProp GF)
      $$ [i nodeID clusterID]
  · iexists W64 0, W64 0, W64 0
    iframe
    ipureintro
    left; exact ⟨rfl, rfl, rfl⟩
  wp_for HI
  rcases Hst with ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
  · -- the start: tag `0x08`, then `id`'s varint
    wp_if_destruct
    · wp_if_destruct
      · exfalso; word
      try wp_auto
      wp_apply (hRead b ([W8 8] ++ v1 ++ [W8 16] ++ v2) dq i 8 (v1 ++ [W8 16] ++ v2)
          (by simp only [hi, List.length_append, List.length_singleton]; omega)
          (by rw [hi, List.drop_zero]
              simp only [List.append_assoc, List.singleton_append]
              exact walMeta_readTag 8 (by decide) _)) $$ [Hb] as Hb
      · iframe; try iframe #
      rw [show W64 (((([W8 8] ++ v1 ++ [W8 16] ++ v2).length : Nat) : Int) - ((v1 ++ [W8 16] ++ v2).length : Nat)) = W64 1 by
        simp only [List.length_append, List.length_singleton]; word]
      try wp_auto
      wp_apply (hRead b ([W8 8] ++ v1 ++ [W8 16] ++ v2) dq (W64 1) (uint.nat id) ([W8 16] ++ v2)
          (by simp only [show uint.nat (W64 1) = 1 from rfl, List.length_append,
                List.length_singleton]; omega)
          (by rw [show uint.nat (W64 1) = 1 from rfl, ← hv1]
              simp only [List.append_assoc, List.singleton_append]
              exact walMeta_readVal id _)) $$ [Hb] as Hb
      · iframe; try iframe #
      rw [walMeta_W64_nat]
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      right; left
      refine ⟨?_, rfl, rfl⟩
      simp only [List.length_append, List.length_singleton]
      word
    · exfalso; word
  · -- after field 1: tag `0x10`, then `cid`'s varint
    have hd : ([W8 8] ++ v1 ++ [W8 16] ++ v2).drop (1 + v1.length) = W8 16 :: v2 := by
      have h1 : 1 + v1.length = ([W8 8] ++ v1).length := by
        simp only [List.length_append, List.length_singleton]
      rw [h1, List.append_assoc ([W8 8] ++ v1), List.drop_left, List.singleton_append]
    wp_if_destruct
    · try simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      wp_if_destruct
      · exfalso; word
      try wp_auto
      wp_apply (hRead b ([W8 8] ++ v1 ++ [W8 16] ++ v2) dq i 16 v2
          (by simp only [hi, List.length_append, List.length_singleton]; omega)
          (by rw [hi, hd]; exact walMeta_readTag 16 (by decide) _)) $$ [Hb] as Hb
      · iframe; try iframe #
      have hi2 : uint.nat (W64 (((([W8 8] ++ v1 ++ [W8 16] ++ v2).length : Nat) : Int) - (v2.length : Nat))) = 2 + v1.length := by
        simp only [List.length_append, List.length_singleton]; word
      try wp_auto
      wp_apply (hRead b ([W8 8] ++ v1 ++ [W8 16] ++ v2) dq (W64 (((([W8 8] ++ v1 ++ [W8 16] ++ v2).length : Nat) : Int) - (v2.length : Nat))) (uint.nat cid) []
          (by rw [hi2]; simp only [List.length_append, List.length_singleton]; omega)
          (by have hd2 : ([W8 8] ++ v1 ++ [W8 16] ++ v2).drop (2 + v1.length) = v2 := by
                have h2 : 2 + v1.length = ([W8 8] ++ v1 ++ [W8 16]).length := by
                  simp only [List.length_append, List.length_singleton]; omega
                rw [h2, List.drop_left]
              rw [hi2, hd2]
              have := walMeta_readVal cid []
              rwa [List.append_nil, hv2] at this)) $$ [Hb] as Hb
      · iframe; try iframe #
      rw [walMeta_W64_nat]
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      right; right
      refine ⟨?_, rfl, rfl⟩
      simp only [List.length_append, List.length_singleton, List.length_nil]
      word
    · exfalso; word
  · -- the end: `i = n`, no group open
    wp_if_destruct
    · exfalso; word
    try rw [ite_eq_right (fun h => Bool.false_ne_true (go.intoVal_inj (of_decide_eq_true h)))]
    try wp_auto
    try rw [ite_eq_left (decide_eq_true rfl)]
    try wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/ActionList__unsafeExecuteInReversedOrder.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ActionList__unsafeExecuteInReversedOrder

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

theorem schema.ActionList.unsafeExecuteInReversedOrder.wp_proof :
    schema.ActionList.unsafeExecuteInReversedOrder.spec (GF := GF) (hG := hG) := by
  intro lg tx acl dq acts I
  wp_start as ⟨Has, HI, #Hun⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Has
  simp only [List.length_map] at Hlen
  wp_auto
  -- `n` actions left to undo, the next at `n - 1`
  ihave Hinv : (∃ n : Nat, "j" ∷ j_ptr ↦ W64 ((n : Int) - 1) ∗ "asl" ∷ as_ptr ↦ acl ∗ "tx" ∷ tx_ptr ↦ GoInterface.ok tx ∗
      "lg" ∷ lg_ptr ↦ lg ∗ "Has" ∷ acl ↦*{dq} acts.map GoInterface.ok ∗ "HI" ∷ I n ∗ "%Hn" ∷ ⌜n ≤ acts.length⌝ ∗
      "HΦ" ∷ (acl ↦*{dq} acts.map GoInterface.ok ∗ I 0 -∗ Φ #()) : IProp GF) $$ [j «as» tx lg Has HI HΦ]
  · iexists acts.length
    have hj : acl.len - W64 1 = W64 ((acts.length : Int) - 1) := by word
    rw [hj]
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hn : n = 0
  · subst hn
    have hc : ¬ sint.Z (W64 0) ≤ sint.Z (W64 (((0 : Nat) : Int) - 1)) := by decide
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    iapply HΦ; iframe
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : W64 (((m + 1 : Nat) : Int) - 1) = W64 (m : Int) := by congr 1; omega
    rw [hm]
    have hc : (0 : Int) ≤ sint.Z (W64 (m : Int)) := by word
    have hlt : sint.Z (W64 (m : Int)) < sint.Z acl.len := by word
    have hc' : sint.Z (W64 0) ≤ sint.Z (W64 (m : Int)) := by word
    simp only [decide_eq_true hc', _root_.decide_true, ↓reduceIte]
    wp_auto
    (try simp only [hc, hlt, and_self, ↓reduceIte])
    have hma : m < acts.length := by omega
    have hsm : (sint.Z (W64 (m : Int))).toNat = m := by word
    wp_apply (wp_load_slice_index (t := action.ty) acl (sint.Z (W64 (m : Int))) (acts.map GoInterface.ok) dq (GoInterface.ok acts[m]) hc) $$ [Has] as Has
    · iframe Has; ipureintro; rw [hsm]; simp [hma]
    (try wp_auto)
    ihave #Hu := Hun $$ %m %acts[m] %(List.getElem?_eq_getElem hma)
    iunfold schema.actionUndoes at Hu
    iunfold schema.actionDoes at Hu
    wp_apply Hu $$ HI as %rev %err ⟨%he, HI⟩
    subst he
    (try wp_auto)
    iapply wp_for_post_do
    (try wp_auto)
    iexists m
    have hs : W64 (m : Int) - W64 1 = W64 ((m : Int) - 1) := by word
    rw [hs]
    iframe
    ipureintro; omega

end proof

end EtcdGrove
end Perennial

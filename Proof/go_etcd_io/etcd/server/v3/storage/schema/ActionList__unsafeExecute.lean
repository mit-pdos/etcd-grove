/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/ActionList__unsafeExecute.lean` (#102 item 11 stage 2, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ActionList__unsafeExecute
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

theorem schema.ActionList.unsafeExecute.wp_proof
    (hRev : schema.ActionList.unsafeExecuteInReversedOrder.spec (GF := GF) (hG := hG)) :
    schema.ActionList.unsafeExecute.spec (GF := GF) (hG := hG) := by
  intro lg tx acl dq acts I U Fails hU
  wp_start as ⟨Has, HI, #Hdo⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Has
  simp only [List.length_map] at Hlen
  wp_auto
  wp_apply (wp_slice_make3 (V := GoInterface) (t := action.ty) (W64 0) acl.len ⟨by decide, by simpa using Hlen.2⟩) as %rsl ⟨Hrsl, Hrcap, -⟩
  (try wp_auto)
  ihave Hinv : (∃ (n : Nat) (rs : GoSlice) (rl : List GoInterfaceOk) (a : GoInterface),
      "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "a" ∷ a_ptr ↦ a ∗ "tx" ∷ tx_ptr ↦ GoInterface.ok tx ∗
      "lg" ∷ lg_ptr ↦ lg ∗ "res" ∷ «$res0_ptr» ↦ GoInterface.nil ∗
      "revertActions" ∷ revertActions_ptr ↦ rs ∗ "Hrs" ∷ rs ↦* rl.map GoInterface.ok ∗
      "Hrcap" ∷ ownSliceCap GoInterface rs (DFrac.own 1) ∗ "%Hrl" ∷ ⌜rl.length = n⌝ ∗
      "#HU" ∷ (□ ∀ (j : Nat) (r : GoInterfaceOk), ⌜rl[j]? = some r⌝ -∗ U j r) ∗
      "Has" ∷ acl ↦*{dq} acts.map GoInterface.ok ∗ "HI" ∷ I n ∗ "%Hn" ∷ ⌜n ≤ acts.length⌝ ∗
      "HΦ" ∷ (∀ err : GoInterface, acl ↦*{dq} acts.map GoInterface.ok ∗
        ((⌜err = GoInterface.nil⌝ ∗ I acts.length) ∨ (⌜err ≠ GoInterface.nil ∧ Fails err⌝ ∗ I 0)) -∗ Φ #err) : IProp GF)
      $$ [i a tx lg «$res0» revertActions Hrsl Hrcap Has HI HΦ]
  · iexists 0, rsl, [], _
    iframe
    isplitr
    · ipureintro; rfl
    isplitl []
    · iintro !> %j %r %h; exfalso; simp at h
    ipureintro; omega
  wp_for Hinv
  by_cases hn : n < acts.length
  · have hc : sint.Z (W64 (n : Int)) < sint.Z acl.len := by word
    simp only [decide_eq_true hc, _root_.decide_true, ↓reduceIte]
    wp_auto
    have h0 : (0 : Int) ≤ sint.Z (W64 (n : Int)) := by word
    (try simp only [h0, hc, and_self, ↓reduceIte])
    have hsm : (sint.Z (W64 (n : Int))).toNat = n := by word
    wp_apply (wp_load_slice_index (t := action.ty) acl (sint.Z (W64 (n : Int))) (acts.map GoInterface.ok) dq (GoInterface.ok acts[n]) h0) $$ [Has] as Has
    · iframe Has; ipureintro; rw [hsm]; simp [hn]
    (try wp_auto)
    ihave #Hd := Hdo $$ %n %acts[n] %(List.getElem?_eq_getElem hn)
    iunfold schema.actionDoes at Hd
    wp_apply Hd $$ HI as %rev %err Hres
    icases Hres with (⟨%he, HI, %r, %hr, #Hr⟩ | ⟨%he, HI, #Hback⟩)
    · subst he hr
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %lit ⟨Hlit, -⟩
      wp_apply wp_slice_append (V := GoInterface) $$ [$Hrs $Hrcap $Hlit] as %rs' ⟨Hrs, Hrcap, -⟩
      (try wp_auto)
      iapply wp_for_post_do
      (try wp_auto)
      iexists n + 1, rs', rl ++ [r], _
      have hw : W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) := by word
      rw [hw]
      iframe
      isplitl [Hrs]
      · simp only [List.map_append, List.map_cons, List.map_nil]; iexact Hrs
      isplitr
      · ipureintro; simp [Hrl]
      isplitl []
      · iintro !> %j %r' %h
        rcases Nat.lt_or_ge j rl.length with hj | hj
        · rw [List.getElem?_append_left hj] at h
          iapply HU $$ %j %r' %h
        · have hjl := (List.getElem?_eq_some_iff.1 h).1
          simp only [List.length_append, List.length_cons, List.length_nil] at hjl
          have hje : j = rl.length := by omega
          subst hje
          simp at h
          subst h
          rw [Hrl]
          iexact Hr
      ipureintro; omega
    · cases err with
      | nil => exact absurd rfl he.1
      | ok e =>
      (try wp_auto)
      iclear Hd
      wp_method_call
      wp_call
      (try wp_auto)
      wp_apply (hRev lg tx rs (DFrac.own 1) rl I) $$ [Hrs HI] as ⟨Hrs, HI⟩
      · rw [Hrl]
        iframe Hrs HI
        iintro !> %j %r %h
        have hj := (List.getElem?_eq_some_iff.1 h).1
        ihave #Hu := HU $$ %j %r %h
        iapply Hback $$ %j %r %(by omega) Hu
      (try wp_auto)
      iapply wp_for_post_return
      (try wp_auto)
      iapply HΦ
      iframe Has
      iright
      iframe HI
      ipureintro; exact he
  · have hc : ¬ sint.Z (W64 (n : Int)) < sint.Z acl.len := by word
    simp only [decide_eq_false hc]
    try simp
    try rw [if_neg false_neq_true]
    (try wp_auto)
    have hnl : n = acts.length := by omega
    subst hnl
    iapply HΦ
    iframe Has
    ileft
    iframe HI
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial

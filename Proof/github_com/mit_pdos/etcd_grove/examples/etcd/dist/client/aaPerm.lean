/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaPerm.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPerm
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem aaPerm.wp_proof : aaPerm.spec (GF := GF) (hG := hG) := by
  intro r role ps
  wp_start as #Hrep
  iunfold authReplyAt at Hrep
  icases Hrep with ⟨%sl, %pl, #Hf, #Hsl, %Hpl, #Hps⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  by_cases hl : sl.len = W64 1
  · obtain ⟨p, rfl⟩ : ∃ p, pl = [p] := List.length_eq_one_iff.1 (by rw [Hlen.1, hl]; decide)
    obtain ⟨⟨ty, key, re⟩, rfl⟩ : ∃ w, ps = [w] := List.length_eq_one_iff.1 Hpl.symm
    ihave #Hp : permReplyAt p ⟨ty, key, re⟩ $$ []
    · isimp only [List.zip_cons_cons, List.zip_nil_right] at Hps
      icases Hps with ⟨#Hp, -⟩
      iexact Hp
    iunfold permReplyAt at Hp
    icases Hp with ⟨%ks, %es, #Hty, #Hkf, #Hk, #Hef, #He⟩
    simp only [hl, _root_.decide_true]
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [hl]; decide))]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ _ p (by decide) $$ [] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    by_cases h1 : ty = W32 2
    · simp only [h1, _root_.decide_true]
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [hl]; decide))]
      wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ _ p (by decide) $$ [] as -
      · iframe #; ipureintro; rfl
      (try wp_auto)
      wp_apply wp_bytes_to_string ks key DFrac.discard $$ [$Hk] as -
      (try wp_auto)
      by_cases h2 : key = go!"au/"
      · simp only [h2, _root_.decide_true]
        (try wp_auto)
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by rw [hl]; decide))]
        wp_apply wp_load_slice_index sl (sint.Z (W64 0)) _ _ p (by decide) $$ [] as -
        · iframe #; ipureintro; rfl
        (try wp_auto)
        wp_apply wp_bytes_to_string es re DFrac.discard $$ [$He] as -
        (try wp_auto)
        iapply HΦ
        ipureintro
        simp [etcd_dist_client.aaPerm, h1, h2]
      · simp only [h2, _root_.decide_false]
        (try wp_auto)
        iapply HΦ
        ipureintro
        refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
        simp only [etcd_dist_client.aaPerm, List.cons.injEq, auth.PermW.mk.injEq] at h
        exact absurd h.1.2.1 h2
    · simp only [h1, _root_.decide_false]
      (try wp_auto)
      iapply HΦ
      ipureintro
      refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
      simp only [etcd_dist_client.aaPerm, List.cons.injEq, auth.PermW.mk.injEq] at h
      exact absurd h.1.1 h1
  · have hne : ps ≠ [etcd_dist_client.aaPerm] := fun h => hl (by
      have h1 := Hlen.1; rw [Hpl, h] at h1; simp only [List.length_singleton] at h1; word)
    simp only [hl, _root_.decide_false]
    (try wp_auto)
    iapply HΦ
    ipureintro
    simp [hne]

end proof

end etcd_dist_client
end EtcdGrove
end Perennial

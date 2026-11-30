/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Init0`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Init0
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Init0Laws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem Init0.wp_proof : Init0.spec (GF := GF) (hG := hG) := by
  intro cp cfg
  wp_start as ⟨#Hc, %Hb⟩
  iapply wp_fupd
  ihave #Hc0 := Hc
  iunfold configRO at Hc0
  icases Hc0 with ⟨%gc, #Hcp, #Hsrv, %Hcf⟩
  iunfold strsRO at Hsrv
  ihave %Hlen := ownSlice_len $$ Hsrv
  iStructNamed Hcp
  wp_auto
  wp_apply wp_slice_make2 (V := w64) gc.Server'.len $$ [] as %slCT ⟨HCT, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := w64) gc.Server'.len $$ [] as %slVT ⟨HVT, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := GoString) gc.Server'.len $$ [] as %slVF ⟨HVF, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := GoSlice) gc.Server'.len $$ [] as %slLog ⟨HLog, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := GoSlice) gc.Server'.len $$ [] as %slSnap ⟨HSnap, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := w64) gc.Server'.len $$ [] as %slBase ⟨HBase, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := GoString) gc.Server'.len $$ [] as %slRole ⟨HRole, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := w64) gc.Server'.len $$ [] as %slCI ⟨HCI, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := w64) gc.Server'.len $$ [] as %slLA ⟨HLA, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := Bool) gc.Server'.len $$ [] as %slTr ⟨HTr, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := G.Confirmed) gc.Server'.len $$ [] as %slCf ⟨HCf, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := Loc) gc.Server'.len $$ [] as %slUndo ⟨HUndo, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := GoSlice) gc.Server'.len $$ [] as %slDone ⟨HDone, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := Loc) gc.Server'.len $$ [] as %slPend ⟨HPend, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := w64) gc.Server'.len $$ [] as %slSrv ⟨HSrv, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_make2 (V := w64) gc.Server'.len $$ [] as %slJunk ⟨HJunk, -⟩
  · ipureintro; exact Hlen.2
  try wp_auto
  dsimp only
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %bp ⟨Hboot, -⟩
  generalize hbs : slice.mk bp _ _ = boot
  clear hbs
  ipersist Hboot
  try wp_auto
  ihave IH : iprop(∃ (kk : w64), "k" ∷ k_ptr ↦ kk ∗
      "HCT" ∷ slCT ↦* (List.replicate (sint.nat kk) (W64 1) ++
        List.replicate (sint.nat gc.Server'.len - sint.nat kk) (zero_val w64)) ∗
      "HVF" ∷ slVF ↦* (List.replicate (sint.nat kk) gc.Nil' ++
        List.replicate (sint.nat gc.Server'.len - sint.nat kk) (zero_val GoString)) ∗
      "HLog" ∷ slLog ↦* (List.replicate (sint.nat kk) boot ++
        List.replicate (sint.nat gc.Server'.len - sint.nat kk) (zero_val GoSlice)) ∗
      "HRole" ∷ slRole ↦* (List.replicate (sint.nat kk) follower ++
        List.replicate (sint.nat gc.Server'.len - sint.nat kk) (zero_val GoString)) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z kk ∧ sint.Z kk ≤ sint.Z gc.Server'.len⌝) $$ [k HCT HVF HLog HRole]
  · iexists _
    rw [show sint.nat (W64 0) = 0 from rfl]
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero]
    iframe
    ipureintro; word
  wp_for IH
  simp only [decide_eq_true_eq]
  by_cases hlt : sint.Z kk < sint.Z gc.Server'.len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    wp_auto
    ihave %LHCT := ownSlice_len $$ HCT
    ihave %LHVF := ownSlice_len $$ HVF
    ihave %LHLog := ownSlice_len $$ HLog
    ihave %LHRole := ownSlice_len $$ HRole
    simp only [List.length_append, List.length_replicate] at LHCT LHVF LHLog LHRole
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z kk ∧ sint.Z kk < sint.Z slCT.len by constructor <;> word))]
    wp_apply wp_store_slice_index slCT (sint.Z kk) _ (W64 1) $$ [HCT] as HCT
    · iframe HCT; ipureintro; simp only [List.length_append, List.length_replicate]; word
    try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z kk ∧ sint.Z kk < sint.Z slVF.len by constructor <;> word))]
    wp_apply wp_store_slice_index slVF (sint.Z kk) _ gc.Nil' $$ [HVF] as HVF
    · iframe HVF; ipureintro; simp only [List.length_append, List.length_replicate]; word
    try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z kk ∧ sint.Z kk < sint.Z slLog.len by constructor <;> word))]
    wp_apply wp_store_slice_index slLog (sint.Z kk) _ boot $$ [HLog] as HLog
    · iframe HLog; ipureintro; simp only [List.length_append, List.length_replicate]; word
    try wp_auto
    rw [show github_com.hashicorp.raft.examples.antithesis.check.Follower = #follower from rfl]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z kk ∧ sint.Z kk < sint.Z slRole.len by constructor <;> word))]
    wp_apply wp_store_slice_index slRole (sint.Z kk) _ follower $$ [HRole] as HRole
    · iframe HRole; ipureintro; simp only [List.length_append, List.length_replicate]; word
    try wp_auto
    wp_for_post
    iframe
    iexists (kk + W64 1)
    have hn : sint.nat (kk + W64 1) = sint.nat kk + 1 := by word
    have hz : (sint.Z kk).toNat = sint.nat kk := rfl
    have hkn : sint.nat kk < sint.nat gc.Server'.len := by word
    rw [hz, hn]; simp only [Init0_set _ _ _ _ hkn]
    iframe; ipureintro; word
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    try wp_auto
    have hkk : sint.nat kk = sint.nat gc.Server'.len := by word
    rw [hkk, Nat.sub_self]; simp only [List.replicate_zero, List.append_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    try wp_auto
    ipersist HCT; ipersist HVT; ipersist HVF; ipersist HLog; ipersist HSnap; ipersist HBase
    ipersist HRole; ipersist HCI; ipersist HLA; ipersist HTr; ipersist HCf; ipersist HUndo; ipersist HDone
    ipersist HPend; ipersist HSrv; ipersist HJunk
    imodintro
    ihave #HbL : iprop(logRO boot [{ term := 1, type := go!"config", value := cfg.nil }]) $$ []
    · iunfold logRO; iexists _; isplit
      · iexact Hboot
      ipureintro
      exact .cons ⟨rfl, rfl, Hcf.1⟩ .nil
    iapply HΦ
    iunfold stateOwn
    iexists _
    iframe «$r0»
    iunfold stateFields
    unfold init0
    dsimp only
    rw [Hlen.1]
    isplit
    · iexact Hc
    isplit
    · iapply Init0_ints _ _ (W64 1) 1 rfl; iexact HCT
    isplit
    · iapply Init0_ints _ _ (zero_val w64) 0 rfl; iexact HVT
    isplit
    · iunfold strsRO; rw [← Hcf.1]; iexact HVF
    isplit
    · iunfold logsRO; iexists _; isplit
      · iexact HLog
      iapply Init0_rep; iexact HbL
    isplit
    · iunfold logsRO; iexists _; isplit
      · iexact HSnap
      iapply Init0_rep; iapply Init0_logNil
    isplit
    · iapply Init0_ints _ _ (zero_val w64) 0 rfl; iexact HBase
    isplit
    · iunfold strsRO; iexact HRole
    isplit
    · iapply Init0_ints _ _ (zero_val w64) 0 rfl; iexact HCI
    isplit
    · iapply Init0_ints _ _ (zero_val w64) 0 rfl; iexact HLA
    isplit
    · iunfold boolsRO; iexact HTr
    isplit
    · iunfold confirmedsRO; iexists _; isplit
      · iexact HCf
      ipureintro; exact Init0_rel _ _ _ ⟨rfl, rfl⟩ _
    isplit
    · iapply Init0_factsNil
    isplit
    · iapply Init0_votesNil
    isplit
    · iapply Init0_leadersNil
    isplit
    · iapply Init0_termLogsNil
    isplit
    · ipureintro; rfl
    isplit
    · iapply Init0_strsNil
    isplit
    · iunfold undosRO; iexists _; isplit
      · iexact HUndo
      iapply Init0_rep; iapply Init0_undoNone
    isplit
    · iunfold doneRO; iexists _; isplit
      · iexact HDone
      iapply Init0_rep; iapply Init0_doneItemsNil
    isplit
    · iunfold pendingRO; iexists _; isplit
      · iexact HPend
      iapply Init0_rep; iapply Init0_pendingNone
    isplit
    · iapply Init0_logNil
    isplit
    · iapply Init0_termIntsNil
    isplit
    · iapply Init0_ints _ _ (zero_val w64) 0 rfl; iexact HSrv
    isplit
    · iapply Init0_strsNil
    isplit
    · iapply Init0_strsNil
    isplit
    · iapply Init0_ints _ _ (zero_val w64) 0 rfl; iexact HJunk
    ipureintro; simp only [State.Wf, List.length_replicate]; rw [← Hlen.1]; simp

end proof

end HraftCheck
end EtcdGrove
end Perennial

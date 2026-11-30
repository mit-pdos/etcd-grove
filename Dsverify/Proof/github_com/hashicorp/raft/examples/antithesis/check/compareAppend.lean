/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `compareAppend`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.compareAppend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.cmpInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.cmpStr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.compareEntries
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws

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

theorem compareAppend.wp_proof (wp_cmpInt : cmpInt.spec (GF := GF) (hG := hG))
    (wp_cmpStr : cmpStr.spec (GF := GF) (hG := hG))
    (wp_compareEntries : compareEntries.spec (GF := GF) (hG := hG)) :
    compareAppend.spec (GF := GF) (hG := hG) := by
  intro ga a gb b
  wp_start as ⟨Ha, Hb⟩
  iunfold factRO at Ha Hb
  icases Ha with ⟨%ha, #Hae⟩
  icases Hb with ⟨%hb, #Hbe⟩
  wp_auto
  wp_apply wp_cmpInt as %c0 %Hc0
  rw [ha.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1] at Hc0
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hk : cmpInt a.commit b.commit ≠ 0 := by rw [← Hc0]; intro h; apply Hif; word
    try wp_auto
    iapply HΦ; ipureintro
    simp only [HraftCheck.compareAppend]
    rw [if_pos hk]; exact Hc0
  have hz0 : cmpInt a.commit b.commit = 0 := by rw [← Hc0]; word
  try wp_auto
  wp_apply wp_cmpStr as %c1 %Hc1
  rw [ha.2.2.1, hb.2.2.1] at Hc1
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hk : cmpStr a.dst b.dst ≠ 0 := by rw [← Hc1]; intro h; apply Hif; word
    try wp_auto
    iapply HΦ; ipureintro
    simp only [HraftCheck.compareAppend]
    rw [if_neg (fun h => h hz0), if_pos hk]; exact Hc1
  have hz1 : cmpStr a.dst b.dst = 0 := by rw [← Hc1]; word
  try wp_auto
  wp_apply wp_compareEntries $$ [Hae Hbe] as %c2 %Hc2
  · iframe Hae Hbe
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hk : compareEntries a.entries b.entries ≠ 0 := by rw [← Hc2]; intro h; apply Hif; word
    try wp_auto
    iapply HΦ; ipureintro
    simp only [HraftCheck.compareAppend]
    rw [if_neg (fun h => h hz0), if_neg (fun h => h hz1), if_pos hk]; exact Hc2
  have hz2 : compareEntries a.entries b.entries = 0 := by rw [← Hc2]; word
  try wp_auto
  wp_apply wp_cmpInt as %c3 %Hc3
  rw [ha.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.1] at Hc3
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hk : cmpInt a.prevLogIndex b.prevLogIndex ≠ 0 := by rw [← Hc3]; intro h; apply Hif; word
    try wp_auto
    iapply HΦ; ipureintro
    simp only [HraftCheck.compareAppend]
    rw [if_neg (fun h => h hz0), if_neg (fun h => h hz1), if_neg (fun h => h hz2), if_pos hk]; exact Hc3
  have hz3 : cmpInt a.prevLogIndex b.prevLogIndex = 0 := by rw [← Hc3]; word
  try wp_auto
  wp_apply wp_cmpInt as %c4 %Hc4
  rw [ha.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1] at Hc4
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hk : cmpInt a.prevLogTerm b.prevLogTerm ≠ 0 := by rw [← Hc4]; intro h; apply Hif; word
    try wp_auto
    iapply HΦ; ipureintro
    simp only [HraftCheck.compareAppend]
    rw [if_neg (fun h => h hz0), if_neg (fun h => h hz1), if_neg (fun h => h hz2), if_neg (fun h => h hz3), if_pos hk]; exact Hc4
  have hz4 : cmpInt a.prevLogTerm b.prevLogTerm = 0 := by rw [← Hc4]; word
  try wp_auto
  wp_apply wp_cmpStr as %c5 %Hc5
  rw [ha.2.1, hb.2.1] at Hc5
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hk : cmpStr a.src b.src ≠ 0 := by rw [← Hc5]; intro h; apply Hif; word
    try wp_auto
    iapply HΦ; ipureintro
    simp only [HraftCheck.compareAppend]
    rw [if_neg (fun h => h hz0), if_neg (fun h => h hz1), if_neg (fun h => h hz2), if_neg (fun h => h hz3), if_neg (fun h => h hz4), if_pos hk]; exact Hc5
  have hz5 : cmpStr a.src b.src = 0 := by rw [← Hc5]; word
  try wp_auto
  wp_apply wp_cmpInt as %c6 %Hc6
  rw [ha.2.2.2.1, hb.2.2.2.1] at Hc6
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hk : cmpInt a.term b.term ≠ 0 := by rw [← Hc6]; intro h; apply Hif; word
    try wp_auto
    iapply HΦ; ipureintro
    simp only [HraftCheck.compareAppend]
    rw [if_neg (fun h => h hz0), if_neg (fun h => h hz1), if_neg (fun h => h hz2), if_neg (fun h => h hz3), if_neg (fun h => h hz4), if_neg (fun h => h hz5), if_pos hk]; exact Hc6
  have hz6 : cmpInt a.term b.term = 0 := by rw [← Hc6]; word
  try wp_auto
  wp_apply wp_cmpStr as %c7 %Hc7
  rw [ha.1, hb.1] at Hc7
  try wp_auto
  iapply HΦ; ipureintro
  simp only [HraftCheck.compareAppend]
  rw [if_neg (fun h => h hz0), if_neg (fun h => h hz1), if_neg (fun h => h hz2), if_neg (fun h => h hz3), if_neg (fun h => h hz4), if_neg (fun h => h hz5), if_neg (fun h => h hz6)]; exact Hc7

end proof

end HraftCheck
end EtcdGrove
end Perennial

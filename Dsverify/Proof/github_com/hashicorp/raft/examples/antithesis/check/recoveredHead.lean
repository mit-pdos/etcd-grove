/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `recoveredHead`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.recoveredHead
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__voteTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__voteFor
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootSnapIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootSnapTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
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

theorem recoveredHead.wp_proof (wp_term : Event.term.spec (GF := GF) (hG := hG))
    (wp_voteTerm : Event.voteTerm.spec (GF := GF) (hG := hG))
    (wp_voteFor : Event.voteFor.spec (GF := GF) (hG := hG))
    (wp_BootSnapIndex : BootSnapIndex.spec (GF := GF) (hG := hG))
    (wp_BootSnapTerm : BootSnapTerm.spec (GF := GF) (hG := hG))
    (wp_At : At.spec (GF := GF) (hG := hG)) :
    recoveredHead.spec (GF := GF) (hG := hG) := by
  intro e ev t vt vf snl sn b
  wp_start as ⟨#He, #Hsn, %Hr⟩
  ihave %Hsnl := logRO_len snl sn $$ Hsn
  cases h1 : ev.term_ with
  | error _ => simp [HraftCheck.recoveredHead, h1] at Hr
  | ok x1 =>
  simp only [HraftCheck.recoveredHead, h1, ok_bind] at Hr
  wp_auto
  wp_apply wp_term e ev x1 $$ [He] as %w1 %Hw1
  · iframe He; ipureintro; exact h1
  try wp_auto
  wp_if_destruct
  rotate_left
  · have : (x1 != sint.Z t) = true := by rw [← Hw1]; simp; intro h; apply Hif; word
    rw [if_pos this] at Hr; cases Hr
    try wp_auto
    iapply HΦ; itrivial
  have hx1 : (x1 != sint.Z t) = false := by rw [← Hw1]; simp [Hif]
  rw [if_neg (by simp [hx1])] at Hr
  cases h2 : ev.voteTerm_ with
  | error _ => simp [h2] at Hr
  | ok x2 =>
  simp only [h2, ok_bind] at Hr
  try wp_auto
  wp_apply wp_voteTerm e ev x2 $$ [He] as %w2 %Hw2
  · iframe He; ipureintro; exact h2
  try wp_auto
  wp_if_destruct
  rotate_left
  · have : (x2 != sint.Z vt) = true := by rw [← Hw2]; simp; intro h; apply Hif; word
    rw [if_pos this] at Hr; cases Hr
    try wp_auto
    iapply HΦ; itrivial
  have hx2 : (x2 != sint.Z vt) = false := by rw [← Hw2]; simp [Hif]
  rw [if_neg (by simp [hx2])] at Hr
  cases h3 : ev.voteFor_ with
  | error _ => simp [h3] at Hr
  | ok x3 =>
  simp only [h3, ok_bind] at Hr
  try wp_auto
  wp_apply wp_voteFor e ev x3 $$ [He]
  · iframe He; ipureintro; exact h3
  try wp_auto
  wp_if_destruct
  rotate_left
  · have : (x3 != vf) = true := by simp; exact Hif
    rw [if_pos this] at Hr; cases Hr
    try wp_auto
    iapply HΦ; itrivial
  rw [if_neg (by simp [Hif])] at Hr
  cases h4 : bootSnapIndex ev with
  | error _ => simp [h4] at Hr
  | ok x4 =>
  simp only [h4, ok_bind] at Hr
  try wp_auto
  wp_apply wp_BootSnapIndex e ev x4 $$ [He] as %w4 %Hw4
  · iframe He; ipureintro; exact h4
  try wp_auto
  wp_if_destruct
  rotate_left
  · have : (x4 != (sn.length : Int)) = true := by rw [← Hw4, ← Hsnl]; simp; intro h; apply Hif; word
    rw [if_pos this] at Hr; cases Hr
    try wp_auto
    iapply HΦ; itrivial
  have hx4 : (x4 != (sn.length : Int)) = false := by rw [← Hw4, ← Hsnl]; simp [Hif]
  rw [if_neg (by simp [hx4])] at Hr
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_if_destruct
  · have hpos : sn.length > 0 := by have := Hif; rw [h0, Hsnl] at this; omega
    simp only [hpos, _root_.decide_true, pure_ok, andM_ok_true] at Hr
    cases h5 : bootSnapTerm ev with
    | error _ => simp [h5] at Hr
    | ok x5 =>
    cases h6 : atE sn sn.length with
    | error _ => simp [h5, h6] at Hr
    | ok x6 =>
    simp only [h5, h6, ok_bind] at Hr
    try wp_auto
    wp_apply wp_BootSnapTerm e ev x5 $$ [He] as %w5 %Hw5
    · iframe He; ipureintro; exact h5
    try wp_auto
    wp_apply wp_At snl sn snl.len x6 $$ [Hsn] as %g6 %Hg6
    · iframe Hsn; ipureintro; rw [Hsnl]; exact h6
    try wp_auto
    wp_if_destruct
    · have : (x5 != x6.term) = false := by rw [← Hw5, ← Hg6.1]; simp [Hif]
      rw [this] at Hr; simp at Hr; cases Hr
      try wp_auto
      iapply HΦ; itrivial
    · have : (x5 != x6.term) = true := by rw [← Hw5, ← Hg6.1]; simp; intro h; apply Hif; word
      rw [this] at Hr; simp at Hr; cases Hr
      try wp_auto
      iapply HΦ; itrivial
  · have hpos : ¬ sn.length > 0 := by have := Hif; rw [h0, Hsnl] at this; omega
    simp only [hpos, decide_false, pure_ok, andM_ok_false] at Hr
    simp at Hr; cases Hr
    try wp_auto
    iapply HΦ; itrivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

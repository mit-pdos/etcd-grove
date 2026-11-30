/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.Role_`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Role_
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__role
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__BecomeFollower
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__TimeoutNow
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__BecomeCandidate
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__BecomeLeader
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws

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

theorem State.Role_.wp_proof (wp_Has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_role : Event.role.spec (GF := GF) (hG := hG))
    (wp_BecomeFollower : State.BecomeFollower.spec (GF := GF) (hG := hG))
    (wp_TimeoutNow : State.TimeoutNow.spec (GF := GF) (hG := hG))
    (wp_BecomeCandidate : State.BecomeCandidate.spec (GF := GF) (hG := hG))
    (wp_BecomeLeader : State.BecomeLeader.spec (GF := GF) (hG := hG)) :
    State.Role_.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hr⟩
  obtain ⟨hbf, hr⟩ := Hr
  have hbd := hbf.bounded
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  wp_auto
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
  try wp_auto
  wp_apply wp_Has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  unfold State.role_ at hr
  cases hrd : s.ready.has n
  · simp only [hrd, Bool.not_false, ite_true] at hr
    cases hr
    try wp_auto
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    try wp_auto
    iapply HΦ
    simp only [succOwn]
    iframe Hq
  simp only [hrd, Bool.not_true, Bool.false_eq_true, ite_false] at hr
  cases hk : s.idx n with
  | error _ => simp [hk] at hr
  | ok k =>
  cases hro : ev.role_ with
  | error _ => simp [hk, hro] at hr
  | ok r =>
  simp only [hk, hro, ok_bind] at hr
  try wp_auto
  wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
  · iframe Hs; ipureintro; exact hk
  obtain ⟨hwk, hkl⟩ := Hwk
  have hk0 : 0 ≤ sint.Z wk := by omega
  have hkn : sint.nat wk = k := by have := hwk; word
  subst hkn
  try wp_auto
  wp_apply wp_role e ev r $$ [He]
  · iframe He; ipureintro; exact hro
  try wp_auto
  have hkb : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨hk0, by omega⟩
  wp_if_destruct
  · simp only [beq_self_eq_true, ite_true] at hr; cases hr
    try wp_auto
    wp_apply wp_BecomeFollower p s wk $$ [Hs] as %q Hq
    · iframe Hs; ipureintro; exact hkb
    try wp_auto
    iapply HΦ
    simp only [succOwn]; iframe Hq
  have h1 : (r == go!"follower") = false := by simpa using Hif
  rw [h1] at hr; simp only [Bool.false_eq_true, ite_false] at hr
  try wp_auto
  wp_if_destruct
  · simp only [beq_self_eq_true, ite_true] at hr
    try wp_auto
    rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
    try wp_auto
    wp_apply wp_Has g.Tn' s.tn n $$ [HTn]
    · iexact HTn
    cases htn : s.tn.has n
    · simp only [htn, Bool.false_eq_true, ite_false] at hr; cases hr
      try wp_auto
      wp_apply wp_BecomeCandidate p s wk $$ [Hs] as %q Hq
      · iframe Hs; ipureintro; exact hkb
      try wp_auto
      iapply HΦ
      simp only [succOwn]; iframe Hq
    · simp only [htn, ite_true] at hr; cases hr
      try wp_auto
      wp_apply wp_TimeoutNow p s wk $$ [Hs] as %q %ok Hq
      · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, hbd⟩
      try wp_auto
      iapply HΦ
      iexact Hq
  have h2 : (r == go!"candidate") = false := by simpa using Hif
  rw [h2] at hr; simp only [Bool.false_eq_true, ite_false] at hr
  try wp_auto
  wp_if_destruct
  · simp only [beq_self_eq_true, ite_true] at hr; cases hr
    try wp_auto
    wp_apply wp_BecomeLeader p s wk $$ [Hs] as %q %ok Hq
    · iframe Hs; ipureintro; exact ⟨hkb.1, hkb.2, hbd⟩
    try wp_auto
    iapply HΦ
    iexact Hq
  have h3 : (r == go!"leader") = false := by simpa using Hif
  rw [h3] at hr; simp only [Bool.false_eq_true, ite_false] at hr; cases hr
  try wp_auto
  wp_apply wp_clone p s $$ [Hs] as %q Hq
  · iexact Hs
  try wp_auto
  iapply HΦ
  simp only [succOwn]
  iframe Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

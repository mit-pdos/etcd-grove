/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `State.Bind` (B 554-566):
the dispatch on the report's `e` to the binding's actions.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Bind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Boot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__StableSet
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LogStore
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LogDelete
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Role_
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Send
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Reply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Return
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__FsmApply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapStore
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__node
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
set_option linter.unusedSimpArgs false
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem State.Bind.wp_proof
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_node : Event.node.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_Boot : State.Boot.spec (GF := GF) (hG := hG))
    (wp_StableSet : State.StableSet.spec (GF := GF) (hG := hG))
    (wp_LogStore : State.LogStore.spec (GF := GF) (hG := hG))
    (wp_LogDelete : State.LogDelete.spec (GF := GF) (hG := hG))
    (wp_Role_ : State.Role_.spec (GF := GF) (hG := hG))
    (wp_Send : State.Send.spec (GF := GF) (hG := hG))
    (wp_Reply : State.Reply.spec (GF := GF) (hG := hG))
    (wp_Return : State.Return.spec (GF := GF) (hG := hG))
    (wp_FsmApply : State.FsmApply.spec (GF := GF) (hG := hG))
    (wp_SnapStore : State.SnapStore.spec (GF := GF) (hG := hG)) :
    State.Bind.spec (GF := GF) (hG := hG) := by
  intro p s e ev o
  wp_start as ⟨#Hs, #He, %HBd, %Ho⟩
  unfold State.bind at Ho
  obtain ⟨x0, hx0, Ho⟩ := bind_ok Ho
  wp_auto
  wp_apply wp_e e ev x0 $$ [He]
  · iframe He; ipureintro; exact hx0
  try wp_auto
  by_cases h_boot : x0 = go!"boot"
  · subst h_boot
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_Boot p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_boot, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_boot
  by_cases h_stableSet : x0 = go!"stable.set"
  · subst h_stableSet
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_StableSet p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_stableSet, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_stableSet
  by_cases h_logStore : x0 = go!"log.store"
  · subst h_logStore
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_LogStore p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_logStore, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_logStore
  by_cases h_logDelete : x0 = go!"log.delete"
  · subst h_logDelete
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_LogDelete p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_logDelete, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_logDelete
  by_cases h_role_ : x0 = go!"role"
  · subst h_role_
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_Role_ p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_role_, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_role_
  by_cases h_send : x0 = go!"rpc.send"
  · subst h_send
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_Send p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_send, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_send
  by_cases h_reply : x0 = go!"rpc.reply"
  · subst h_reply
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_Reply p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_reply, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_reply
  by_cases h_return_ : x0 = go!"rpc.return"
  · subst h_return_
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · try wp_auto
      wp_apply wp_Return p s e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_return_, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_return_
  by_cases h_fsmApply : x0 = go!"fsm.apply"
  · subst h_fsmApply
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_FsmApply p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_fsmApply, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_fsmApply
  by_cases h_snapStore : x0 = go!"snap.store"
  · subst h_snapStore
    simp only [beq_self_eq_true, ite_true] at Ho
    wp_if_destruct
    · obtain ⟨x, hx, Ho⟩ := bind_ok Ho
      try wp_auto
      wp_apply wp_node e ev x $$ [He]
      · iframe He; ipureintro; exact hx
      try wp_auto
      wp_apply wp_SnapStore p s x e ev o $$ [Hs He] as %q %ok Hsucc
      · iframe Hs He; ipureintro; exact ⟨HBd, by simpa using Ho⟩
      try wp_auto
      iapply HΦ; iexact Hsucc
    · exact absurd rfl Hif
  simp only [beq_of_ne' h_snapStore, Bool.false_eq_true, ite_false] at Ho
  wp_if_destruct
  · exact absurd rfl h_snapStore
  wp_if_destruct
  · -- `rpc.fail`
    simp only [beq_self_eq_true, Bool.true_or, ite_true] at Ho
    cases Ho
    try wp_auto
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    try wp_auto
    iapply HΦ $$ %q %true; iunfold succOwn; isplitr; · ipureintro; rfl
    iexact Hq
  have h1 : ¬ x0 = go!"rpc.fail" := by simpa using Hif
  wp_if_destruct
  · simp only [beq_of_ne' h1, beq_self_eq_true, Bool.or_true, ite_true] at Ho
    cases Ho
    try wp_auto
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    try wp_auto
    iapply HΦ $$ %q %true; iunfold succOwn; isplitr; · ipureintro; rfl
    iexact Hq
  have h2 : ¬ x0 = go!"rpc.recv" := by simpa using Hif
  simp only [beq_of_ne' h1, beq_of_ne' h2, Bool.or_false, Bool.false_eq_true, ite_false] at Ho
  cases Ho
  try wp_auto
  iapply HΦ; iunfold succOwn; ipureintro; rfl

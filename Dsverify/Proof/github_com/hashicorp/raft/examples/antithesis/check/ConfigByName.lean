/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `ConfigByName`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.ConfigByName
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.NewConfig
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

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

theorem ConfigByName.wp_proof (wp_NewConfig : NewConfig.spec (GF := GF) (hG := hG)) :
    ConfigByName.spec (GF := GF) (hG := hG) := by
  intro name
  wp_start
  iapply wp_fupd
  wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl3 ⟨Hsl3, -⟩
  imod ownSlice_persist $$ Hsl3 with #Hsl3
  try wp_auto
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl5 ⟨Hsl5, -⟩
  imod ownSlice_persist $$ Hsl5 with #Hsl5
  try wp_auto
  unfold configByName
  by_cases h0 : name = go!"RaftBinding.cfg"
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), decide_eq_true h0]
    try wp_auto
    wp_apply wp_NewConfig _ _ [] true true $$ [Hsl3] as %p #Hp
    · iunfold strsRO; iframe Hsl3; ipureintro; simp
    try wp_auto
    imodintro
    iapply HΦ
    simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl,
      List.set_cons_succ, List.set_cons_zero]
    iunfold configPtrRO
    iexact Hp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), decide_eq_false h0]
  try wp_auto
  by_cases h1 : name = go!"RaftBinding5.cfg"
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), decide_eq_true h1]
    try wp_auto
    wp_apply wp_NewConfig _ _ [] true true $$ [Hsl5] as %p #Hp
    · iunfold strsRO; iframe Hsl5; ipureintro; simp
    try wp_auto
    imodintro
    iapply HΦ
    simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl,
      List.set_cons_succ, List.set_cons_zero]
    iunfold configPtrRO
    iexact Hp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), decide_eq_false h1]
  try wp_auto
  by_cases h2 : name = go!"RaftBindingNoPV.cfg"
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), decide_eq_true h2]
    try wp_auto
    wp_apply wp_NewConfig _ _ [] false true $$ [Hsl3] as %p #Hp
    · iunfold strsRO; iframe Hsl3; ipureintro; simp
    try wp_auto
    imodintro
    iapply HΦ
    simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl,
      List.set_cons_succ, List.set_cons_zero]
    iunfold configPtrRO
    iexact Hp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2), decide_eq_false h2]
  try wp_auto
  by_cases h3 : name = go!"RaftBindingNoPV5.cfg"
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), decide_eq_true h3]
    try wp_auto
    wp_apply wp_NewConfig _ _ [] false true $$ [Hsl5] as %p #Hp
    · iunfold strsRO; iframe Hsl5; ipureintro; simp
    try wp_auto
    imodintro
    iapply HΦ
    simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, show sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 from rfl,
      List.set_cons_succ, List.set_cons_zero]
    iunfold configPtrRO
    iexact Hp
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3), decide_eq_false h3]
  try wp_auto
  imodintro
  iapply HΦ
  iunfold configPtrRO
  ipureintro; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial

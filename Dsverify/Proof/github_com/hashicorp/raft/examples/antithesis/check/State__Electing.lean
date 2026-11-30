/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `State.Electing`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Electing
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__key
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__value
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Scalar__int
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.GCLaws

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

theorem State.Electing.wp_proof
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_key : Event.key.spec (GF := GF) (hG := hG))
    (wp_Has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_value : Event.value.spec (GF := GF) (hG := hG))
    (wp_int : Scalar.int.spec (GF := GF) (hG := hG)) :
    State.Electing.spec (GF := GF) (hG := hG) := by
  intro p s n e ev b
  wp_start as ⟨#Hs, #He, %Hbd, %Ho⟩
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  unfold State.electing at Ho
  obtain ⟨x1, hx1, h1t, h1f⟩ := andM_ok Ho
  obtain ⟨se, hse, hx1⟩ := bind_ok hx1
  simp only [pure_ok, Except.ok.injEq] at hx1
  subst hx1
  wp_auto
  wp_apply wp_e e ev se $$ [He]
  · iframe He; ipureintro; exact hse
  try wp_auto
  by_cases c1 : se = go!"stable.set"
  case neg =>
    rw [decide_eq_false c1]
    have := h1f (beq_of_ne' c1); subst this
    try wp_auto
    iapply HΦ; ipureintro; trivial
  rw [decide_eq_true c1]
  have Ho := h1t (beq_of_eq' c1)
  obtain ⟨x2, hx2, h2t, h2f⟩ := andM_ok Ho
  obtain ⟨sk, hsk, hx2⟩ := bind_ok hx2
  simp only [pure_ok, Except.ok.injEq] at hx2
  subst hx2
  try wp_auto
  wp_apply wp_key e ev sk $$ [He]
  · iframe He; ipureintro; exact hsk
  try wp_auto
  by_cases c2 : sk = go!"CurrentTerm"
  case neg =>
    rw [decide_eq_false c2]
    have := h2f (beq_of_ne' c2); subst this
    try wp_auto
    iapply HΦ; ipureintro; trivial
  rw [decide_eq_true c2]
  have Ho := h2t (beq_of_eq' c2)
  obtain ⟨x3, hx3, h3t, h3f⟩ := andM_ok Ho
  simp only [pure_ok, Except.ok.injEq] at hx3
  subst hx3
  try wp_auto
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
  wp_auto
  wp_apply wp_Has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  cases hr : s.ready.has n
  · have := h3f hr; subst this
    try wp_auto
    iapply HΦ; ipureintro; trivial
  have Ho := h3t hr
  obtain ⟨x4, hx4, h4t, h4f⟩ := andM_ok Ho
  obtain ⟨k, hk, hx4⟩ := bind_ok hx4
  simp only [pure_ok, Except.ok.injEq] at hx4
  subst hx4
  try wp_auto
  wp_apply wp_idx p s n k $$ [Hs] as %w %Hw
  · iframe Hs; ipureintro; exact hk
  have hk0 : 0 ≤ sint.Z w := by omega
  have hkn : sint.nat w = k := by have := sint_nat_cast hk0; omega
  subst hkn
  have hrl : sint.Z w < s.role.length := by rw [HWf.len_role]; omega
  ihave #Hra := strsRO_at _ _ w ⟨hk0, hrl⟩ $$ HRole
  try wp_auto
  wp_apply wp_load_at _ _ _ hk0 $$ [Hra]
  · iexact Hra
  iintro -
  simp only [github_com.hashicorp.raft.examples.antithesis.check.Candidate]
  wp_auto
  by_cases c4 : s.role[sint.nat w]! = go!"candidate"
  case neg =>
    rw [decide_eq_false c4]
    have := h4f (by unfold candidate; exact beq_of_ne' c4); subst this
    try wp_auto
    iapply HΦ; ipureintro; trivial
  rw [decide_eq_true c4]
  have Ho := h4t (by unfold candidate; exact beq_of_eq' c4)
  obtain ⟨v, hv, Ho⟩ := bind_ok Ho
  obtain ⟨i, hi, Ho⟩ := bind_ok Ho
  obtain ⟨k2, hk2, Ho⟩ := bind_ok Ho
  simp only [pure_ok, Except.ok.injEq] at Ho
  subst Ho
  rw [hk] at hk2
  cases hk2
  try wp_auto
  wp_apply wp_value e ev v $$ [He] as %gv %Hgv
  · iframe He; ipureintro; exact hv
  try wp_auto
  wp_apply wp_int gv v i as %wi %Hwi
  · ipureintro; exact ⟨Hgv, hi⟩
  try wp_auto
  wp_apply wp_idx p s n (sint.nat w) $$ [Hs] as %w2 %Hw2
  · iframe Hs; ipureintro; exact hk
  have hwc : (sint.nat w : Int) = sint.Z w := sint_nat_cast hk0
  have hw2 : w = w2 := (gcl_sint_eq_iff w w2).2 (by omega)
  subst hw2
  have hcl : sint.Z w < s.currentTerm.length := by rw [HWf.len_currentTerm]; omega
  icases intsRO_at _ _ w ⟨hk0, hcl⟩ $$ HCurrentTerm with ⟨%ct, #Hct, %Hctv⟩
  try wp_auto
  wp_apply wp_load_at _ _ ct hk0 $$ [Hct]
  · iexact Hct
  try wp_auto
  have hb := gcl_ct_lt (State.BoundedFor.bounded Hbd) (sint.nat w)
  have hadd : sint.Z (ct + W64 1) = sint.Z ct + 1 := sint_add_one (by omega)
  rw [decide_w64_eq, hadd, Hwi, Hctv]
  rw [decide_eq_beq']
  iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Skipped`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Skipped
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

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

set_option goose.wp.extras false in
theorem State.Skipped.wp_proof
    (wp_at : At.spec (GF := GF) (hG := hG)) :
    State.Skipped.spec (GF := GF) (hG := hG) := by
  intro p s k n b
  wp_start as ⟨#Hs, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hbd, Hn, Hb⟩ := Hpre
  obtain ⟨bb, hbb, hW⟩ := Hbd
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.skipped at Hb
  have hkn : 0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length := ⟨Hk0, Hk1⟩
  icases intsRO_at _ _ k (by rw [HWf.len_lastApplied]; exact hkn) $$ HLastApplied with ⟨%wl, #Hwl, %Hwlv⟩
  icases logsRO_at _ _ k (by rw [HWf.len_log]; exact hkn) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
  have hkN : sint.nat k < s.cfg.server.length := by have := sint_nat_cast Hk0; omega
  have hla : bigOk (sint.Z wl) := by
    rw [Hwlv]; exact numIn.lt hbb (hW.lastApplied _ (getElem!_mem (by rw [HWf.len_lastApplied]; exact hkN)))
  rw [← Hwlv] at Hb
  unfold bigOk at hla Hn
  wpx
  wp_apply wp_load_at g.LastApplied' k wl Hk0 $$ [Hwl]
  · iexact Hwl
  wpx
  have hn1 : sint.Z (n - W64 1) = sint.Z n - 1 := sint_sub (by rw [sint_one]; omega) (by rw [sint_one]; omega)
  ihave IH : iprop(∃ q : w64, "q" ∷ q_ptr ↦ q ∗
      "%Hq" ∷ ⌜sint.Z wl + 1 ≤ sint.Z q ∧ sint.Z q ≤ max (sint.Z wl + 1) (sint.Z n) ∧
        anyM (intRange (sint.Z q) (sint.Z n - 1))
          (fun q => do pure ((← atE (s.log[sint.nat k]!) q).type == go!"command")) = .ok b⌝) $$ [q]
  · iexists _
    iframe
    ipureintro
    have h1 : sint.Z (wl + W64 1) = sint.Z wl + 1 := sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega)
    rw [h1]
    exact ⟨Int.le_refl _, by omega, Hb⟩
  wp_for IH
  obtain ⟨hq0, hq1, hqb⟩ := Hq
  try wp_auto
  by_cases Hif0 : sint.Z q ≤ sint.Z (n - W64 1)
  · rw [decide_eq_true Hif0, if_pos rfl]
    have hle : sint.Z q ≤ sint.Z n - 1 := by rw [← hn1]; exact Hif0
    rw [intRange_cons hle] at hqb
    unfold anyM at hqb
    obtain ⟨y, hy, hqb⟩ := bind_ok hqb
    obtain ⟨en, hen, hy⟩ := bind_ok hy
    cases hy
    wpx
    wp_apply wp_load_at g.Log' k lv Hk0 $$ [Hlv]
    · iexact Hlv
    wpx
    wp_apply wp_at lv _ q en $$ [Hl] as %ge %Hge
    · iframe Hl; ipureintro; exact hen
    wpx
    wp_if_destruct
    · have : (en.type == go!"command") = true := by rw [← Hge.2.1, Hif]; rfl
      rw [this] at hqb
      cases hqb
      wpx
      wp_for_post
      try wp_auto
      iapply HΦ; iempintro
    · have : (en.type == go!"command") = false := by
        rw [← Hge.2.1]; simpa using Hif
      rw [this] at hqb
      simp only [Bool.false_eq_true, if_false] at hqb
      wpx
      wp_for_post
      iframe
      iexists _
      iframe
      ipureintro
      have h1 : sint.Z (q + W64 1) = sint.Z q + 1 := sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega)
      rw [h1]
      exact ⟨by omega, by omega, hqb⟩
  · rw [decide_eq_false Hif0, if_neg (by simp)]
    have hlt : sint.Z n - 1 < sint.Z q := by rw [← hn1]; omega
    rw [intRange_nil hlt] at hqb
    unfold anyM at hqb
    cases hqb
    rw [if_neg (by simp)]
    wpx
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial

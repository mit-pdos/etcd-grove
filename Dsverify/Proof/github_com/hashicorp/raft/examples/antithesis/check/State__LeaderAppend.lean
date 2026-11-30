/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.LeaderAppend`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LeaderAppend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Concat
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__With
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws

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

theorem State.LeaderAppend.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_Concat : Concat.spec (GF := GF) (hG := hG))
    (wp_setLog : setLog.spec (GF := GF) (hG := hG))
    (wp_With : TermLogs.With.spec (GF := GF) (hG := hG)) :
    State.LeaderAppend.spec (GF := GF) (hG := hG) := by
  intro p s k el es o
  wp_start as ⟨#Hs, #Hes, %Hk⟩
  obtain ⟨hk0, hkn, hB, hesl, Ho⟩ := Hk
  subst Ho
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  ihave %Hesl := logRO_len el es $$ Hes
  ihave #Hr := strsRO_at g.Role' s.role k (by rw [HWf.len_role]; exact ⟨hk0, hkn⟩) $$ HRole
  icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w, #Hw, %Hwv⟩
  try wp_auto
  wp_apply wp_load_at g.Role' k _ hk0 $$ [Hr]
  · iexact Hr
  try iintro -
  try wp_auto
  wp_if_destruct
  · have hrole := Hif
    have hrb : (s.role[sint.nat k]! != leader) = false := by unfold leader; simpa using hrole
    try wp_auto
    wp_if_destruct
    · -- `len(es) > 0`
      have hes0 : es.length > 0 := by rw [sint_zero] at Hif; omega
      have hesl' : (es.length : Int) < 2 ^ 61 := by rw [← numBound_eq]; exact hesl
      try wp_auto
      ihave #Hes1 := Hes
      iunfold logRO at Hes1
      icases Hes1 with ⟨%ges, #Hges, %HR⟩
      have Hgl := HR.length_eq
      ihave IH : iprop(∃ (qv : w64), "q" ∷ q_ptr ↦ qv ∗
          "%Hq" ∷ ⌜1 ≤ sint.Z qv ∧ sint.Z qv ≤ es.length + 1 ∧
            ∀ i : Nat, (i : Int) + 1 < sint.Z qv → (es[i]!).term = s.currentTerm[sint.nat k]!⌝) $$ [q]
      · iexists _
        iframe
        ipureintro
        refine ⟨by rw [sint_one]; exact Int.le_refl _, by rw [sint_one]; omega, fun i hi => by rw [sint_one] at hi; omega⟩
      wp_for IH
      wp_if_destruct
      · -- `q <= len(es)`
        obtain ⟨hqa, hqb, hqc⟩ := Hq
        have hqle : sint.Z qv ≤ sint.Z el.len := by
          exact Hif
        have hq1 : sint.Z (qv - W64 1) = sint.Z qv - 1 := by rw [sint_sub_one (by omega)]
        have hql : (sint.Z (qv - W64 1)).toNat < ges.length := by rw [hq1, Hgl]; omega
        have He : ges[(sint.Z (qv - W64 1)).toNat]? = some ges[(sint.Z (qv - W64 1)).toNat] :=
          List.getElem?_eq_getElem hql
        have Hx := forall₂_getElem HR _ hql (by rw [← Hgl]; exact hql)
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (qv - W64 1) ∧
          sint.Z (qv - W64 1) < sint.Z el.len from by rw [hq1]; constructor <;> omega))]
        icases ownSlice_elem_acc _ _ el _ ges (by rw [hq1]; omega) He $$ Hges with ⟨He', -⟩
        icases typedPointsto_split _ _ _ $$ He' with Hef
        simp only [TypedPointsto.typedPointstoDef]
        iNamed Hef
        try wp_auto
        wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
        · iexact Hw
        try iintro -
        try wp_auto
        have hidx : (es[(sint.Z (qv - W64 1)).toNat]!).term = sint.Z ges[(sint.Z (qv - W64 1)).toNat].Term' := by
          rw [Hx.1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← Hgl]; exact hql)]; rfl
        wp_if_destruct
        · -- equal terms: next `q`
          try wp_auto
          wp_for_post
          iframe
          iexists _
          iframe
          ipureintro
          have hq2 : sint.Z (qv + W64 1) = sint.Z qv + 1 := by rw [sint_add_one (by omega)]
          refine ⟨by rw [hq2]; omega, by rw [hq2]; omega, fun i hi => ?_⟩
          rw [hq2] at hi
          rcases (show i + 1 < sint.Z qv ∨ i + 1 = sint.Z qv by omega) with h | h
          · exact hqc i h
          · have : i = (sint.Z (qv - W64 1)).toNat := by rw [hq1]; omega
            rw [this, hidx, ← Hwv]; try exact congrArg sint.Z Hif
        · -- a term differs: `(nil, false)`
          try wp_auto
          wp_for_post
          try wp_auto
          iapply HΦ
          unfold State.leaderAppend
          have hne : (es[(sint.Z (qv - W64 1)).toNat]!).term ≠ s.currentTerm[sint.nat k]! := by
            rw [hidx, ← Hwv]; intro h; apply Hif; exact (sint_eq_iff _ _).2 h
          have hall : es.all (fun e => e.term == s.currentTerm[sint.nat k]!) = false := by
            rw [Bool.eq_false_iff]; intro h
            have hm := List.all_eq_true.1 h _ (getElem!_mem (show (sint.Z (qv - W64 1)).toNat < es.length by rw [← Hgl]; exact hql))
            exact hne (beq_iff_eq.1 hm)
          simp only [hrb, Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false hes0)), hall]
          simp only [Bool.not_false, ↓reduceIte]
          simp only [succOwn]; ipureintro; trivial
      · -- every term is the leader's
        obtain ⟨hqa, hqb, hqc⟩ := Hq
        have hqgt : ¬ sint.Z qv ≤ sint.Z el.len := by
          exact Hif
        have hall : es.all (fun e => e.term == s.currentTerm[sint.nat k]!) = true := by
          rw [List.all_eq_true]; intro e he
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          have := hqc i (by omega)
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
          exact beq_iff_eq.2 this
        try wp_auto
        icases logsRO_at g.Log' s.log k (by rw [HWf.len_log]; exact ⟨hk0, hkn⟩) $$ HLog with ⟨%v, #Hv, #Hvl⟩
        have hll := hB.log_len HWf hkN
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        try wp_auto
        wp_apply wp_load_at g.Log' k v hk0 $$ [Hv]
        · iexact Hv
        try iintro -
        try wp_auto
        wp_apply wp_Concat v _ el es $$ [Hvl Hes] as %u1 #Hu1
        · iframe Hvl Hes; ipureintro; omega
        try wp_auto
        wp_apply wp_setLog g.Log' s.log k u1 _ $$ [HLog Hu1] as %u2 #Hu2
        · iframe HLog Hu1; ipureintro; rw [HWf.len_log]; exact hkn
        try wp_auto
        wp_apply wp_set_log q s u2 (setLog s.log (sint.Z k) (concat (s.log[sint.nat k]!) es)) (by unfold setLog; rw [setAt_length, HWf.len_log]) $$ [Hq Hu2] as Hq
        · iframe Hq Hu2
        try wp_auto
        wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
        · iexact Hw
        try iintro -
        try wp_auto
        wp_apply wp_load_at g.Log' k v hk0 $$ [Hv]
        · iexact Hv
        try iintro -
        try wp_auto
        wp_apply wp_Concat v _ el es $$ [Hvl Hes] as %u3 #Hu3
        · iframe Hvl Hes; ipureintro; omega
        try wp_auto
        rw [github_com.hashicorp.raft.examples.antithesis.check.TermLogs.TypeAssumptions.ptr_With_unfold.method_unfold]
        try wp_auto
        wp_apply wp_With g.LedLog' s.ledLog w u3 _ $$ [HLedLog Hu3] as %u4 #Hu4
        · iframe HLedLog Hu3; ipureintro; exact hB.ledLog_len
        try wp_auto
        wp_apply wp_set_ledLog q ({ s with log := setLog s.log (sint.Z k) (concat (s.log[sint.nat k]!) es) }) u4 _ $$ [Hq Hu4] as Hq
        · iframe Hq Hu4
        try wp_auto
        iapply HΦ
        unfold State.leaderAppend
        simp only [hrb, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false hes0)), hall]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hk, ← Hwv]
        simp only [succOwn]
        iframe Hq
    · try wp_auto
      iapply HΦ
      unfold State.leaderAppend
      have hes0 : ¬ (es.length > 0) := by rw [sint_zero] at Hif; omega
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true hes0))]
      simp only [succOwn]; ipureintro; trivial
  · have hrole := Hif
    try wp_auto
    iapply HΦ
    unfold State.leaderAppend
    rw [show (s.role[sint.nat k]! != leader) = true by unfold leader; simpa using hrole]
    simp only [↓reduceIte]
    simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

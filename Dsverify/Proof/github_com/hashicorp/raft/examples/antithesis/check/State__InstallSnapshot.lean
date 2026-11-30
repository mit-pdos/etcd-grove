/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.InstallSnapshot`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__InstallSnapshot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Installable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__HasFirst
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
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

theorem State.InstallSnapshot.wp_proof
    (wp_factsHas : factsHas.spec (GF := GF) (hG := hG))
    (wp_Installable : Installable.spec (GF := GF) (hG := hG))
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_HasFirst : State.HasFirst.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setLog : setLog.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG)) :
    State.InstallSnapshot.spec (GF := GF) (hG := hG) := by
  intro p s k gm m o
  wp_start as ⟨#Hs, #Hm, %Hk⟩
  obtain ⟨hk0, hkn, hpli, hml, Ho⟩ := Hk
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  ihave #Hm0 := Hm
  iunfold factRO at Hm0
  icases Hm0 with ⟨%Hmr, #Hme⟩
  ihave %Hmel := logRO_len gm.Entries' m.entries $$ Hme
  ihave #HCfg0 := HCfg
  iunfold configRO at HCfg0
  icases HCfg0 with ⟨%gc, #Hc, #Hsrv, %Hcf⟩
  iStructNamed Hc
  unfold State.installSnapshot at Ho
  try wp_auto
  cases hsn : gc.Snapshots'
  · have hs' : s.cfg.snapshots = false := by rw [← Hcf.2.2, hsn]
    simp only [hs', Bool.not_false, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  · have hs' : s.cfg.snapshots = true := by rw [← Hcf.2.2, hsn]
    simp only [hs', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at Ho
    try wp_auto
    wp_apply wp_factsHas g.Msgs' s.msgs gm m $$ [HMsgs Hm]
    · iframe HMsgs Hm
    cases hfh : factsHas s.msgs m
    · simp only [hfh, Bool.false_and, Bool.not_false, ↓reduceIte] at Ho
      cases Ho
      try wp_auto
      iapply HΦ
      simp only [succOwn]; ipureintro; trivial
    try wp_auto
    wp_apply wp_Installable gm m $$ [Hm]
    · iexact Hm
    cases hin : installable m
    · simp only [hfh, hin, Bool.true_and, Bool.false_and, Bool.not_false, ↓reduceIte] at Ho
      cases Ho
      try wp_auto
      iapply HΦ
      simp only [succOwn]; ipureintro; trivial
    try wp_auto
    wp_apply wp_name p s k $$ [Hs]
    · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
    try wp_auto
    wp_if_destruct
    · have hd : (m.dst == s.name (sint.nat k)) = true := by rw [← Hmr.2.2.1]; simpa using Hif
      simp only [hfh, hin, hd, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at Ho
      icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w, #Hw, %Hwv⟩
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
      · iexact Hw
      try iintro -
      try wp_auto
      wp_if_destruct
      · have ht : (m.term != s.currentTerm[sint.nat k]!) = false := by
          rw [bne_eq_false_iff_eq, ← Hmr.2.2.2.1, ← Hwv]
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at Ho
        icases logsRO_at g.Snap' s.snap k (by rw [HWf.len_snap]; exact ⟨hk0, hkn⟩) $$ HSnap with ⟨%v, #Hv, #Hvl⟩
        ihave %Hvlen := logRO_len v _ $$ Hvl
        try wp_auto
        wp_apply wp_load_at g.Snap' k v hk0 $$ [Hv]
        · iexact Hv
        try iintro -
        try wp_auto
        wp_if_destruct
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false (by omega)))] at Ho
          icases intsRO_at g.LastApplied' s.lastApplied k (by rw [HWf.len_lastApplied]; exact ⟨hk0, hkn⟩) $$ HLastApplied with ⟨%w2, #Hw2, %Hw2v⟩
          try wp_auto
          wp_apply wp_load_at g.LastApplied' k w2 hk0 $$ [Hw2]
          · iexact Hw2
          try iintro -
          try wp_auto
          wp_if_destruct
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false (by omega)))] at Ho
            obtain ⟨b, hb, Ho⟩ := bind_ok Ho
            try wp_auto
            wp_apply wp_HasFirst p s k gm m gm.Entries'.len b $$ [Hs Hm]
            · iframe Hs Hm; ipureintro
              refine ⟨hk0, hkn, hpli, ?_, ?_⟩
              · unfold bigOk; rw [Hmel]; rw [numBound_eq] at hml; omega
              · rw [Hmel]; exact hb
            cases b
            · simp only [Bool.not_false, ↓reduceIte] at Ho
              cases Ho
              try wp_auto
              iapply HΦ
              simp only [succOwn]; ipureintro; trivial
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at Ho
              cases Ho
              try wp_auto
              wp_apply wp_clone p s $$ [Hs] as %q Hq
              · iexact Hs
              try wp_auto
              wp_apply wp_setLog g.Snap' s.snap k gm.Entries' m.entries $$ [HSnap Hme] as %u1 #Hu1
              · iframe HSnap Hme; ipureintro; rw [HWf.len_snap]; exact hkn
              try wp_auto
              wp_apply wp_set_snap q s u1 (setLog s.snap (sint.Z k) m.entries) (by unfold setLog; rw [setAt_length, HWf.len_snap]) $$ [Hq Hu1] as Hq
              · iframe Hq Hu1
              try wp_auto
              wp_apply wp_setInt g.LastApplied' s.lastApplied k gm.Entries'.len $$ [HLastApplied] as %u2 #Hu2
              · iframe HLastApplied; ipureintro; rw [HWf.len_lastApplied]; exact hkn
              try wp_auto
              wp_apply wp_set_lastApplied q ({ s with snap := setLog s.snap (sint.Z k) m.entries }) u2 (setInt s.lastApplied (sint.Z k) (sint.Z gm.Entries'.len)) (by unfold setInt; rw [setAt_length, HWf.len_lastApplied]) $$ [Hq Hu2] as Hq
              · iframe Hq Hu2
              try wp_auto
              iapply HΦ
              rw [hk, ← Hmel]
              simp only [succOwn]
              iframe Hq
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true (by omega)))] at Ho
            cases Ho
            try wp_auto
            iapply HΦ
            simp only [succOwn]; ipureintro; trivial
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true (by omega)))] at Ho
          cases Ho
          try wp_auto
          iapply HΦ
          simp only [succOwn]; ipureintro; trivial
      · have ht : (m.term != s.currentTerm[sint.nat k]!) = true := by
          rw [bne_iff_ne, ← Hmr.2.2.2.1, ← Hwv]; intro h; apply Hif; exact (sint_eq_iff _ _).2 h
        simp only [ht, ↓reduceIte] at Ho
        cases Ho
        try wp_auto
        iapply HΦ
        simp only [succOwn]; ipureintro; trivial
    · have hd : (m.dst == s.name (sint.nat k)) = false := by rw [← Hmr.2.2.1]; simpa using Hif
      simp only [hfh, hin, hd, Bool.true_and, Bool.and_false, Bool.not_false, ↓reduceIte] at Ho
      cases Ho
      try wp_auto
      iapply HΦ
      simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

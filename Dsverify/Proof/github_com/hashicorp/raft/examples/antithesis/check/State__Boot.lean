/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Boot`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Boot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__lastIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Recovered
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setUndo
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Restart
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.recoveredHead
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Concat
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__recoveredTail
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__RestartAs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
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

set_option goose.wp.extras false in
theorem State.Boot.wp_proof
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_li : Event.lastIndex.spec (GF := GF) (hG := hG))
    (wp_sa : SetAdd.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_rec : State.Recovered.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_su : setUndo.spec (GF := GF) (hG := hG))
    (wp_rs : State.Restart.spec (GF := GF) (hG := hG))
    (wp_rh : recoveredHead.spec (GF := GF) (hG := hG))
    (wp_ss : SubSeq.spec (GF := GF) (hG := hG))
    (wp_cc : Concat.spec (GF := GF) (hG := hG))
    (wp_rtl : State.recoveredTail.spec (GF := GF) (hG := hG))
    (wp_ra : State.RestartAs.spec (GF := GF) (hG := hG)) :
    State.Boot.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, Ho⟩ := Hpre
  have Hbd := Hbf.bounded
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  have hbb : (bb : Int) < numBound := by have h := hroom; push_cast at h; omega
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.boot at Ho
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  wpx
  cases hrd : s.ready.has n
  · simp only [hrd, Bool.not_false, ite_true] at Ho
    cases hli : ev.lastIndex_ with
    | error _ => simp [hli] at Ho
    | ok li =>
    simp only [hli, ok_bind] at Ho
    wpx
    wp_apply wp_li e ev li $$ [He] as %wli %Hwli
    · iframe He; ipureintro; exact hli
    wpx
    wp_if_destruct
    · have h1 : li ≥ 1 := by rw [← Hwli]; simpa [sint_one] using Hif
      simp only [h1, ↓reduceIte] at Ho
      wpx
      wp_apply wp_sa g.Ready' s.ready n $$ [HReady] as %ru #Hru
      · iframe HReady; ipureintro; have := hW.ready_len; rw [numBound_eq] at hbb; omega
      wpx
      wp_apply wp_li e ev li $$ [He] as %wli2 %Hwli2
      · iframe He; ipureintro; exact hli
      wpx
      wp_if_destruct
      · wpx
        cases hk : s.idx n with
        | error _ => simp [hk] at Ho
        | ok k =>
        simp only [hk, ok_bind] at Ho
        wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
        · iframe Hs; ipureintro; exact hk
        obtain ⟨Hwk1, Hwk2⟩ := Hwk
        have Hk0 : 0 ≤ sint.Z wk := by omega
        have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
        have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
        subst hkn
        have hkb : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨Hk0, Hk1⟩
        have hkN : sint.nat wk < s.cfg.server.length := Hwk2
        wpx
        icases intsRO_at g.CurrentTerm' s.currentTerm wk (by rw [HWf.len_currentTerm]; exact hkb) $$ HCurrentTerm with ⟨%wct, #Hwct, %Hwctv⟩
        icases intsRO_at g.VoteTerm' s.voteTerm wk (by rw [HWf.len_voteTerm]; exact hkb) $$ HVoteTerm with ⟨%wvt, #Hwvt, %Hwvtv⟩
        icases strsRO_at g.VoteFor' s.voteFor wk (by rw [HWf.len_voteFor]; exact hkb) $$ HVoteFor with #Hwvf
        icases logsRO_at g.Log' s.log wk (by rw [HWf.len_log]; exact hkb) $$ HLog with ⟨%vl, #Hvla, #Hvl⟩
        icases logsRO_at g.Snap' s.snap wk (by rw [HWf.len_snap]; exact hkb) $$ HSnap with ⟨%vs, #Hvsa, #Hvs⟩
        icases intsRO_at g.Base' s.base wk (by rw [HWf.len_base]; exact hkb) $$ HBase with ⟨%wb, #Hwb, %Hwbv⟩
        have hbase : bigOk (sint.Z wb) := by
          rw [Hwbv]; exact numIn.lt hbb (hW.base _ (getElem!_mem (by rw [HWf.len_base]; exact hkN)))
        wpx
        wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hwct]
        · iexact Hwct
        wpx
        wp_apply wp_load_at g.VoteTerm' wk wvt Hk0 $$ [Hwvt]
        · iexact Hwvt
        wpx
        wp_apply wp_load_at g.VoteFor' wk _ Hk0 $$ [Hwvf]
        · iexact Hwvf
        wpx
        wp_apply wp_load_at g.Log' wk vl Hk0 $$ [Hvla]
        · iexact Hvla
        wpx
        wp_apply wp_load_at g.Snap' wk vs Hk0 $$ [Hvsa]
        · iexact Hvsa
        wpx
        wp_apply wp_load_at g.Base' wk wb Hk0 $$ [Hwb]
        · iexact Hwb
        wpx
        cases hrc : s.recovered (sint.nat wk) ev s.currentTerm[sint.nat wk]! s.voteTerm[sint.nat wk]! s.voteFor[sint.nat wk]! s.log[sint.nat wk]! s.snap[sint.nat wk]! s.base[sint.nat wk]! with
        | error _ => simp only [hrc, error_bind, reduceCtorEq] at Ho
        | ok rc =>
        simp only [hrc, ok_bind] at Ho
        wp_apply wp_rec p s wk e ev wct wvt (s.voteFor[sint.nat wk]!) vl _ vs _ wb rc $$ [Hs He Hvl Hvs]
        · iframe Hs He Hvl Hvs; ipureintro; exact ⟨Hk0, Hk1, Hbd, hbase, by rw [Hwctv, Hwvtv, Hwbv]; exact hrc⟩
        wpx
        cases rc
        · simp only [Bool.not_false, ite_true] at Ho
          cases Ho
          wpx
          iapply HΦ; iunfold succOwn; ipureintro; rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at Ho
          cases Ho
          wpx
          wp_apply wp_clone p s $$ [Hs] as %q Hq
          · iexact Hs
          wpx
          wp_apply wp_set_ready q s ru (setAdd s.ready n) $$ [Hq Hru] as Hq
          · iframe Hq Hru
          wpx
          iapply HΦ; iunfold succOwn; isplitr
          · ipureintro; rfl
          iexact Hq
      · exfalso; apply Hif; rw [Hwli2, sint_one]; exact h1
    · have h1 : ¬ li ≥ 1 := by rw [← Hwli]; simpa [sint_one] using Hif
      simp only [h1, ↓reduceIte] at Ho
      cases Ho
      wpx
      wp_apply wp_li e ev li $$ [He] as %wli2 %Hwli2
      · iframe He; ipureintro; exact hli
      wpx
      wp_if_destruct
      · exfalso; apply h1; have := Hif; rw [Hwli2, sint_one] at this; exact this
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      wp_apply wp_set_ready q s g.Ready' s.ready $$ [Hq HReady] as Hq
      · iframe Hq HReady
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
  · simp only [hrd, Bool.not_true, Bool.false_eq_true, ite_false] at Ho
    wpx
    cases hk : s.idx n with
    | error _ => simp [hk] at Ho
    | ok k =>
    simp only [hk, ok_bind] at Ho
    wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
    · iframe Hs; ipureintro; exact hk
    obtain ⟨Hwk1, Hwk2⟩ := Hwk
    have Hk0 : 0 ≤ sint.Z wk := by omega
    have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
    have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
    subst hkn
    have hkb : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨Hk0, Hk1⟩
    have hkN : sint.nat wk < s.cfg.server.length := Hwk2
    wpx
    wp_apply wp_su g.Undo' s.undo wk null none $$ [HUndo] as %usl #Husl
    · iframe HUndo
      isplitr
      · iunfold undoRO; ipureintro; rfl
      ipureintro; rw [HWf.len_undo]; exact Hk1
    wpx
    icases intsRO_at g.CurrentTerm' s.currentTerm wk (by rw [HWf.len_currentTerm]; exact hkb) $$ HCurrentTerm with ⟨%wct, #Hwct, %Hwctv⟩
    icases intsRO_at g.VoteTerm' s.voteTerm wk (by rw [HWf.len_voteTerm]; exact hkb) $$ HVoteTerm with ⟨%wvt, #Hwvt, %Hwvtv⟩
    icases strsRO_at g.VoteFor' s.voteFor wk (by rw [HWf.len_voteFor]; exact hkb) $$ HVoteFor with #Hwvf
    icases logsRO_at g.Log' s.log wk (by rw [HWf.len_log]; exact hkb) $$ HLog with ⟨%vl, #Hvla, #Hvl⟩
    icases logsRO_at g.Snap' s.snap wk (by rw [HWf.len_snap]; exact hkb) $$ HSnap with ⟨%vs, #Hvsa, #Hvs⟩
    icases intsRO_at g.Base' s.base wk (by rw [HWf.len_base]; exact hkb) $$ HBase with ⟨%wb, #Hwb, %Hwbv⟩
    have hbase : bigOk (sint.Z wb) := by
      rw [Hwbv]; exact numIn.lt hbb (hW.base _ (getElem!_mem (by rw [HWf.len_base]; exact hkN)))
    wpx
    wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hwct]
    · iexact Hwct
    wpx
    wp_apply wp_load_at g.VoteTerm' wk wvt Hk0 $$ [Hwvt]
    · iexact Hwvt
    wpx
    wp_apply wp_load_at g.VoteFor' wk _ Hk0 $$ [Hwvf]
    · iexact Hwvf
    wpx
    wp_apply wp_load_at g.Log' wk vl Hk0 $$ [Hvla]
    · iexact Hvla
    wpx
    wp_apply wp_load_at g.Snap' wk vs Hk0 $$ [Hvsa]
    · iexact Hvsa
    wpx
    wp_apply wp_load_at g.Base' wk wb Hk0 $$ [Hwb]
    · iexact Hwb
    wpx
    cases hrc : s.recovered (sint.nat wk) ev s.currentTerm[sint.nat wk]! s.voteTerm[sint.nat wk]! s.voteFor[sint.nat wk]! s.log[sint.nat wk]! s.snap[sint.nat wk]! s.base[sint.nat wk]! with
    | error _ => simp only [hrc, error_bind, reduceCtorEq] at Ho
    | ok cur =>
    simp only [hrc, ok_bind] at Ho
    wp_apply wp_rec p s wk e ev wct wvt (s.voteFor[sint.nat wk]!) vl _ vs _ wb cur $$ [Hs He Hvl Hvs]
    · iframe Hs He Hvl Hvs; ipureintro; exact ⟨Hk0, Hk1, Hbd, hbase, by rw [Hwctv, Hwvtv, Hwbv]; exact hrc⟩
    wpx
    icases undosRO_at g.Undo' s.undo wk (by rw [HWf.len_undo]; exact hkb) $$ HUndo with ⟨%vu, #Hvua, #Hvu⟩
    rw [← Hwk1] at Ho
    have hlenU : (setUndo s.undo (sint.Z wk) none).length = s.cfg.server.length := by
      have hk' : ¬ sint.Z wk < 0 := by omega
      unfold setUndo setAt; rw [ite_eq_right hk', List.length_set, HWf.len_undo]
    wp_if_destruct
    · try subst Hif
      simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at Ho
      wpx
      wp_apply wp_load_at g.Undo' wk vu Hk0 $$ [Hvua]
      · iexact Hvua
      wpx
      ihave #Hvu0 := Hvu
      irevert Hvu
      cases hu : s.undo[sint.nat wk]! with
      | none =>
        iintro #Hvn
        iunfold undoRO at Hvn
        icases Hvn with %Hvn
        subst Hvn
        simp only [hu] at Ho
        cases Ho
        wp_if_destruct
        · wpx
          iapply HΦ; iunfold succOwn; ipureintro; simp
        · exact absurd rfl Hif
      | some u =>
        iintro #Hvu
        simp only [hu] at Ho
        iunfold undoRO at Hvu
        icases Hvu with ⟨%gu, #Hup, %Hur, #HuSuf, #HuSnap, #HuMsgs, #HuVotes⟩
        obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := Hur
        ihave %Hvnn := typedPointsto_not_null _ _ _ $$ Hup
        iStructNamed Hup
        have huW : u.Within bb := hW.undo _ (hu ▸ getElem!_mem (by rw [HWf.len_undo]; exact hkN)) u rfl
        wp_if_destruct
        · first | exact absurd Hif Hvnn | exact absurd rfl Hvnn
        wpx
        wp_apply wp_load_at g.Undo' wk vu Hk0 $$ [Hvua]
        · iexact Hvua
        wpx
        cases hrh : recoveredHead ev u.term u.voteTerm u.voteFor u.snap with
        | error _ => simp only [hrh, error_bind, reduceCtorEq] at Ho
        | ok rh =>
        simp only [hrh, ok_bind] at Ho
        wp_apply wp_rh e ev gu.Term' gu.VoteTerm' gu.VoteFor' gu.Snap' u.snap rh $$ [He HuSnap]
        · iframe He HuSnap; ipureintro; rw [hu1, hu2, hu3]; exact hrh
        wpx
        wp_if_destruct
        · try subst Hif
          simp only [Bool.false_eq_true, ite_false] at Ho
          cases Ho
          wpx
          iapply HΦ; iunfold succOwn; ipureintro; simp
        · try subst Hif
          simp only [ite_true] at Ho
          cases hss : subSeq s.log[sint.nat wk]! 1 u.keep with
          | error _ => simp only [hss, error_bind, reduceCtorEq] at Ho
          | ok a =>
          simp only [hss, ok_bind] at Ho
          have hal : a.length ≤ (s.log[sint.nat wk]!).length := subSeq_length_le hss
          have hll : ((s.log[sint.nat wk]!).length : Int) < 2 ^ 61 := State.Bounded.log_len Hbd HWf hkN
          have hsl : (u.suffix.length : Int) ≤ bb := by exact_mod_cast huW.2.2.2.2.2.2.1.1
          have hbb' : (bb : Int) < 2 ^ 61 := by rw [← numBound_eq]; exact hbb
          wp_apply wp_load_at g.Log' wk vl Hk0 $$ [Hvla]
          · iexact Hvla
          wpx
          wp_apply wp_ss vl s.log[sint.nat wk]! (W64 1) gu.Keep' a $$ [Hvl] as %u1 #Hu1
          · iframe Hvl; ipureintro; rw [sint_one, hu4]; exact hss
          wpx
          wp_apply wp_cc u1 a gu.Suffix' u.suffix $$ [Hu1 HuSuf] as %u2 #Hu2
          · iframe Hu1 HuSuf; ipureintro; omega
          wpx
          cases hrt : s.recoveredTail (sint.nat wk) ev (concat a u.suffix) u.snap u.base with
          | error _ => simp only [hrt, error_bind, reduceCtorEq] at Ho
          | ok rt =>
          simp only [hrt, ok_bind] at Ho
          have hub : bigOk (sint.Z gu.Base') := by rw [hu6]; exact numIn.lt hbb huW.2.2.2.2.2.1
          wp_apply wp_rtl p s wk e ev u2 (concat a u.suffix) gu.Snap' u.snap gu.Base' rt $$ [Hs He Hu2 HuSnap]
          · iframe Hs He Hu2 HuSnap; ipureintro; exact ⟨Hk0, Hk1, Hbd, hub, by rw [hu6]; exact hrt⟩
          wpx
          wp_if_destruct
          · try subst Hif
            simp only [Bool.false_eq_true, ite_false] at Ho
            cases Ho
            wpx
            iapply HΦ; iunfold succOwn; ipureintro; simp
          · try subst Hif
            simp only [ite_true] at Ho
            cases Ho
            wp_apply wp_ra p s wk vu u u2 (concat a u.suffix) $$ [Hs Hvu0 Hu2] as %q Hq
            · iframe Hs Hu2
              isplitr
              · iexact Hvu0
              ipureintro; exact ⟨Hk0, Hk1, State.Bounded.ledLog_len Hbd⟩
            wpx
            have hlenU' : (setUndo s.undo (sint.Z wk) none).length = (s.restartAs (sint.nat wk) u (concat a u.suffix)).cfg.server.length := by
              rw [State.restartAs_cfg]; exact hlenU
            wp_apply wp_set_undo q (s.restartAs (sint.nat wk) u (concat a u.suffix)) usl (setUndo s.undo (sint.Z wk) none) hlenU' $$ [Hq Husl] as Hq
            · iframe Hq Husl
            iunfold stateOwn at Hq
            icases Hq with ⟨%gq, Hqp, #Hqf⟩
            icases typedPointsto_not_null_dup _ _ _ $$ Hqp with ⟨Hqp, %Hqn⟩
            wpx
            iapply HΦ; iunfold succOwn; isplitr
            · ipureintro; simp [Hqn]
            iunfold stateOwn; iexists _; iframe Hqp Hqf
    · try subst Hif
      simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at Ho
      have Ho' : some { s.restart (sint.nat wk) with undo := setUndo s.undo (sint.Z wk) none } = o := by
        split at Ho <;> exact Except.ok.inj Ho
      subst Ho'
      wp_apply wp_rs p s wk $$ [Hs] as %q Hq
      · iframe Hs; ipureintro; exact ⟨Hk0, Hk1⟩
      wpx
      wp_apply wp_set_undo q (s.restart (sint.nat wk)) usl (setUndo s.undo (sint.Z wk) none) hlenU $$ [Hq Husl] as Hq
      · iframe Hq Husl
      wpx
      wp_apply wp_load_at g.Undo' wk vu Hk0 $$ [Hvua]
      · iexact Hvua
      iunfold stateOwn at Hq
      icases Hq with ⟨%gq, Hqp, #Hqf⟩
      icases typedPointsto_not_null_dup _ _ _ $$ Hqp with ⟨Hqp, %Hqn⟩
      wpx
      wp_if_destruct
      · wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; simp [Hqn]
        iunfold stateOwn; iexists _; iframe Hqp Hqf
      · wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; simp [Hqn]
        iunfold stateOwn; iexists _; iframe Hqp Hqf

end proof

end HraftCheck
end EtcdGrove
end Perennial

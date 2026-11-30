/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.SnapStore`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapStore
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Installing
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Replaces
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__FirstDiff
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setConfirmed
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__InstallSnapshot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Pre
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Remember
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Skipped
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__commit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SeeCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Max
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Machine
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.ReplyLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.OkP

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

theorem State.installSnapshot_cfg {s ns : State} {k : Nat} {m : Fact}
    (h : s.installSnapshot k m = .ok (some ns)) : ns.cfg = s.cfg := by
  unfold State.installSnapshot at h
  repeat' (first | split at h | (obtain ⟨_, _, h⟩ := bind_ok h))
  all_goals first | (cases h; rfl) | cases h | (simp at h) | skip

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

set_option maxHeartbeats 1600000 in
set_option goose.wp.extras false in
theorem State.SnapStore.wp_proof
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_inst : State.Installing.spec (GF := GF) (hG := hG))
    (wp_repl : State.Replaces.spec (GF := GF) (hG := hG))
    (wp_fh : factsHas.spec (GF := GF) (hG := hG))
    (wp_eix : Event.index.spec (GF := GF) (hG := hG))
    (wp_fd : State.FirstDiff.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_sl : setLog.spec (GF := GF) (hG := hG))
    (wp_si : setInt.spec (GF := GF) (hG := hG))
    (wp_sc : setConfirmed.spec (GF := GF) (hG := hG))
    (wp_is : State.InstallSnapshot.spec (GF := GF) (hG := hG))
    (wp_pre : State.Pre.spec (GF := GF) (hG := hG))
    (wp_rem : State.Remember.spec (GF := GF) (hG := hG))
    (wp_at : At.spec (GF := GF) (hG := hG))
    (wp_eterm : Event.term.spec (GF := GF) (hG := hG))
    (wp_skip : State.Skipped.spec (GF := GF) (hG := hG))
    (wp_cmt : Event.commit.spec (GF := GF) (hG := hG))
    (wp_see : State.SeeCommit.spec (GF := GF) (hG := hG))
    (wp_max : Max.spec (GF := GF) (hG := hG))
    (wp_mach : State.Machine.spec (GF := GF) (hG := hG)) :
    State.SnapStore.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, Ho⟩ := Hpre
  have Hbd := Hbf.bounded
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  have hcb : Config.Bounded s.cfg := hW.cfg
  have hN := numBound_eq
  have hbb : (bb : Int) < numBound := by have := hroom; omega
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.snapStore at Ho
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  wpx
  cases hr : s.ready.has n
  · rw [hr] at Ho; simp only [Bool.not_false, if_true] at Ho; cases Ho
    wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  rw [hr] at Ho; simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
  obtain ⟨k, hk, Ho⟩ := bind_ok (m := s.idx n) Ho
  obtain ⟨kd, hkd, Ho⟩ := bind_ok (m := ev.kind_) Ho
  wpx
  wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
  · iframe Hs; ipureintro; exact hk
  obtain ⟨Hwk1, Hwk2⟩ := Hwk
  have Hk0 : 0 ≤ sint.Z wk := by omega
  have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
  have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
  subst hkn
  have hkN : sint.nat wk < s.cfg.server.length := Hwk2
  have hk' : ((sint.nat wk : Nat) : Int) = sint.Z wk := sint_nat_cast Hk0
  have hkr : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨Hk0, Hk1⟩
  wpx
  wp_apply wp_kind e ev kd $$ [He]
  · iframe He; ipureintro; exact hkd
  wpx
  wp_if_destruct
  · -- install
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨ins, hins, Ho⟩ := bind_ok (m := s.installing _ ev) Ho
    wpx
    wp_apply wp_inst p s wk e ev ins $$ [Hs He]
    · iframe Hs He; ipureintro; exact ⟨Hk0, Hk1, hins⟩
    wpx
    cases ins
    · simp only [Bool.not_false, if_true] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
    icases pendingRO_at _ _ wk (by rw [HWf.len_pending]; exact hkr) $$ HPending with ⟨%v, #Hv, #Hpv⟩
    irevert Hpv
    cases hpk : s.pending[sint.nat wk]! with
    | none =>
      iintro #Hpv
      rw [hpk] at Ho
      obtain ⟨_, h, _⟩ := bind_ok Ho
      exact absurd h (evalError_ne_ok _ _)
    | some m =>
      iintro #Hpv
      rw [hpk] at Ho
      simp only at Ho
      iunfold factPtrRO at Hpv
      icases Hpv with ⟨%gm, #Hgm, #Hm⟩
      have hnb : m.NumsIn bb := State.Within.pending_at hW (by rw [HWf.len_pending]; exact hkN) hpk
      have hpl : bigOk m.prevLogIndex := numIn.lt hbb hnb.2.2.2.1
      have hel : (m.entries.length : Int) ≤ bb := by exact_mod_cast hnb.2.2.2.2.2.1.1
      wpx
      wp_apply wp_load_at g.Pending' wk v Hk0 $$ [Hv]
      · iexact Hv
      wpx
      ihave #Hmc := Hm
      iunfold factRO at Hmc
      icases Hmc with ⟨%Hmr, #Hme⟩
      ihave %Hml := logRO_len _ _ $$ Hme
      obtain ⟨rp, hrp, Ho⟩ := bind_ok (m := s.replaces n ev) Ho
      wp_apply wp_repl p s n e ev rp $$ [Hs He]
      · iframe Hs He; ipureintro; exact ⟨Hbd, hrp⟩
      wpx
      cases rp
      · simp only [Bool.false_eq_true, if_false] at Ho
        obtain ⟨io, hio, Ho⟩ := bind_ok (m := s.installSnapshot _ m) Ho
        wpx
        wp_apply wp_is p s wk gm m io $$ [Hs Hm] as %q %ok Hq
        · iframe Hs Hm; ipureintro; exact ⟨Hk0, Hk1, hpl, by omega, hio⟩
        wpx
        cases io with
        | none =>
          iunfold succOwn at Hq
          icases Hq with %hok
          subst hok
          simp only at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        | some ns =>
          iunfold succOwn at Hq
          icases Hq with ⟨%hok, Hq⟩
          subst hok
          simp only [pure_ok, ok_bind] at Ho; cases Ho
          have hcfg : ns.cfg = s.cfg := State.installSnapshot_cfg hio
          wpx
          wp_apply wp_pre p s wk $$ [Hs] as %up Hup
          · iframe Hs; ipureintro; exact hkr
          wpx
          wp_apply wp_set_undo_keep up _ (W64 0) $$ [Hup] as Hup
          · iexact Hup
          wpx
          icases logsRO_at _ _ wk (by rw [HWf.len_log]; exact hkr) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
          wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
          · iexact Hlv
          wpx
          wp_apply wp_set_undo_suffix up _ lv _ $$ [Hup Hl] as Hup
          · iframe Hup Hl
          wpx
          wp_apply wp_rem p s q ns wk up _ $$ [Hs Hq Hup] as %q2 Hq2
          · iframe Hs Hq Hup; ipureintro; exact ⟨Hk0, Hk1, hcfg⟩
          wpx
          rw [show sint.Z (W64 0) = 0 from rfl]
          iapply HΦ; iunfold succOwn; isplitr
          · ipureintro; rfl
          iexact Hq2
      · simp only [if_true] at Ho
        wpx
        wp_apply wp_fh g.Msgs' s.msgs gm m $$ [HMsgs Hm]
        · iframe HMsgs Hm
        wpx
        cases h1 : factsHas s.msgs m
        · simp only [h1, Bool.not_false, Bool.true_or, if_true] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        simp only [h1, Bool.not_true, Bool.false_or] at Ho
        icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact hkr) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
        wpx
        wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
        · iexact Hct
        wpx
        by_cases h2 : m.term = s.currentTerm[sint.nat wk]!
        · rw [decide_eq_true (show gm.Term' = wct by rw [sint_eq_iff, Hmr.2.2.2.1, Hctv]; exact h2)]
          rw [if_neg (by simp [h2])] at Ho
          obtain ⟨ix, hix, Ho⟩ := bind_ok (m := ev.index_) Ho
          obtain ⟨ix2, hix2, Ho⟩ := bind_ok (m := ev.index_) Ho
          rw [hix] at hix2; cases hix2
          icases logsRO_at _ _ wk (by rw [HWf.len_snap]; exact hkr) $$ HSnap with ⟨%sv, #Hsv, #Hsn⟩
          ihave %Hsnl := logRO_len _ _ $$ Hsn
          wpx
          wp_apply wp_eix e ev ix $$ [He] as %wix %Hwix
          · iframe He; ipureintro; exact hix
          wpx
          wp_apply wp_load_at g.Snap' wk sv Hk0 $$ [Hsv]
          · iexact Hsv
          wpx
          by_cases h3 : ix > (s.snap[sint.nat wk]!.length : Int)
          · rw [decide_eq_true (show sint.Z sv.len < sint.Z wix by rw [Hsnl, Hwix]; exact h3)]
            wpx
            wp_apply wp_eix e ev ix $$ [He] as %wix2 %Hwix2
            · iframe He; ipureintro; exact hix
            icases intsRO_at _ _ wk (by rw [HWf.len_lastApplied]; exact hkr) $$ HLastApplied with ⟨%wla, #Hla, %Hlav⟩
            wpx
            wp_apply wp_load_at g.LastApplied' wk wla Hk0 $$ [Hla]
            · iexact Hla
            wpx
            by_cases h4 : ix > s.lastApplied[sint.nat wk]!
            · rw [decide_eq_true (show sint.Z wla < sint.Z wix2 by rw [Hlav, Hwix2]; exact h4)]
              rw [if_neg (by rw [decide_eq_true (And.intro h3 h4)]; decide)] at Ho
              obtain ⟨fdv, hfd, Ho⟩ := bind_ok (m := s.firstDiff _ m) Ho
              wpx
              wp_apply wp_fd p s wk gm m fdv $$ [Hs Hm] as %wfd %Hwfd
              · iframe Hs Hm; ipureintro; exact ⟨Hk0, Hk1, by omega, hfd⟩
              wpx
              wp_apply wp_load_at g.Snap' wk sv Hk0 $$ [Hsv]
              · iexact Hsv
              wpx
              by_cases h5 : fdv > (s.snap[sint.nat wk]!.length : Int)
              · rw [decide_eq_true (show sint.Z sv.len < sint.Z wfd by rw [Hsnl, Hwfd]; exact h5)]
                rw [if_neg (by rw [decide_eq_true h5]; decide)] at Ho
                obtain ⟨ix3, hix3, Ho⟩ := bind_ok (m := ev.index_) Ho
                rw [hix] at hix3; cases hix3
                obtain ⟨ix4, hix4, Ho⟩ := bind_ok (m := ev.index_) Ho
                rw [hix] at hix4; cases hix4
                obtain ⟨ix5, hix5, Ho⟩ := bind_ok (m := ev.index_) Ho
                rw [hix] at hix5; cases hix5
                simp only [pure_ok, ok_bind] at Ho; cases Ho
                wpx
                wp_apply wp_clone p s $$ [Hs] as %q Hq
                · iexact Hs
                wpx
                wp_apply wp_sl g.Log' s.log wk gm.Entries' m.entries $$ [HLog Hme] as %ol #Hol
                · iframe HLog Hme; ipureintro; rw [HWf.len_log]; exact Hk1
                wpx
                wp_apply wp_set_log q s ol (setLog s.log (sint.Z wk) m.entries) (by unfold setLog setAt; rw [if_neg (by omega), List.length_set, HWf.len_log]) $$ [Hq Hol] as Hq
                · iframe Hq Hol
                wpx
                wp_apply wp_eix e ev ix $$ [He] as %wix3 %Hwix3
                · iframe He; ipureintro; exact hix
                wpx
                wp_apply wp_si g.Base' s.base wk wix3 $$ [HBase] as %ob #Hob
                · iframe HBase; ipureintro; rw [HWf.len_base]; exact Hk1
                wpx
                wp_apply wp_set_base q { s with log := setLog s.log (sint.Z wk) m.entries } ob (setInt s.base (sint.Z wk) (sint.Z wix3)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_base]) $$ [Hq Hob] as Hq
                · iframe Hq Hob
                wpx
                wp_apply wp_sl g.Snap' s.snap wk gm.Entries' m.entries $$ [HSnap Hme] as %osn #Hosn
                · iframe HSnap Hme; ipureintro; rw [HWf.len_snap]; exact Hk1
                wpx
                wp_apply wp_set_snap q { s with log := setLog s.log (sint.Z wk) m.entries, base := setInt s.base (sint.Z wk) (sint.Z wix3) } osn (setLog s.snap (sint.Z wk) m.entries) (by unfold setLog setAt; rw [if_neg (by omega), List.length_set, HWf.len_snap]) $$ [Hq Hosn] as Hq
                · iframe Hq Hosn
                wpx
                wp_apply wp_eix e ev ix $$ [He] as %wix4 %Hwix4
                · iframe He; ipureintro; exact hix
                wpx
                wp_apply wp_si g.LastApplied' s.lastApplied wk wix4 $$ [HLastApplied] as %ola #Hola
                · iframe HLastApplied; ipureintro; rw [HWf.len_lastApplied]; exact Hk1
                wpx
                wp_apply wp_set_lastApplied q { s with log := setLog s.log (sint.Z wk) m.entries, base := setInt s.base (sint.Z wk) (sint.Z wix3), snap := setLog s.snap (sint.Z wk) m.entries } ola (setInt s.lastApplied (sint.Z wk) (sint.Z wix4)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_lastApplied]) $$ [Hq Hola] as Hq
                · iframe Hq Hola
                wpx
                wp_apply wp_eix e ev ix $$ [He] as %wix5 %Hwix5
                · iframe He; ipureintro; exact hix
                wpx
                wp_apply wp_sc g.Confirmed' s.confirmed wk _ { term := m.term, index := sint.Z wix5 } $$ [HConfirmed] as %oc #Hoc
                · iframe HConfirmed; isplitr
                  · ipureintro; exact ⟨Hmr.2.2.2.1, rfl⟩
                  ipureintro; rw [HWf.len_confirmed]; exact Hk1
                wpx
                wp_apply wp_set_confirmed q { s with log := setLog s.log (sint.Z wk) m.entries, base := setInt s.base (sint.Z wk) (sint.Z wix3), snap := setLog s.snap (sint.Z wk) m.entries, lastApplied := setInt s.lastApplied (sint.Z wk) (sint.Z wix4) } oc (setConfirmed s.confirmed (sint.Z wk) { term := m.term, index := sint.Z wix5 }) (by unfold setConfirmed setAt; rw [if_neg (by omega), List.length_set, HWf.len_confirmed]) $$ [Hq Hoc] as Hq
                · iframe Hq Hoc
                wpx
                rw [Hwix3, Hwix4, Hwix5, hk'] at *
                wp_apply wp_pre p s wk $$ [Hs] as %up Hup
                · iframe Hs; ipureintro; exact hkr
                wpx
                wp_apply wp_set_undo_keep up _ (W64 0) $$ [Hup] as Hup
                · iexact Hup
                wpx
                icases logsRO_at _ _ wk (by rw [HWf.len_log]; exact hkr) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
                wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
                · iexact Hlv
                wpx
                wp_apply wp_set_undo_suffix up _ lv _ $$ [Hup Hl] as Hup
                · iframe Hup Hl
                wpx
                wp_apply wp_rem p s q _ wk up _ $$ [Hs Hq Hup] as %q2 Hq2
                · iframe Hs Hq Hup; ipureintro; exact ⟨Hk0, Hk1, rfl⟩
                wpx
                rw [show sint.Z (W64 0) = 0 from rfl]
                iapply HΦ; iunfold succOwn; isplitr
                · ipureintro; rfl
                iexact Hq2
              · rw [decide_eq_false (show ¬ sint.Z sv.len < sint.Z wfd by rw [Hsnl, Hwfd]; exact h5)]
                rw [if_pos (by rw [decide_eq_false h5]; decide)] at Ho; cases Ho
                wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
            · rw [decide_eq_false (show ¬ sint.Z wla < sint.Z wix2 by rw [Hlav, Hwix2]; exact h4)]
              rw [if_pos (by rw [decide_eq_false (fun h => h4 h.2)]; decide)] at Ho; cases Ho
              wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
          · rw [decide_eq_false (show ¬ sint.Z sv.len < sint.Z wix by rw [Hsnl, Hwix]; exact h3)]
            rw [if_pos (by rw [decide_eq_false (fun h => h3 h.1)]; decide)] at Ho; cases Ho
            wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        · rw [decide_eq_false (show ¬ gm.Term' = wct by rw [sint_eq_iff, Hmr.2.2.2.1, Hctv]; exact h2)]
          rw [if_pos (by simpa [bne_iff_ne] using h2)] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  rw [if_neg (by simpa using Hif)] at Ho
  obtain ⟨q, hq, Ho⟩ := bind_ok (m := ev.index_) Ho
  have hqb : numOk q := by rw [WOps.Event.index__eq hq]; exact hnums.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold numOk at hqb
  icases logsRO_at _ _ wk (by rw [HWf.len_snap]; exact hkr) $$ HSnap with ⟨%sv, #Hsv, #Hsn⟩
  ihave %Hsnl := logRO_len _ _ $$ Hsn
  wpx
  wp_apply wp_eix e ev q $$ [He] as %wq %Hwq
  · iframe He; ipureintro; exact hq
  wpx
  wp_apply wp_load_at g.Snap' wk sv Hk0 $$ [Hsv]
  · iexact Hsv
  wpx
  by_cases h1 : q ≤ (s.snap[sint.nat wk]!.length : Int)
  · rw [decide_eq_true (show sint.Z wq ≤ sint.Z sv.len by rw [Hsnl, Hwq]; exact h1)]
    rw [if_pos h1] at Ho; cases Ho
    wpx
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    wpx
    iapply HΦ; iunfold succOwn; isplitr
    · ipureintro; rfl
    iexact Hq
  rw [decide_eq_false (show ¬ sint.Z wq ≤ sint.Z sv.len by rw [Hsnl, Hwq]; exact h1)]
  rw [if_neg h1] at Ho
  obtain ⟨c1, hc1, Ho⟩ := bind_ok Ho
  icases logsRO_at _ _ wk (by rw [HWf.len_log]; exact hkr) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
  ihave %Hll := logRO_len _ _ $$ Hl
  wpx
  wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
  · iexact Hlv
  wpx
  by_cases h2 : q ≤ (s.log[sint.nat wk]!.length : Int)
  · rw [decide_eq_true (show sint.Z wq ≤ sint.Z lv.len by rw [Hll, Hwq]; exact h2)]
    simp only [decide_eq_true h2, pure_ok, andM_ok_true] at hc1
    obtain ⟨en, hen, hc1⟩ := bind_ok hc1
    obtain ⟨et, het, hc1⟩ := bind_ok hc1
    cases hc1
    wpx
    wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
    · iexact Hlv
    wpx
    wp_apply wp_at lv _ wq en $$ [Hl] as %ge %Hge
    · iframe Hl; ipureintro; rw [Hwq]; exact hen
    wpx
    wp_apply wp_eterm e ev et $$ [He] as %wet %Hwet
    · iframe He; ipureintro; exact het
    wpx
    by_cases h3 : en.term = et
    · rw [decide_eq_true (show ge.Term' = wet by rw [sint_eq_iff, Hge.1, Hwet]; exact h3)]
      have e3 : (en.term == et) = true := beq_iff_eq.mpr h3
      simp only [e3, Bool.not_true, Bool.false_eq_true, if_false] at Ho
      obtain ⟨sk, hsk, Ho⟩ := bind_ok (m := s.skipped _ _) Ho
      have hq1 : sint.Z (wq + W64 1) = q + 1 := by
        rw [sint_add (by rw [Hwq, sint_one]; omega) (by rw [Hwq, sint_one]; omega), Hwq, sint_one]
      wpx
      wp_apply wp_skip p s wk (wq + W64 1) sk $$ [Hs]
      · iframe Hs; ipureintro
        refine ⟨Hk0, Hk1, Hbd, by rw [hq1]; unfold bigOk; omega, by rw [hq1]; exact hsk⟩
      wpx
      cases sk
      · simp only [Bool.false_eq_true, if_false] at Ho
        obtain ⟨c, hc, Ho⟩ := bind_ok (m := ev.commit_) Ho
        obtain ⟨so, hso, Ho⟩ := bind_ok (m := s.seeCommit s _ c) Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q0 Hq0
        · iexact Hs
        wpx
        wp_apply wp_cmt e ev c $$ [He] as %wc %Hwc
        · iframe He; ipureintro; exact hc
        wpx
        wp_apply wp_see p s q0 s wk wc so $$ [Hs Hq0] as %q1 %ok1 Hq1
        · iframe Hs Hq0; ipureintro; exact ⟨Hk0, Hk1, rfl, Hbd, by rw [Hwc]; exact hso⟩
        wpx
        cases so with
        | none =>
          iunfold succOwn at Hq1
          icases Hq1 with %hok
          subst hok
          simp only at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        | some ns =>
          iunfold succOwn at Hq1
          icases Hq1 with ⟨%hok, Hq1⟩
          subst hok
          simp only at Ho
          have hcfg : ns.cfg = s.cfg := State.seeCommit_cfg hso
          iunfold stateOwn at Hq1
          icases Hq1 with ⟨%gn, Hpn, #Hfn⟩
          ihave ⟨#HnCI, %HnWf⟩ := stateFields_commitIndex gn ns $$ Hfn
          icases intsRO_at gn.CommitIndex' ns.commitIndex wk (by rw [HnWf.len_commitIndex, hcfg]; exact hkr) $$ HnCI with ⟨%wci, #Hwci, %Hwciv⟩
          wpx
          wp_apply wp_load_at gn.CommitIndex' wk wci Hk0 $$ [Hwci]
          · iexact Hwci
          wpx
          by_cases h4 : q ≤ ns.commitIndex[sint.nat wk]!
          · rw [decide_eq_true (show sint.Z wq ≤ sint.Z wci by rw [Hwq, Hwciv]; exact h4)]
            rw [if_neg (by simpa using h4)] at Ho
            obtain ⟨ml, hml, Ho⟩ := bind_ok (m := s.machine _ q) Ho
            cases Ho
            ihave Hq1 : stateOwn q1 ns $$ [Hpn Hfn]
            · iunfold stateOwn; iexists gn; iframe Hpn Hfn
            icases intsRO_at _ _ wk (by rw [HWf.len_lastApplied]; exact hkr) $$ HLastApplied with ⟨%wla, #Hla, %Hlav⟩
            wpx
            wp_apply wp_load_at g.LastApplied' wk wla Hk0 $$ [Hla]
            · iexact Hla
            wpx
            wp_apply wp_max wla wq as %wm %Hwm
            wpx
            wp_apply wp_si g.LastApplied' s.lastApplied wk wm $$ [HLastApplied] as %ola #Hola
            · iframe HLastApplied; ipureintro; rw [HWf.len_lastApplied]; exact Hk1
            wpx
            wp_apply wp_set_lastApplied q1 ns ola (setInt s.lastApplied (sint.Z wk) (sint.Z wm)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_lastApplied, hcfg]) $$ [Hq1 Hola] as Hq1
            · iframe Hq1 Hola
            wpx
            wp_apply wp_mach p s wk wq ml $$ [Hs] as %mu #Hmu
            · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hbd, by rw [Hwq]; exact hml⟩
            wpx
            wp_apply wp_sl g.Snap' s.snap wk mu ml $$ [HSnap Hmu] as %osn #Hosn
            · iframe HSnap Hmu; ipureintro; rw [HWf.len_snap]; exact Hk1
            wpx
            wp_apply wp_set_snap q1 { ns with lastApplied := setInt s.lastApplied (sint.Z wk) (sint.Z wm) } osn (setLog s.snap (sint.Z wk) ml) (by unfold setLog setAt; rw [if_neg (by omega), List.length_set, HWf.len_snap, hcfg]) $$ [Hq1 Hosn] as Hq1
            · iframe Hq1 Hosn
            wpx
            wp_apply wp_pre p s wk $$ [Hs] as %up Hup
            · iframe Hs; ipureintro; exact hkr
            wpx
            wp_apply wp_rem p s q1 _ wk up _ $$ [Hs Hq1 Hup] as %q2 Hq2
            · iframe Hs Hq1 Hup; ipureintro; exact ⟨Hk0, Hk1, hcfg⟩
            wpx
            rw [hk', Hwm, Hlav, Hwq]
            iapply HΦ; iunfold succOwn; isplitr
            · ipureintro; rfl
            iexact Hq2
          · rw [decide_eq_false (show ¬ sint.Z wq ≤ sint.Z wci by rw [Hwq, Hwciv]; exact h4)]
            rw [if_pos (by simpa using h4)] at Ho; cases Ho
            wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      · simp only [if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    · rw [decide_eq_false (show ¬ ge.Term' = wet by rw [sint_eq_iff, Hge.1, Hwet]; exact h3)]
      have e3 : (en.term == et) = false := beq_eq_false_iff_ne.mpr h3
      simp only [e3, Bool.not_false, if_true] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  · rw [decide_eq_false (show ¬ sint.Z wq ≤ sint.Z lv.len by rw [Hll, Hwq]; exact h2)]
    simp only [decide_eq_false h2, pure_ok, andM_ok_false] at hc1
    cases hc1
    simp only [Bool.not_false, if_true] at Ho; cases Ho
    wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial

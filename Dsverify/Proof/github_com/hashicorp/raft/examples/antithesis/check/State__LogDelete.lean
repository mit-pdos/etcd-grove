/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.LogDelete`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LogDelete
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__to
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__from
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__CompactLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Pre
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Remember
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__DeleteSuffix
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.ReplyLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.OkP

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- `LogDelete`'s test of a request for DeleteSuffix (B 199-203). -/
def State.ldOkB (s : State) (n : Str) (k : Nat) (f : Int) (m : Fact) : Bool :=
  m.type == go!"append" && m.dst == n && m.term == s.currentTerm[k]! && decide (f > m.prevLogIndex) &&
    decide (f - m.prevLogIndex ≤ m.entries.length)

/-- The step of `LogDelete`'s `witnesses` fold. -/
def State.ldStep (s : State) (n : Str) (k : Nat) (f : Int) (acc : Option State) (m : Fact) :
    EvalM (Option State) := do
  if !(← (Pure.pure (s.ldOkB n k f m) : EvalM Bool)) then return acc
  match ← s.deleteSuffix k m (f - m.prevLogIndex) with
  | none => return acc
  | some w =>
    match acc with
    | some ns =>
      if !(entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!) then
        nondet "log.delete: two requests delete differently"
      return some ns
    | none => return some w

theorem State.ldStep_cases {s : State} {n : Str} {k : Nat} {f : Int} {acc r : Option State} {m : Fact}
    (h : s.ldStep n k f acc m = .ok r) :
    (s.ldOkB n k f m = false → r = acc) ∧
    (s.ldOkB n k f m = true → ∃ o', s.deleteSuffix k m (f - m.prevLogIndex) = .ok o' ∧ (o' = none → r = acc) ∧
      ∀ w, o' = some w → (acc = none → r = some w) ∧ ∀ ns, acc = some ns →
        (entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!) = true ∧ r = some ns) := by
  unfold State.ldStep at h
  cases hb : s.ldOkB n k f m
  · simp only [hb, pure_ok, ok_bind, Bool.not_false, if_true] at h
    cases h
    exact ⟨fun _ => rfl, fun h' => absurd h' (by simp)⟩
  · refine ⟨fun h' => absurd h' (by simp), fun _ => ?_⟩
    simp only [hb, pure_ok, ok_bind, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨o', ho', h⟩ := bind_ok h
    refine ⟨o', ho', fun hn => ?_, fun w hw => ?_⟩
    · subst hn; simp only [pure_ok] at h; cases h; rfl
    · subst hw
      refine ⟨fun ha => ?_, fun ns hns => ?_⟩
      · subst ha; simp only [pure_ok] at h; cases h; rfl
      · subst hns
        simp only at h
        cases he : (entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!)
        · simp only [he, Bool.not_false, if_true] at h
          obtain ⟨_, h1, _⟩ := bind_ok h
          exact absurd h1 (nondet_ne_ok _ _)
        · simp only [he, Bool.not_true, Bool.false_eq_true, if_false, pure_ok, ok_bind] at h
          cases h; exact ⟨rfl, rfl⟩

theorem State.deleteSuffix_cfg {s ns : State} {k : Nat} {m : Fact} {q : Int}
    (h : s.deleteSuffix k m q = .ok (some ns)) : ns.cfg = s.cfg := by
  unfold State.deleteSuffix at h
  repeat' (first | split at h | (obtain ⟨_, _, h⟩ := bind_ok h))
  all_goals first | (cases h; rfl) | cases h | (simp at h) | skip

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- `LogDelete`'s `out` (a `*State`): nil for `none`, an owned successor of the configuration `c`. -/
@[reducible] def ldOut (c : Config) (op : Loc) : Option State → IProp GF
  | none => iprop(⌜op = null⌝)
  | some st => iprop(stateOwn op st ∗ ⌜st.cfg = c⌝)

theorem confirmedRel_eq_iff {g1 g2 : G.Confirmed} {c1 c2 : Confirmed} (h1 : confirmedRel g1 c1)
    (h2 : confirmedRel g2 c2) : g1 = g2 ↔ c1 = c2 := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  cases g1; cases g2; cases c1; cases c2
  simp only at a1 b1 a2 b2
  subst a1 b1 a2 b2
  constructor
  · intro h; cases h; rfl
  · intro h
    simp only [Confirmed.mk.injEq] at h
    obtain ⟨h3, h4⟩ := h
    have e3 := (sint_eq_iff _ _).2 h3
    have e4 := (sint_eq_iff _ _).2 h4
    subst e3 e4; rfl

/-- A state's `Log` and `Confirmed` and its shape, from its fields. -/
theorem stateFields_logConf (g : G.State) (s : State) :
    stateFields (GF := GF) g s ⊢ logsRO g.Log' s.log ∗ confirmedsRO g.Confirmed' s.confirmed ∗ ⌜s.Wf⌝ := by
  iintro #Hf
  iNamed Hf
  iframe HLog HConfirmed
  ipureintro; exact HWf



set_option maxHeartbeats 1600000 in
set_option goose.wp.extras false in
theorem State.LogDelete.wp_proof
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_to : Event.to.spec (GF := GF) (hG := hG))
    (wp_from : Event.«from».spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_cl : State.CompactLog.spec (GF := GF) (hG := hG))
    (wp_pre : State.Pre.spec (GF := GF) (hG := hG))
    (wp_rem : State.Remember.spec (GF := GF) (hG := hG))
    (wp_ds : State.DeleteSuffix.spec (GF := GF) (hG := hG))
    (wp_ee : EntriesEqual.spec (GF := GF) (hG := hG))
    (wp_ss : SubSeq.spec (GF := GF) (hG := hG)) :
    State.LogDelete.spec (GF := GF) (hG := hG) := by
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
  unfold State.logDelete at Ho
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  wpx
  cases hr : s.ready.has n
  · rw [hr] at Ho; simp only [Bool.not_false, if_true] at Ho; cases Ho
    wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  rw [hr, if_neg (by decide)] at Ho
  obtain ⟨k, hk, Ho⟩ := bind_ok (m := s.idx n) Ho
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
  extract_lets out0 cnt0 J4 src0 J3 J2 out1 J1 cnt1 at Ho
  icases intsRO_at _ _ wk (by rw [HWf.len_junk]; exact hkr) $$ HJunk with ⟨%wj, #Hj, %Hjv⟩
  icases intsRO_at _ _ wk (by rw [HWf.len_base]; exact hkr) $$ HBase with ⟨%wb, #Hb, %Hbv⟩
  icases logsRO_at _ _ wk (by rw [HWf.len_log]; exact hkr) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
  ihave %Hll := logRO_len _ _ $$ Hl
  have hbB : -2 ^ 62 < s.base[sint.nat wk]! ∧ s.base[sint.nat wk]! < 2 ^ 62 :=
    numIn.lt hbb (hW.base _ (getElem!_mem (by rw [HWf.len_base]; exact hkN)))
  have hz : sint.Z (W64 0) = 0 := rfl
  -- phase 1: the old log a snapshot replaced
  obtain ⟨c1, hc1, Ho⟩ := bind_ok Ho
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ s_ptr ↦ p ∗ ev_ptr ↦ e ∗ n_ptr ↦ n ∗ k_ptr ↦ wk ∗ ∃ (op : Loc) (wc : w64) (ov : Option State),
      out_ptr ↦ op ∗ count_ptr ↦ wc ∗ ldOut s.cfg op ov ∗ ⌜0 ≤ sint.Z wc ∧ sint.Z wc ≤ 1 ∧ J1 () ov (sint.nat wc) = .ok o⌝)) $$ [s ev n k out count]
  · wpx
    wp_apply wp_load_at g.Junk' wk wj Hk0 $$ [Hj]
    · iexact Hj
    wpx
    by_cases hj : s.junk[sint.nat wk]! > 0
    · rw [decide_eq_true (show sint.Z wj > sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_true hj, pure_ok, andM_ok_true] at hc1
      obtain ⟨t, ht, hc1⟩ := bind_ok hc1
      cases hc1
      wpx
      wp_apply wp_to e ev t $$ [He] as %wt %Hwt
      · iframe He; ipureintro; exact ht
      wpx
      wp_apply wp_load_at g.Junk' wk wj Hk0 $$ [Hj]
      · iexact Hj
      wpx
      by_cases htj : t = s.junk[sint.nat wk]!
      · rw [decide_eq_true (show wt = wj by rw [sint_eq_iff, Hwt, Hjv]; exact htj)]
        simp only [beq_iff_eq.mpr htj, if_true] at Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        isplitr
        · ipureintro; rfl
        iframe s ev n k
        iexists q, _, (some s)
        isplitl [out]
        · iexact out
        isplitl [count]
        · iexact count
        isplitl [Hq]
        · simp only [ldOut]; iframe Hq
        ipureintro
        exact ⟨by word, by word, Ho⟩
      · rw [decide_eq_false (show ¬ wt = wj by rw [sint_eq_iff, Hwt, Hjv]; exact htj)]
        simp only [beq_eq_false_iff_ne.mpr htj, Bool.false_eq_true, if_false] at Ho
        wpx
        isplitr
        · ipureintro; rfl
        iframe s ev n k
        iexists _, _, out0
        isplitl [out]
        · iexact out
        isplitl [count]
        · iexact count
        rw [show out0 = none from rfl]
        simp only [ldOut]
        isplitr
        · ipureintro; rfl
        ipureintro
        exact ⟨by word, by word, Ho⟩
    · rw [decide_eq_false (show ¬ sint.Z wj > sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_false hj, pure_ok, andM_ok_false] at hc1
      cases hc1
      simp only [Bool.false_eq_true, if_false] at Ho
      wpx
      isplitr
      · ipureintro; rfl
      iframe s ev n k
      iexists _, _, out0
      isplitl [out]
      · iexact out
      isplitl [count]
      · iexact count
      rw [show out0 = none from rfl]
      simp only [ldOut]
      isplitr
      · ipureintro; rfl
      ipureintro
      exact ⟨by word, by word, Ho⟩
  iintro %v ⟨%Hv, s, ev, n, k, %op, %wc, %ov, out, count, Hov, %Hinv⟩
  subst Hv
  obtain ⟨hw0, hw1, Ho⟩ := Hinv
  simp only [J1] at Ho
  -- phase 2: a range already compacted
  obtain ⟨c2, hc2, Ho⟩ := bind_ok Ho
  wpx
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ s_ptr ↦ p ∗ ev_ptr ↦ e ∗ n_ptr ↦ n ∗ k_ptr ↦ wk ∗ ∃ (op : Loc) (wc : w64) (ov : Option State),
      out_ptr ↦ op ∗ count_ptr ↦ wc ∗ ldOut s.cfg op ov ∗ ⌜0 ≤ sint.Z wc ∧ sint.Z wc ≤ 2 ∧ J2 () ov (sint.nat wc) = .ok o⌝)) $$ [s ev n k out count Hov]
  · wpx
    wp_apply wp_load_at g.Junk' wk wj Hk0 $$ [Hj]
    · iexact Hj
    wpx
    by_cases hj : s.junk[sint.nat wk]! ≤ 0
    · rw [decide_eq_true (show sint.Z wj ≤ sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_true hj, pure_ok, andM_ok_true] at hc2
      obtain ⟨t, ht, hc2⟩ := bind_ok hc2
      cases hc2
      wpx
      wp_apply wp_to e ev t $$ [He] as %wt %Hwt
      · iframe He; ipureintro; exact ht
      wpx
      wp_apply wp_load_at g.Base' wk wb Hk0 $$ [Hb]
      · iexact Hb
      wpx
      by_cases htb : t ≤ s.base[sint.nat wk]!
      · rw [decide_eq_true (show sint.Z wt ≤ sint.Z wb by rw [Hwt, Hbv]; exact htb)]
        simp only [decide_eq_true htb, if_true] at Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        have hwc1 : sint.Z (wc + W64 1) = sint.Z wc + 1 := sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega)
        isplitr
        · ipureintro; rfl
        iframe s ev n k
        iexists q, _, (some s)
        isplitl [out]
        · iexact out
        isplitl [count]
        · iexact count
        isplitl [Hq]
        · simp only [ldOut]; iframe Hq
        ipureintro
        refine ⟨by omega, by omega, ?_⟩
        rw [show sint.nat (wc + W64 1) = sint.nat wc + 1 by word]; exact Ho
      · rw [decide_eq_false (show ¬ sint.Z wt ≤ sint.Z wb by rw [Hwt, Hbv]; exact htb)]
        simp only [decide_eq_false htb, Bool.false_eq_true, if_false] at Ho
        wpx
        isplitr
        · ipureintro; rfl
        iframe s ev n k
        iexists _, _, ov
        isplitl [out]
        · iexact out
        isplitl [count]
        · iexact count
        isplitl [Hov]
        · iexact Hov
        ipureintro
        exact ⟨hw0, by omega, Ho⟩
    · rw [decide_eq_false (show ¬ sint.Z wj ≤ sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_false hj, pure_ok, andM_ok_false] at hc2
      cases hc2
      simp only [Bool.false_eq_true, if_false] at Ho
      wpx
      isplitr
      · ipureintro; rfl
      iframe s ev n k
      iexists _, _, ov
      isplitl [out]
      · iexact out
      isplitl [count]
      · iexact count
      isplitl [Hov]
      · iexact Hov
      ipureintro
      exact ⟨hw0, by omega, Ho⟩
  iintro %v ⟨%Hv, s, ev, n, k, %op, %wc, %ov, out, count, Hov, %Hinv⟩
  subst Hv
  obtain ⟨hw0, hw1, Ho⟩ := Hinv
  simp only [J2] at Ho
  -- phase 3: CompactLog
  obtain ⟨c3, hc3, Ho⟩ := bind_ok Ho
  wpx
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ s_ptr ↦ p ∗ ev_ptr ↦ e ∗ n_ptr ↦ n ∗ k_ptr ↦ wk ∗ ∃ (op : Loc) (wc : w64) (ov : Option State),
      out_ptr ↦ op ∗ count_ptr ↦ wc ∗ ldOut s.cfg op ov ∗ ⌜0 ≤ sint.Z wc ∧ sint.Z wc ≤ 3 ∧ J3 () ov (sint.nat wc) = .ok o⌝)) $$ [s ev n k out count Hov]
  · wpx
    wp_apply wp_load_at g.Junk' wk wj Hk0 $$ [Hj]
    · iexact Hj
    wpx
    by_cases hj : s.junk[sint.nat wk]! ≤ 0
    · rw [decide_eq_true (show sint.Z wj ≤ sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_true hj, pure_ok, andM_ok_true] at hc3
      obtain ⟨f, hf, hc3⟩ := bind_ok hc3
      cases hc3
      wpx
      wp_apply wp_from e ev f $$ [He] as %wf %Hwf
      · iframe He; ipureintro; exact hf
      wpx
      wp_apply wp_load_at g.Base' wk wb Hk0 $$ [Hb]
      · iexact Hb
      wpx
      have hb1 : sint.Z (wb + W64 1) = s.base[sint.nat wk]! + 1 := by
        rw [sint_add (by rw [Hbv, sint_one]; omega) (by rw [Hbv, sint_one]; omega), Hbv, sint_one]
      by_cases hfb : f ≤ s.base[sint.nat wk]! + 1
      · rw [decide_eq_true (show sint.Z wf ≤ sint.Z (wb + W64 1) by rw [Hwf, hb1]; exact hfb)]
        simp only [decide_eq_true hfb, if_true] at Ho
        obtain ⟨t, ht, Ho⟩ := bind_ok (m := ev.to_) Ho
        wpx
        wp_apply wp_to e ev t $$ [He] as %wt %Hwt
        · iframe He; ipureintro; exact ht
        wpx
        wp_apply wp_cl p s wk wt (s.compactLog (sint.nat wk) t) $$ [Hs] as %q %okc Hq
        · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [Hwt]⟩
        wpx
        cases hcl : s.compactLog (sint.nat wk) t with
        | none =>
          simp only [succOwn]
          icases Hq with %hok
          subst hok
          rw [hcl] at Ho
          simp only at Ho
          wpx
          isplitr
          · ipureintro; rfl
          iframe s ev n k
          iexists _, _, ov
          isplitl [out]
          · iexact out
          isplitl [count]
          · iexact count
          isplitl [Hov]
          · iexact Hov
          ipureintro
          exact ⟨hw0, by omega, Ho⟩
        | some w =>
          simp only [succOwn]
          icases Hq with ⟨%hok, Hq⟩
          subst hok
          rw [hcl] at Ho
          simp only at Ho
          wpx
          wp_apply wp_pre p s wk $$ [Hs] as %up Hup
          · iframe Hs; ipureintro; exact hkr
          wpx
          wp_apply wp_rem p s q w wk up _ $$ [Hs Hq Hup] as %q2 Hq2
          · iframe Hs Hq Hup; ipureintro; exact ⟨Hk0, Hk1, State.compactLog_cfg hcl⟩
          wpx
          have hwc1 : sint.Z (wc + W64 1) = sint.Z wc + 1 := sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega)
          isplitr
          · ipureintro; rfl
          iframe s ev n k
          iexists q2, _, (some (s.remember w (sint.nat wk) (s.pre (sint.nat wk))))
          isplitl [out]
          · iexact out
          isplitl [count]
          · iexact count
          isplitl [Hq2]
          · simp only [ldOut]; iframe Hq2; ipureintro; rw [State.remember_cfg]; exact State.compactLog_cfg hcl
          ipureintro
          refine ⟨by omega, by omega, ?_⟩
          rw [show sint.nat (wc + W64 1) = sint.nat wc + 1 by word]; exact Ho
      · rw [decide_eq_false (show ¬ sint.Z wf ≤ sint.Z (wb + W64 1) by rw [Hwf, hb1]; exact hfb)]
        simp only [decide_eq_false hfb, Bool.false_eq_true, if_false] at Ho
        wpx
        isplitr
        · ipureintro; rfl
        iframe s ev n k
        iexists _, _, ov
        isplitl [out]
        · iexact out
        isplitl [count]
        · iexact count
        isplitl [Hov]
        · iexact Hov
        ipureintro
        exact ⟨hw0, by omega, Ho⟩
    · rw [decide_eq_false (show ¬ sint.Z wj ≤ sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_false hj, pure_ok, andM_ok_false] at hc3
      cases hc3
      simp only [Bool.false_eq_true, if_false] at Ho
      wpx
      isplitr
      · ipureintro; rfl
      iframe s ev n k
      iexists _, _, ov
      isplitl [out]
      · iexact out
      isplitl [count]
      · iexact count
      isplitl [Hov]
      · iexact Hov
      ipureintro
      exact ⟨hw0, by omega, Ho⟩
  iintro %v ⟨%Hv, s, ev, n, k, %op, %wc, %ov, out, count, Hov, %Hinv⟩
  subst Hv
  obtain ⟨hw0, hw1, Ho⟩ := Hinv
  simp only [J3] at Ho
  -- phase 4: DeleteSuffix
  obtain ⟨c4, hc4, Ho⟩ := bind_ok Ho
  wpx
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ s_ptr ↦ p ∗ ev_ptr ↦ e ∗ n_ptr ↦ n ∗ k_ptr ↦ wk ∗ ∃ (op : Loc) (wc : w64) (ov : Option State),
      out_ptr ↦ op ∗ count_ptr ↦ wc ∗ ldOut s.cfg op ov ∗ ⌜0 ≤ sint.Z wc ∧ sint.Z wc ≤ 4 ∧ J4 () ov (sint.nat wc) = .ok o⌝)) $$ [s ev n k out count Hov]
  · wpx
    wp_apply wp_load_at g.Junk' wk wj Hk0 $$ [Hj]
    · iexact Hj
    wpx
    by_cases hj : s.junk[sint.nat wk]! ≤ 0
    · rw [decide_eq_true (show sint.Z wj ≤ sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_true hj, pure_ok, andM_ok_true] at hc4
      unfold andM at hc4
      obtain ⟨c5, hc5, hc4⟩ := bind_ok hc4
      obtain ⟨f, hf, hc5⟩ := bind_ok hc5
      cases hc5
      have hfn : numOk f := by rw [WOps.Event.from__eq hf]; exact hnums.2.2.2.2.2.2.2.2.2.2.1
      unfold numOk at hfn
      wpx
      wp_apply wp_from e ev f $$ [He] as %wf %Hwf
      · iframe He; ipureintro; exact hf
      wpx
      wp_apply wp_load_at g.Base' wk wb Hk0 $$ [Hb]
      · iexact Hb
      wpx
      by_cases hfb : f > s.base[sint.nat wk]!
      · rw [decide_eq_true (show sint.Z wf > sint.Z wb by rw [Hwf, Hbv]; exact hfb)]
        simp only [decide_eq_true hfb, if_true] at hc4
        obtain ⟨t, ht, hc4⟩ := bind_ok hc4
        cases hc4
        wpx
        wp_apply wp_to e ev t $$ [He] as %wt %Hwt
        · iframe He; ipureintro; exact ht
        wpx
        wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
        · iexact Hlv
        wpx
        by_cases htl : t = (s.log[sint.nat wk]!.length : Int)
        · rw [decide_eq_true (show wt = lv.len by rw [sint_eq_iff, Hwt, Hll]; exact htl)]
          simp only [beq_iff_eq.mpr htl, if_true] at Ho
          obtain ⟨f2, hf2, Ho⟩ := bind_ok (m := ev.from_) Ho
          rw [hf] at hf2; cases hf2
          obtain ⟨dso, hds, Ho⟩ := bind_ok Ho
          wpx
          wp_apply wp_from e ev f $$ [He] as %wf2 %Hwf2
          · iframe He; ipureintro; exact hf
          wpx
          irename «from» => Hfrom
          have hdsE : s.msgs.foldlM (s.ldStep n (sint.nat wk) f) none = .ok dso := hds
          icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact hkr) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
          ihave #HM := HMsgs
          iunfold factsRO at HM
          icases HM with ⟨%gs, #Hgs, #Hrel⟩
          ihave %Hlen := ownSlice_len $$ Hgs
          ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
          ihave IH : iprop(∃ (iv : w64) (y : G.Fact) (dp : Loc) (acc : Option State),
              "i" ∷ i_ptr ↦ iv ∗ "m" ∷ m_ptr ↦ y ∗ "ds" ∷ ds_ptr ↦ dp ∗ "Hacc" ∷ ldOut s.cfg dp acc ∗
              "%Hn" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z g.Msgs'.len ∧
                (s.msgs.take (sint.nat iv)).foldlM (s.ldStep n (sint.nat wk) f) none = .ok acc⌝)
              $$ [i m ds]
          · iexists _, _, _, none
            iframe
            isplitr
            · simp only [ldOut]; ipureintro; rfl
            ipureintro
            refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; rfl⟩
          wp_for IH
          wp_if_destruct
          · have Hlt : sint.nat iv < gs.length := by rw [Hlen.1]; word
            have Hlt' : sint.nat iv < s.msgs.length := Hl ▸ Hlt
            have hn1' : sint.nat (iv + W64 1) = sint.nat iv + 1 := by word
            obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat iv]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
            obtain ⟨x, Hx⟩ : ∃ x, s.msgs[sint.nat iv]? = some x := ⟨_, List.getElem?_eq_getElem Hlt'⟩
            have hxW : x.Within bb := hW.msgs x (List.mem_of_getElem? Hx)
            have hxpl : -2 ^ 62 < x.prevLogIndex ∧ x.prevLogIndex < 2 ^ 62 := numIn.lt hbb hxW.1.2.2.2.1
            have hxel : (x.entries.length : Int) ≤ bb := by exact_mod_cast hxW.1.2.2.2.2.2.1.1
            ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => factRO (GF := GF) g x) Hy Hx $$ Hrel
            ihave #Hyx2 := Hyx
            iunfold factRO at Hyx2
            icases Hyx2 with ⟨%Hyr, #Hye⟩
            ihave %Hyel := logRO_len _ _ $$ Hye
            obtain ⟨acc', hst, htk⟩ := foldlM_take_step hdsE Hx Hn.2.2
            obtain ⟨hc1, hc2⟩ := State.ldStep_cases hst
            rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z g.Msgs'.len from ⟨Hn.1, Hif⟩))]
            wp_apply wp_load_slice_index g.Msgs' (sint.Z iv) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
            · isplitr
              · iexact Hgs
              ipureintro; exact Hy
            wpx
            have hsub : sint.Z (wf2 - y0.PrevLogIndex') = f - x.prevLogIndex := by
              rw [sint_sub (by rw [Hwf2, Hyr.2.2.2.2.2.2.1]; omega) (by rw [Hwf2, Hyr.2.2.2.2.2.2.1]; omega), Hwf2, Hyr.2.2.2.2.2.2.1]
            by_cases hok : s.ldOkB n (sint.nat wk) f x = true
            · have hok' := hok
              unfold State.ldOkB at hok'
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
              obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := hok'
              rw [decide_eq_true (show y0.Type' = go!"append" by rw [Hyr.1]; exact hA)]
              wpx
              rw [decide_eq_true (show y0.Dst' = n by rw [Hyr.2.2.1]; exact hB)]
              wpx
              wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
              · iexact Hct
              wpx
              rw [decide_eq_true (show y0.Term' = wct by rw [sint_eq_iff, Hyr.2.2.2.1, Hctv]; exact hC)]
              wpx
              rw [decide_eq_true (show sint.Z wf2 > sint.Z y0.PrevLogIndex' by rw [Hwf2, Hyr.2.2.2.2.2.2.1]; exact hD)]
              wpx
              rw [decide_eq_true (show sint.Z (wf2 - y0.PrevLogIndex') ≤ sint.Z y0.Entries'.len by rw [hsub, Hyel]; exact hE)]
              wpx
              obtain ⟨o', ho', hcn, hcs⟩ := hc2 hok
              wp_apply wp_ds p s wk y0 x (wf2 - y0.PrevLogIndex') o' $$ [Hs Hyx] as %wq %okd Hq
              · iframe Hs Hyx; ipureintro
                refine ⟨Hk0, Hk1, Hbd, by unfold bigOk; omega, by omega, by rw [hsub]; unfold bigOk; omega, by rw [hsub]; exact ho'⟩
              wpx
              cases o' with
              | none =>
                simp only [succOwn]
                icases Hq with %hok2
                subst hok2
                have hr := hcn rfl
                wpx
                wp_for_post
                iframe
                iexists _, _, _, acc
                iframe
                ipureintro
                refine ⟨by word, by word, ?_⟩
                rw [hn1', ← hr]; exact htk
              | some w =>
                simp only [succOwn]
                icases Hq with ⟨%hok2, Hq⟩
                subst hok2
                obtain ⟨hcsn, hcss⟩ := hcs w rfl
                wpx
                cases acc with
                | none =>
                  simp only [ldOut]
                  icases Hacc with %hdp
                  subst hdp
                  have hr := hcsn rfl
                  ihave Hld : ldOut s.cfg wq (some w) $$ [Hq]
                  · simp only [ldOut]; iframe Hq; ipureintro; exact State.deleteSuffix_cfg ho'
                  wpx
                  wp_for_post
                  iframe
                  iexists _, _, _, (some w)
                  iframe
                  ipureintro
                  refine ⟨by word, by word, ?_⟩
                  rw [hn1', ← hr]; exact htk
                | some ns =>
                  simp only [ldOut]
                  icases Hacc with ⟨Hns, %hnscfg⟩
                  obtain ⟨heq, hr⟩ := hcss ns rfl
                  simp only [Bool.and_eq_true] at heq
                  iunfold stateOwn at Hns
                  icases Hns with ⟨%gd, Hgd, #Hfd⟩
                  icases typedPointsto_not_null_dup _ _ _ $$ Hgd with ⟨Hgd, %Hnn⟩
                  rw [decide_eq_false Hnn]
                  ihave ⟨#HdL, #HdC, %HdWf⟩ := stateFields_logConf gd ns $$ Hfd
                  iunfold stateOwn at Hq
                  icases Hq with ⟨%gw, Hgw, #Hfw⟩
                  ihave ⟨#HwL, #HwC, %HwWf⟩ := stateFields_logConf gw w $$ Hfw
                  have hwcfg := State.deleteSuffix_cfg ho'
                  icases logsRO_at _ _ wk (by rw [HdWf.len_log, hnscfg]; exact hkr) $$ HdL with ⟨%dl, #Hdl, #Hdll⟩
                  icases logsRO_at _ _ wk (by rw [HwWf.len_log, hwcfg]; exact hkr) $$ HwL with ⟨%wl, #Hwl, #Hwll⟩
                  icases confirmedsRO_at _ _ wk (by rw [HdWf.len_confirmed, hnscfg]; exact hkr) $$ HdC with ⟨%dc, #Hdc, %Hdcr⟩
                  icases confirmedsRO_at _ _ wk (by rw [HwWf.len_confirmed, hwcfg]; exact hkr) $$ HwC with ⟨%wcf, #Hwc, %Hwcr⟩
                  wpx
                  wp_apply wp_load_at gd.Log' wk dl Hk0 $$ [Hdl]
                  · iexact Hdl
                  wpx
                  wp_apply wp_load_at gw.Log' wk wl Hk0 $$ [Hwl]
                  · iexact Hwl
                  wpx
                  wp_apply wp_ee dl _ wl _ $$ [Hdll Hwll]
                  · iframe Hdll Hwll
                  rw [heq.1]
                  wpx
                  wp_apply wp_load_at gd.Confirmed' wk dc Hk0 $$ [Hdc]
                  · iexact Hdc
                  wpx
                  wp_apply wp_load_at gw.Confirmed' wk wcf Hk0 $$ [Hwc]
                  · iexact Hwc
                  wpx
                  have hdw := (confirmedRel_eq_iff Hdcr Hwcr).2 (beq_iff_eq.1 heq.2)
                  subst hdw
                  rw [decide_eq_true (rfl : dc.Term' = dc.Term')]
                  wpx
                  try rw [decide_eq_true (rfl : dc.Index' = dc.Index')]
                  wpx
                  ihave Hld : ldOut s.cfg dp (some ns) $$ [Hgd]
                  · simp only [ldOut]
                    isplitl
                    · iunfold stateOwn; iexists gd; iframe Hgd Hfd
                    ipureintro; exact hnscfg
                  rw [decide_eq_false Hnn]
                  wpx
                  wp_for_post
                  iframe
                  iexists _, _, _, (some ns)
                  iframe
                  ipureintro
                  refine ⟨by word, by word, ?_⟩
                  rw [hn1', ← hr]; exact htk
            · have hr := hc1 (by simpa using hok)
              have hok' : ¬ (x.type = go!"append" ∧ x.dst = n ∧ x.term = s.currentTerm[sint.nat wk]! ∧ f > x.prevLogIndex ∧
                  f - x.prevLogIndex ≤ x.entries.length) := by
                rintro ⟨a, b, c, d, e⟩; apply hok; unfold State.ldOkB; simp [a, b, c, d, e]
              by_cases hA : x.type = go!"append"
              · rw [decide_eq_true (show y0.Type' = go!"append" by rw [Hyr.1]; exact hA)]
                wpx
                by_cases hB : x.dst = n
                · rw [decide_eq_true (show y0.Dst' = n by rw [Hyr.2.2.1]; exact hB)]
                  wpx
                  wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
                  · iexact Hct
                  wpx
                  by_cases hC : x.term = s.currentTerm[sint.nat wk]!
                  · rw [decide_eq_true (show y0.Term' = wct by rw [sint_eq_iff, Hyr.2.2.2.1, Hctv]; exact hC)]
                    wpx
                    by_cases hD : f > x.prevLogIndex
                    · rw [decide_eq_true (show sint.Z wf2 > sint.Z y0.PrevLogIndex' by rw [Hwf2, Hyr.2.2.2.2.2.2.1]; exact hD)]
                      wpx
                      have hE : ¬ (f - x.prevLogIndex ≤ x.entries.length) := fun hE => hok' ⟨hA, hB, hC, hD, hE⟩
                      rw [decide_eq_false (show ¬ sint.Z (wf2 - y0.PrevLogIndex') ≤ sint.Z y0.Entries'.len by rw [hsub, Hyel]; exact hE)]
                      wpx
                      wp_for_post
                      iframe
                      iexists _, _, _, acc
                      iframe
                      ipureintro
                      refine ⟨by word, by word, ?_⟩
                      rw [hn1', ← hr]; exact htk
                    · rw [decide_eq_false (show ¬ sint.Z wf2 > sint.Z y0.PrevLogIndex' by rw [Hwf2, Hyr.2.2.2.2.2.2.1]; exact hD)]
                      wpx
                      wp_for_post
                      iframe
                      iexists _, _, _, acc
                      iframe
                      ipureintro
                      refine ⟨by word, by word, ?_⟩
                      rw [hn1', ← hr]; exact htk
                  · rw [decide_eq_false (show ¬ y0.Term' = wct by rw [sint_eq_iff, Hyr.2.2.2.1, Hctv]; exact hC)]
                    wpx
                    wp_for_post
                    iframe
                    iexists _, _, _, acc
                    iframe
                    ipureintro
                    refine ⟨by word, by word, ?_⟩
                    rw [hn1', ← hr]; exact htk
                · rw [decide_eq_false (show ¬ y0.Dst' = n by rw [Hyr.2.2.1]; exact hB)]
                  wpx
                  wp_for_post
                  iframe
                  iexists _, _, _, acc
                  iframe
                  ipureintro
                  refine ⟨by word, by word, ?_⟩
                  rw [hn1', ← hr]; exact htk
              · rw [decide_eq_false (show ¬ y0.Type' = go!"append" by rw [Hyr.1]; exact hA)]
                wpx
                wp_for_post
                iframe
                iexists _, _, _, acc
                iframe
                ipureintro
                refine ⟨by word, by word, ?_⟩
                rw [hn1', ← hr]; exact htk
          · have h1 : sint.Z iv = sint.Z g.Msgs'.len := by have := Hn.2.1; omega
            have hnx : sint.nat iv = s.msgs.length := by
              rw [← Hl, Hlen.1, show sint.nat iv = (sint.Z iv).toNat from rfl, h1]
            have hav := Hn.2.2
            rw [hnx, List.take_length, hdsE] at hav
            cases hav
            wpx
            cases dso with
            | none =>
              simp only [ldOut]
              icases Hacc with %hdp
              subst hdp
              simp only at Ho
              wpx
              isplitr
              · ipureintro; rfl
              iframe s ev n k
              iexists _, _, ov
              isplitl [out]
              · iexact out
              isplitl [count]
              · iexact count
              isplitl [Hov]
              · iexact Hov
              ipureintro
              exact ⟨hw0, by omega, Ho⟩
            | some dsS =>
              simp only [ldOut]
              icases Hacc with ⟨Hds, %hdcfg⟩
              simp only at Ho
              obtain ⟨sub, hsub2, Ho⟩ := bind_ok (m := subSeq _ f _) Ho
              iunfold stateOwn at Hds
              icases Hds with ⟨%gd, Hgd, Hfd⟩
              icases typedPointsto_not_null_dup _ _ _ $$ Hgd with ⟨Hgd, %Hnn⟩
              rw [decide_eq_false Hnn]
              ihave Hds : stateOwn dp dsS $$ [Hgd Hfd]
              · iunfold stateOwn; iexists gd; iframe Hgd Hfd
              wpx
              wp_apply wp_pre p s wk $$ [Hs] as %up Hup
              · iframe Hs; ipureintro; exact hkr
              wpx
              wp_apply wp_set_undo_keep up _ (wf2 - W64 1) $$ [Hup] as Hup
              · iexact Hup
              wpx
              wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
              · iexact Hlv
              wpx
              wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
              · iexact Hlv
              wpx
              wp_apply wp_ss lv _ wf2 lv.len sub $$ [Hl] as %su #Hsu
              · iframe Hl; ipureintro; rw [Hwf2, Hll]; exact hsub2
              wpx
              wp_apply wp_set_undo_suffix up _ su sub $$ [Hup Hsu] as Hup
              · iframe Hup Hsu
              wpx
              wp_apply wp_rem p s dp dsS wk up _ $$ [Hs Hds Hup] as %q2 Hq2
              · iframe Hs Hds Hup; ipureintro; exact ⟨Hk0, Hk1, hdcfg⟩
              wpx
              have hwc1 : sint.Z (wc + W64 1) = sint.Z wc + 1 := sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega)
              have hf1 : sint.Z (wf2 - W64 1) = f - 1 := by
                rw [sint_sub (by rw [Hwf2, sint_one]; omega) (by rw [Hwf2, sint_one]; omega), Hwf2, sint_one]
              rw [hf1]
              isplitr
              · ipureintro; rfl
              iframe s ev n k
              iexists q2, _, (some (s.remember dsS (sint.nat wk) { s.pre (sint.nat wk) with keep := f - 1, suffix := sub }))
              isplitl [out]
              · iexact out
              isplitl [count]
              · iexact count
              isplitl [Hq2]
              · simp only [ldOut]; iframe Hq2; ipureintro; rw [State.remember_cfg]; exact hdcfg
              ipureintro
              refine ⟨by omega, by omega, ?_⟩
              rw [show sint.nat (wc + W64 1) = sint.nat wc + 1 by word]; exact Ho
        · rw [decide_eq_false (show ¬ wt = lv.len by rw [sint_eq_iff, Hwt, Hll]; exact htl)]
          simp only [beq_eq_false_iff_ne.mpr htl, Bool.false_eq_true, if_false] at Ho
          wpx
          isplitr
          · ipureintro; rfl
          iframe s ev n k
          iexists _, _, ov
          isplitl [out]
          · iexact out
          isplitl [count]
          · iexact count
          isplitl [Hov]
          · iexact Hov
          ipureintro
          exact ⟨hw0, by omega, Ho⟩
      · rw [decide_eq_false (show ¬ sint.Z wf > sint.Z wb by rw [Hwf, Hbv]; exact hfb)]
        simp only [decide_eq_false hfb, Bool.false_eq_true, if_false] at hc4
        cases hc4
        simp only [Bool.false_eq_true, if_false] at Ho
        wpx
        isplitr
        · ipureintro; rfl
        iframe s ev n k
        iexists _, _, ov
        isplitl [out]
        · iexact out
        isplitl [count]
        · iexact count
        isplitl [Hov]
        · iexact Hov
        ipureintro
        exact ⟨hw0, by omega, Ho⟩
    · rw [decide_eq_false (show ¬ sint.Z wj ≤ sint.Z (W64 0) by rw [Hjv, hz]; exact hj)]
      simp only [decide_eq_false hj, pure_ok, andM_ok_false] at hc4
      cases hc4
      simp only [Bool.false_eq_true, if_false] at Ho
      wpx
      isplitr
      · ipureintro; rfl
      iframe s ev n k
      iexists _, _, ov
      isplitl [out]
      · iexact out
      isplitl [count]
      · iexact count
      isplitl [Hov]
      · iexact Hov
      ipureintro
      exact ⟨hw0, by omega, Ho⟩
  iintro %v ⟨%Hv, s, ev, n, k, %op, %wc, %ov, out, count, Hov, %Hinv⟩
  subst Hv
  obtain ⟨hw0, hw1, Ho⟩ := Hinv
  simp only [J4] at Ho
  wpx
  by_cases hc : sint.nat wc > 1
  · rw [if_pos hc] at Ho
    obtain ⟨_, h, _⟩ := bind_ok Ho
    exact absurd h (nondet_ne_ok _ _)
  rw [if_neg hc] at Ho
  simp only [pure_ok] at Ho
  cases Ho
  have hwn := sint_nat_cast hw0
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z wc by rw [sint_one]; omega)]
  wpx
  cases o with
  | none =>
    simp only [ldOut]
    icases Hov with %hop
    subst hop
    wpx
    iapply HΦ; simp only [succOwn]; ipureintro; rfl
  | some st =>
    simp only [ldOut]
    icases Hov with ⟨Hst, %hcf⟩
    iunfold stateOwn at Hst
    icases Hst with ⟨%gs, Hgp, Hgf⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hgp with ⟨Hgp, %Hnn⟩
    rw [decide_eq_false Hnn]
    wpx
    iapply HΦ; simp only [succOwn]
    isplitr
    · ipureintro; rfl
    iunfold stateOwn
    iexists gs
    iframe Hgp Hgf

end proof

end HraftCheck
end EtcdGrove
end Perennial

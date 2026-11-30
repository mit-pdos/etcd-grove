/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.LogStore`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LogStore
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__first
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__entries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LeaderAppend
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__StoreEntries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Pre
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Remember
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.ReplyLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.OkP

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck


/-- `LogStore`'s `Storing` test of a request (B 164-168): `ldOkB`, then its entries from `first` on are the report's. -/
def State.lsOk (s : State) (n : Str) (k : Nat) (first : Int) (ev : Event) (m : Fact) : EvalM Bool :=
  if (!s.ldOkB n k first m) = true then Pure.pure false
  else do
    let sub ← subSeq m.entries (first - m.prevLogIndex) m.entries.length
    let es ← ev.entries_
    Pure.pure (entriesEqual sub es)

/-- The step of `LogStore`'s `witnesses` fold. -/
def State.lsStep (s : State) (n : Str) (k : Nat) (f : Int) (ev : Event) (acc : Option State) (m : Fact) :
    EvalM (Option State) := do
  if !(← s.lsOk n k f ev m) then return acc
  match ← s.storeEntries k m (f - m.prevLogIndex) with
  | none => return acc
  | some w =>
    match acc with
    | some ns =>
      if !(entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!) then
        nondet "log.store: two requests store different logs"
      return some ns
    | none => return some w

theorem State.lsStep_cases {s : State} {n : Str} {k : Nat} {f : Int} {ev : Event} {acc r : Option State}
    {m : Fact} (h : s.lsStep n k f ev acc m = .ok r) :
    (s.ldOkB n k f m = false → r = acc) ∧
    (s.ldOkB n k f m = true → ∃ sub es, subSeq m.entries (f - m.prevLogIndex) m.entries.length = .ok sub ∧
      ev.entries_ = .ok es ∧ (entriesEqual sub es = false → r = acc) ∧
      (entriesEqual sub es = true → ∃ o', s.storeEntries k m (f - m.prevLogIndex) = .ok o' ∧
        (o' = none → r = acc) ∧
        ∀ w, o' = some w → (acc = none → r = some w) ∧ ∀ ns, acc = some ns →
          (entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!) = true ∧
            r = some ns)) := by
  unfold State.lsStep State.lsOk at h
  cases hb : s.ldOkB n k f m
  · simp only [hb, Bool.not_false, if_true, pure_ok, ok_bind] at h
    cases h
    exact ⟨fun _ => rfl, fun h' => absurd h' (by simp)⟩
  · refine ⟨fun h' => absurd h' (by simp), fun _ => ?_⟩
    simp only [hb, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨b, hb2, h⟩ := bind_ok h
    obtain ⟨sub, hsub, hb2⟩ := bind_ok hb2
    obtain ⟨es, hes, hb2⟩ := bind_ok hb2
    cases hb2
    refine ⟨sub, es, hsub, hes, fun he => ?_, fun he => ?_⟩
    · simp only [he, Bool.not_false, if_true, pure_ok] at h; cases h; rfl
    · simp only [he, Bool.not_true, Bool.false_eq_true, if_false] at h
      obtain ⟨o', ho', h⟩ := bind_ok h
      refine ⟨o', ho', fun hn => ?_, fun w hw => ?_⟩
      · subst hn; simp only [pure_ok] at h; cases h; rfl
      · subst hw
        refine ⟨fun ha => ?_, fun ns hns => ?_⟩
        · subst ha; simp only [pure_ok] at h; cases h; rfl
        · subst hns
          simp only at h
          cases he2 : (entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!)
          · simp only [he2, Bool.not_false, if_true] at h
            obtain ⟨_, h1, _⟩ := bind_ok h
            exact absurd h1 (nondet_ne_ok _ _)
          · simp only [he2, Bool.not_true, Bool.false_eq_true, if_false, pure_ok, ok_bind] at h
            cases h; exact ⟨rfl, rfl⟩

theorem State.storeEntries_cfg {s ns : State} {k : Nat} {m : Fact} {q : Int}
    (h : s.storeEntries k m q = .ok (some ns)) : ns.cfg = s.cfg := by
  unfold State.storeEntries at h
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
theorem State.LogStore.wp_proof
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_first : Event.first.spec (GF := GF) (hG := hG))
    (wp_ents : Event.entries.spec (GF := GF) (hG := hG))
    (wp_ee : EntriesEqual.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_sa : SetAdd.spec (GF := GF) (hG := hG))
    (wp_la : State.LeaderAppend.spec (GF := GF) (hG := hG))
    (wp_ss : SubSeq.spec (GF := GF) (hG := hG))
    (wp_se : State.StoreEntries.spec (GF := GF) (hG := hG))
    (wp_pre : State.Pre.spec (GF := GF) (hG := hG))
    (wp_rem : State.Remember.spec (GF := GF) (hG := hG)) :
    State.LogStore.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, Ho⟩ := Hpre
  have Hbd := Hbf.bounded
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  have hcb : Config.Bounded s.cfg := hW.cfg
  have hN := numBound_eq
  have hbb : (bb : Int) < numBound := by have := hroom; omega
  have helb : (ev.entries.length : Int) < numBound := by
    have : ev.entries.length ≤ ev.weight := by unfold Event.weight Event.size; omega
    omega
  have hfn : numOk ev.first := hnums.2.2.2.2.2.2.2.2.1
  unfold numOk at hfn
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.logStore at Ho
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  wpx
  cases hr : s.ready.has n
  · rw [hr] at Ho
    simp only [Bool.not_false, if_true] at Ho
    obtain ⟨f1, hf1, Ho⟩ := bind_ok (m := ev.first_) Ho
    wpx
    wp_apply wp_first e ev f1 $$ [He] as %wf %Hwf
    · iframe He; ipureintro; exact hf1
    wpx
    by_cases h1 : f1 = 1
    · rw [decide_eq_true (show wf = W64 1 by rw [sint_eq_iff, Hwf, sint_one]; exact h1)]
      rw [if_neg (by simp [h1])] at Ho
      obtain ⟨es, hes, Ho⟩ := bind_ok (m := ev.entries_) Ho
      obtain ⟨k, hk, Ho⟩ := bind_ok (m := s.idx n) Ho
      wpx
      wp_apply wp_ents e ev es $$ [He] as %el #Hel
      · iframe He; ipureintro; exact hes
      wpx
      wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
      · iframe Hs; ipureintro; exact hk
      obtain ⟨Hwk1, Hwk2⟩ := Hwk
      have Hk0 : 0 ≤ sint.Z wk := by omega
      have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
      have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
      subst hkn
      have hkN : sint.nat wk < s.cfg.server.length := Hwk2
      have hkr : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨Hk0, Hk1⟩
      icases logsRO_at _ _ wk (by rw [HWf.len_log]; exact hkr) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
      wpx
      wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
      · iexact Hlv
      wpx
      wp_apply wp_ee el es lv _ $$ [Hel Hl]
      · iframe Hel Hl
      wpx
      cases he : entriesEqual es s.log[sint.nat wk]!
      · simp only [he, Bool.not_false, if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      · simp only [he, Bool.not_true, Bool.false_eq_true, if_false] at Ho; cases Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        wp_apply wp_sa g.Ready' s.ready n $$ [HReady] as %rl #Hrl
        · iframe HReady; ipureintro; have := hW.ready_len; omega
        wpx
        wp_apply wp_set_ready q s rl (setAdd s.ready n) $$ [Hq Hrl] as Hq
        · iframe Hq Hrl
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
    · rw [decide_eq_false (show ¬ wf = W64 1 by rw [sint_eq_iff, Hwf, sint_one]; exact h1)]
      rw [if_pos (by simpa using h1)] at Ho; cases Ho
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
  have hkr : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨Hk0, Hk1⟩
  obtain ⟨f1, hf1, Ho⟩ := bind_ok (m := ev.first_) Ho
  icases logsRO_at _ _ wk (by rw [HWf.len_log]; exact hkr) $$ HLog with ⟨%lv, #Hlv, #Hl⟩
  ihave %Hll := logRO_len _ _ $$ Hl
  have hlb : ((s.log[sint.nat wk]!).length : Int) ≤ bb := by
    exact_mod_cast (hW.log _ (getElem!_mem (by rw [HWf.len_log]; exact hkN))).1
  wpx
  wp_apply wp_first e ev f1 $$ [He] as %wf %Hwf
  · iframe He; ipureintro; exact hf1
  wpx
  wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
  · iexact Hlv
  wpx
  have hl1 : sint.Z (lv.len + W64 1) = ((s.log[sint.nat wk]!).length : Int) + 1 := by
    rw [sint_add (by rw [Hll, sint_one]; omega) (by rw [Hll, sint_one]; omega), Hll, sint_one]
  by_cases h1 : f1 = ((s.log[sint.nat wk]!).length : Int) + 1
  · rw [decide_eq_true (show wf = lv.len + W64 1 by rw [sint_eq_iff, Hwf, hl1]; exact h1)]
    rw [if_neg (by simp [h1])] at Ho
    extract_lets J at Ho
    ihave #Hrl := strsRO_at _ _ wk (by rw [HWf.len_role]; exact hkr) $$ HRole
    wpx
    wp_apply wp_load_at g.Role' wk _ Hk0 $$ [Hrl]
    · iexact Hrl
    wpx
    by_cases hrole : s.role[sint.nat wk]! = leader
    · rw [decide_eq_true (show s.role[sint.nat wk]! = go!"leader" from hrole)]
      simp only [beq_iff_eq.mpr hrole, if_true] at Ho
      obtain ⟨es, hes, Ho⟩ := bind_ok (m := ev.entries_) Ho
      simp only [pure_ok, ok_bind] at Ho
      have hes' : es = ev.entries := WOps.Event.entries__eq hes
      wpx
      wp_apply wp_ents e ev es $$ [He] as %el #Hel
      · iframe He; ipureintro; exact hes
      wpx
      wp_apply wp_la p s wk el es (s.leaderAppend (sint.nat wk) es) $$ [Hs Hel] as %q %okl Hq
      · iframe Hs Hel; ipureintro; exact ⟨Hk0, Hk1, Hbd, by rw [hes']; exact helb, rfl⟩
      wpx
      cases hla : s.leaderAppend (sint.nat wk) es with
      | none =>
        iunfold succOwn at Hq
        icases Hq with %hok
        subst hok
        rw [hla] at Ho; simp only [J] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      | some ns =>
        iunfold succOwn at Hq
        icases Hq with ⟨%hok, Hq⟩
        subst hok
        rw [hla] at Ho; simp only [J] at Ho; cases Ho
        wpx
        wp_apply wp_pre p s wk $$ [Hs] as %up Hup
        · iframe Hs; ipureintro; exact hkr
        wpx
        wp_apply wp_rem p s q ns wk up _ $$ [Hs Hq Hup] as %q2 Hq2
        · iframe Hs Hq Hup; ipureintro; exact ⟨Hk0, Hk1, State.leaderAppend_cfg hla⟩
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq2
    · rw [decide_eq_false (show ¬ s.role[sint.nat wk]! = go!"leader" from hrole)]
      simp only [beq_eq_false_iff_ne.mpr hrole, Bool.false_eq_true, if_false] at Ho
      obtain ⟨f, hf, Ho⟩ := bind_ok (m := ev.first_) Ho
      obtain ⟨dso, hds, Ho⟩ := bind_ok Ho
      have hfe : f = ev.first := WOps.Event.first__eq hf
      have hfn' : -numBound < f ∧ f < numBound := by rw [hfe]; exact hfn
      wpx
      wp_apply wp_first e ev f $$ [He] as %wf2 %Hwf2
      · iframe He; ipureintro; exact hf
      wpx
      have hdsE : s.msgs.foldlM (s.lsStep n (sint.nat wk) f ev) none = .ok dso := hds
      icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact hkr) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
      ihave #HM := HMsgs
      iunfold factsRO at HM
      icases HM with ⟨%gs, #Hgs, #Hrel⟩
      ihave %Hlen := ownSlice_len $$ Hgs
      ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
      ihave IH : iprop(∃ (iv : w64) (y : G.Fact) (dp : Loc) (acc : Option State),
          "i" ∷ i_ptr ↦ iv ∗ "m" ∷ m_ptr ↦ y ∗ "ns" ∷ ns_ptr ↦ dp ∗ "Hacc" ∷ ldOut s.cfg dp acc ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z g.Msgs'.len ∧
            (s.msgs.take (sint.nat iv)).foldlM (s.lsStep n (sint.nat wk) f ev) none = .ok acc⌝)
          $$ [i m ns]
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
        obtain ⟨hc1, hc2⟩ := State.lsStep_cases hst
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
          obtain ⟨sub, es, hsub2, hes2, hcf, hct⟩ := hc2 hok
          wp_apply wp_ss y0.Entries' x.entries (wf2 - y0.PrevLogIndex') y0.Entries'.len sub $$ [Hye] as %su #Hsu
          · iframe Hye; ipureintro; rw [hsub, Hyel]; exact hsub2
          wpx
          wp_apply wp_ents e ev es $$ [He] as %el #Hel
          · iframe He; ipureintro; exact hes2
          wpx
          wp_apply wp_ee su sub el es $$ [Hsu Hel]
          · iframe Hsu Hel
          wpx
          cases hee : entriesEqual sub es
          · have hr := hcf hee
            wpx
            wp_for_post
            iframe
            iexists _, _, _, acc
            iframe
            ipureintro
            refine ⟨by word, by word, ?_⟩
            rw [hn1', ← hr]; exact htk
          obtain ⟨o', ho', hcn, hcs⟩ := hct hee
          wpx
          wp_apply wp_se p s wk y0 x (wf2 - y0.PrevLogIndex') o' $$ [Hs Hyx] as %wq %okd Hq
          · iframe Hs Hyx; ipureintro
            refine ⟨Hk0, Hk1, Hbd, by unfold bigOk; omega, by omega, by rw [hsub]; unfold bigOk; omega, by rw [hsub]; exact ho'⟩
          wpx
          cases o' with
          | none =>
            iunfold succOwn at Hq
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
            iunfold succOwn at Hq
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
              · simp only [ldOut]; iframe Hq; ipureintro; exact State.storeEntries_cfg ho'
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
              have hwcfg := State.storeEntries_cfg ho'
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
          simp only [J] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        | some dsS =>
          simp only [ldOut]
          icases Hacc with ⟨Hds, %hdcfg⟩
          simp only [J] at Ho; cases Ho
          iunfold stateOwn at Hds
          icases Hds with ⟨%gd, Hgd, Hfd⟩
          icases typedPointsto_not_null_dup _ _ _ $$ Hgd with ⟨Hgd, %Hnn⟩
          rw [decide_eq_false Hnn]
          ihave Hq : stateOwn dp dsS $$ [Hgd Hfd]
          · iunfold stateOwn; iexists gd; iframe Hgd Hfd
          wpx
          wp_apply wp_pre p s wk $$ [Hs] as %up Hup
          · iframe Hs; ipureintro; exact hkr
          wpx
          wp_apply wp_rem p s dp dsS wk up _ $$ [Hs Hq Hup] as %q2 Hq2
          · iframe Hs Hq Hup; ipureintro; exact ⟨Hk0, Hk1, hdcfg⟩
          wpx
          iapply HΦ; iunfold succOwn; isplitr
          · ipureintro; rfl
          iexact Hq2
  · rw [decide_eq_false (show ¬ wf = lv.len + W64 1 by rw [sint_eq_iff, Hwf, hl1]; exact h1)]
    rw [if_pos (by simpa [bne_iff_ne] using h1)] at Ho; cases Ho
    wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial

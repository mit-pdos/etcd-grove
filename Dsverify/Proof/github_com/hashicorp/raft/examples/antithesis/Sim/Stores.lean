/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the stable store's writes (laws proved)

`sim_stableSetAdopt` (stable.set CurrentTerm adopting a term, B 156 `AdoptTerm`) and
`sim_stableSetVoteCand` (stable.set LastVoteCand, B 159 `SetVoteFor`). Defs tier (pure lemmas);
`notes/hraft-antithesis-h2-refinement.md` §2.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Eval

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

theorem getElem?_lt {α : Type} {l : List α} {k : Nat} {v : α} (h : l[k]? = some v) : k < l.length := by
  rcases Nat.lt_or_ge k l.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

theorem setInt_get?_self {l : List Int} {k : Nat} {v w : Int} (h : l[k]? = some w) :
    (setInt l k v)[k]? = some v := by
  unfold setInt; rw [setAt_nat]; exact set_get?_self h

theorem setInt_get?_ne (l : List Int) {k j : Nat} (v : Int) (h : j ≠ k) : (setInt l k v)[j]? = l[j]? := by
  unfold setInt; rw [setAt_nat]; exact set_get?_ne _ _ h

theorem setStr_get?_self {l : List Str} {k : Nat} {v w : Str} (h : l[k]? = some w) :
    (setStr l k v)[k]? = some v := by
  unfold setStr; rw [setAt_nat]; exact set_get?_self h

theorem setStr_get?_ne (l : List Str) {k j : Nat} (v : Str) (h : j ≠ k) : (setStr l k v)[j]? = l[j]? := by
  unfold setStr; rw [setAt_nat]; exact set_get?_ne _ _ h

/-- The checker's `TermAt` of a reported log is raft's. -/
theorem termAt_logOf (L : RLog) (k : Nat) :
    HraftCheck.termAt (logOf L) (k : Int) = (github_com.hashicorp.raft.proto.termAt L k : Int) := by
  unfold HraftCheck.termAt github_com.hashicorp.raft.proto.termAt ent logOf
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hl : k ≤ L.length
    · have hk1 : k - 1 < L.length := by omega
      have : ((k : Int) - 1).toNat = k - 1 := by omega
      simp only [hk, ↓reduceIte, List.length_map, this, List.getElem?_eq_getElem hk1]
      rw [if_pos (by constructor <;> omega)]
      simp [List.getElem!_eq_getElem?_getD, hk1, entOf]
    · have hk1 : ¬ k - 1 < L.length := by omega
      simp only [hk, ↓reduceIte, List.length_map]
      rw [if_neg (by omega), List.getElem?_eq_none (by omega)]
      rfl

theorem lastTerm_logOf (L : RLog) :
    HraftCheck.termAt (logOf L) (logOf L).length = (lastTerm L : Int) := by
  unfold logOf; rw [List.length_map]; exact termAt_logOf L L.length

/-- The model's `UpToDate` of a reported vote request against a reported log is raft's. -/
theorem upToDate_logOf {S : State} {k : Nat} {L : RLog} (hL : S.log[k]! = logOf L) (m : Fact)
    {li lt : Nat} (hli : m.lastLogIndex = li) (hlt : m.lastLogTerm = lt) (h : upToDate li lt L) :
    S.upToDate m k = true := by
  unfold State.upToDate State.lastTerm
  rw [hL, lastTerm_logOf, hli, hlt]
  unfold upToDate at h
  have hlen : (logOf L).length = L.length := List.length_map _
  rcases h with h | ⟨h1, h2⟩
  · simp; omega
  · simp [hlen]; omega

/-- The view after a stable-store write announced, with `transfer` cleared, is `annV`'s but in `xfer`. -/
theorem annX_fields (V : SID → NodeV) (i : SID) (w : Write) :
    ∀ j, (upd V i { V i with ann := some w, xfer := false } j).dur = (annV V i w j).dur ∧
      (upd V i { V i with ann := some w, xfer := false } j).ann = (annV V i w j).ann ∧
      (upd V i { V i with ann := some w, xfer := false } j).role = (annV V i w j).role ∧
      (upd V i { V i with ann := some w, xfer := false } j).applied = (annV V i w j).applied ∧
      (upd V i { V i with ann := some w, xfer := false } j).flight = (annV V i w j).flight := by
  intro j
  unfold annV upd
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `OwnOk` after a step of node `i` that clears its `transfer` and keeps `tn`. -/
theorem own_clear {cfg : Config} {S1 X : State} {σ : PState} {V : SID → NodeV} {i : SID} {k : Nat} {v' : NodeV}
    (hS1 : Sim cfg S1 σ V) (hi : i ∈ σ.srvs) (hk : S1.cfg.server[k]? = some (nameOf i))
    (hcfg : X.cfg = S1.cfg) (htr : X.transfer = setBool S1.transfer k false) (htn : X.tn = S1.tn)
    (hx : v'.xfer = false) (ht : v'.tnIn = (V i).tnIn) : OwnOk X σ (upd V i v') := by
  have h0 := hS1.own i hi k hk
  have hlt : k < S1.transfer.length := (List.getElem?_eq_some_iff.mp h0.1).1
  refine OwnOk.set hS1.own (server_nodup hS1) hcfg hk (fun k' hk' => by rw [htr]; exact setBool_get_ne _ _ _ _ hk')
    (fun n _ => by rw [htn]) (by rw [htr, hx]; exact setBool_get_self _ _ _ hlt) (by rw [htn, ht]; exact h0.2)

theorem sim_stableSetAdopt : sim_stableSetAdopt.law := by
  intro cfg S σ V i j t hS hP hi hrdy hann hlt hji hj htok hrole
  apply ev_takes_of_step (fun S2 => Sim cfg S2 σ (upd V i { V i with ann := some (.term t), xfer := false })) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  obtain ⟨kj, hNj, _, _, hposNj⟩ := hS1.node hj
  have hjt : S1.currentTerm[kj]! ≥ t := by
    have := hfr.2.2.2 _ htok
    simp only [TokOk] at this
    rwa [hposNj] at this
  have hcur := NodeV.cur_none hann
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := by rw [get!_of hN.2.2.1, hcur]
  have hrl : S1.role[k]! = follower := by rw [get!_of hN.2.2.2.2.2.2.2.2.2.1, hrole]
  have hkj : kj ≠ k := pos_ne hN.1 hNj.1 hji
  have hh : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t)).has = fE ||| fKey ||| fValue ||| fNode := rfl
  have hE : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t)).e_ = .ok go!"stable.set" :=
    e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t)).node_ = .ok (nameOf i) :=
    node_ok (by rw [hh]; decide) rfl
  have hK : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t)).key_ = .ok go!"CurrentTerm" :=
    key_ok (by rw [hh]; decide) rfl
  have hV : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t)).value_ = .ok { isStr := false, int := t } :=
    value_ok (by rw [hh]; decide) rfl
  have hI : Scalar.int_ { isStr := false, int := (t : Int) } = .ok (t : Int) := rfl
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr.1]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have hsome : ((List.range S1.cfg.server.length).any fun j' => j' != k && decide (S1.currentTerm[j']! ≥ t)) =
      true := by
    rw [List.any_eq_true]
    refine ⟨kj, List.mem_range.2 (getElem?_lt hNj.1), ?_⟩
    have : decide (S1.currentTerm[kj]! ≥ t) = true := decide_eq_true hjt
    rw [this]; simp [hkj]
  have hne1 : ((t : Int) == S1.currentTerm[k]!) = false := by rw [hct]; simp; omega
  have hgt : decide ((t : Int) > S1.currentTerm[k]!) = true := by rw [hct]; simp; omega
  let ns0 : State :=
    { S1 with currentTerm := setInt S1.currentTerm k t, role := setStr S1.role k follower, transfer := setBool S1.transfer k false }
  have hb : S1.bind (atNode (nameOf i) (evStableSetU go!"CurrentTerm" t)) =
      .ok (some (S1.remember ns0 k (S1.pre k))) := by
    simp (config := { decide := true }) only [State.bind, State.stableSet, hE, hn, hK, hV, hI, hidx, hready,
      str_beq, ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne1, hrl, decide_false,
      andM_false]
    simp only [State.adoptTerm, hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsome]
    rfl
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember ns0 k (S1.pre k)) hE (Or.inl rfl) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hK, hV, hI, hn, hidx, hready,
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
        ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok, hrl]
      exact ⟨_, rfl⟩)
    (by rw [get!_of hN.2.2.2.2.2.2.2.2.1]; decide)
    (by
      intro h
      have : (setStr S1.role k follower)[k]! = follower :=
        get!_of (setStr_get?_self hN.2.2.2.2.2.2.2.2.2.1)
      exact absurd (this.symm.trans h.2) (by decide))
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (by
      show ¬ (setInt S1.currentTerm k t)[k]! < S1.currentTerm[k]!
      rw [get!_of (setInt_get?_self hN.2.2.1), hct]; omega)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl,
          show (S1.remember ns0 k (S1.pre k)).base = S1.base from rfl,
          get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  refine ⟨_, _, hst, violated_keep hS1.violated rfl rfl rfl, ?_⟩
  refine Sim.retn (V := annV V i (.term t)) S1.transfer S1.tn ?_ (annX_fields V i _) (fun n hn => hS1.tn n hn)
    (own_clear hS1 hi hN.1 rfl rfl rfl rfl rfl)
  apply Sim.frame hS1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro n hn'; exact Or.inl hn'
  · exact annV_dur V i _
  · exact annV_ann _ hann
  · intro j' hj'
    by_cases hji' : j' = i
    · subst hji'
      refine ⟨k, ?_⟩
      rw [annV_self]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
      have hc' : ({ V j' with ann := some (Write.term t) } : NodeV).cur = { (V j').dur with term := t } := by
        unfold NodeV.cur Dur.after Write.apply; rfl
      refine ⟨a1, Or.inl hrdy1, ?_, ?_, ?_, ?_, a7, a8, a9, ?_, a11, a12⟩
      · rw [hc']; exact setInt_get?_self a3
      · rw [hc']; rw [hcur] at a4; exact a4
      · rw [hc']; rw [hcur] at a5; exact a5
      · rw [hc']; rw [hcur] at a6; exact a6
      · show (setStr S1.role k follower)[k]? = some (V j').role
        rw [hrole]; exact setStr_get?_self a10
    · obtain ⟨k', hN'⟩ := hS1.nodes j' hj'
      have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji'
      refine ⟨k', ?_⟩
      rw [annV_ne _ _ hji']
      apply SimNode.frame hN'
      all_goals first
        | rfl
        | exact setInt_get?_ne _ _ hne
        | exact setStr_get?_ne _ _ hne
  · intro j' hj' hl
    by_cases hji' : j' = i
    · subst hji'; rw [annV_self] at hl; rw [hrole] at hl; exact absurd hl (by decide)
    · rw [annV_ne _ _ hji'] at hl ⊢; exact hS1.leaderOk j' hj' hl
  · exact hS1.srvLen
  · intro j' hj'
    by_cases hji' : j' = i
    · subst hji'
      rw [annV_self]
      have hc' : ({ V j' with ann := some (Write.term t) } : NodeV).cur = { (V j').dur with term := t } := by
        unfold NodeV.cur Dur.after Write.apply; rfl
      rw [hc']
      obtain ⟨h1, h2⟩ := hS1.voteRec j' hj'
      rw [hcur] at h1 h2
      refine ⟨by simp only; omega, fun h0 => ?_⟩
      obtain ⟨c, hc, _⟩ := h2 h0
      exact ⟨c, hc, fun e => by simp only at e; omega⟩
    · rw [annV_ne _ _ hji']; exact hS1.voteRec j' hj'
  · exact hS1.logs.annW (w := .term t) hann (fun _ => rfl) (by intro f es h; cases h)
      (by intro a b h; cases h) rfl
  · exact hS1.com.ann rfl rfl rfl rfl rfl rfl (setInt_raise hN.2.2.1 (by rw [hcur]; omega)).1
      (setInt_raise hN.2.2.1 (by rw [hcur]; omega)).2
      (fun _ => annCut_stable (by intro f es h; cases h) (by intro a b h; cases h) (by intro a h; cases h))
      (fun _ h => h) hann (by show (V i).dur.term ≤ t; omega)
  · unfold annV; exact hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)

/-- A term not over: some server is at it. -/
theorem not_over {S : State} {k : Nat} {T : Int} (hk : S.currentTerm[k]? = some T) : S.over T = false := by
  unfold State.over
  rw [List.all_eq_false]
  exact ⟨T, List.mem_of_getElem? hk, by simp⟩

theorem sim_stableSetVoteCand : sim_stableSetVoteCand.law := by
  intro cfg S σ V i c li lt hS hP hi hrdy hann hvt htok hup
  apply ev_takes_of_step (fun S2 => Sim cfg S2 σ (annV V i (.vcand c))) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hcur := NodeV.cur_none hann
  have hct3 : S1.currentTerm[k]? = some ((V i).dur.term : Int) := by rw [hN.2.2.1, hcur]
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := get!_of hct3
  have hvt' : S1.voteTerm[k]! = ((V i).dur.vterm : Int) := by rw [get!_of hN.2.2.2.1, hcur]
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hmem : voteFactOf c (V i).dur.term li lt ∈ S1.msgs := by
    have := hfr.2.2.2 _ htok
    simp (config := { decide := true }) only [TokOk, voteFactOf, ↓reduceIte] at this
    rcases this with h | h
    · exact h
    · rw [not_over hct3] at h; cases h
  have hh : (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c))).has =
      fE ||| fKey ||| fValue ||| fNode := rfl
  have hE : (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c))).e_ = .ok go!"stable.set" :=
    e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c))).node_ = .ok (nameOf i) :=
    node_ok (by rw [hh]; decide) rfl
  have hK : (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c))).key_ = .ok go!"LastVoteCand" :=
    key_ok (by rw [hh]; decide) rfl
  have hV : (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c))).value_ =
      .ok { isStr := true, str := nameOf c } :=
    value_ok (by rw [hh]; decide) rfl
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr.1]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have hne1 : (S1.voteTerm[k]! == S1.currentTerm[k]!) = false := by
    rw [hct, hvt']; simp; omega
  have hmay : S1.mayVote k (nameOf c) = true := by
    unfold State.mayVote
    rw [List.any_eq_true]
    refine ⟨_, hmem, ?_⟩
    have hu := upToDate_logOf hlog (voteFactOf c (V i).dur.term li lt) rfl rfl hup
    simp only [voteFactOf] at hu
    simp [voteFactOf, hct, hu]
  let ns0 : State := { S1 with voteFor := setStr S1.voteFor k (nameOf c) }
  have hb : S1.bind (atNode (nameOf i) (evStableSetS go!"LastVoteCand" (nameOf c))) =
      .ok (some (S1.remember ns0 k (S1.pre k))) := by
    simp (config := { decide := true }) only [State.bind, State.stableSet, hE, hn, hK, hV, hidx, hready,
      str_beq, ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_false]
    simp only [State.setVoteForValue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, State.setVoteFor, hne1,
      hmay]
    rfl
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember ns0 k (S1.pre k)) hE (Or.inl rfl) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hK, hV, hn, hidx, hready,
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
        ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok]
      exact ⟨_, rfl⟩)
    (by rw [get!_of hN.2.2.2.2.2.2.2.2.1]; decide)
    (fun h => h.1 h.2)
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (Int.lt_irrefl _)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl,
          show (S1.remember ns0 k (S1.pre k)).base = S1.base from rfl,
          get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  refine ⟨_, _, hst, violated_keep hS1.violated rfl rfl rfl, ?_⟩
  apply Sim.frame hS1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro n hn'; exact Or.inl hn'
  · exact annV_dur V i _
  · exact annV_ann _ hann
  · intro j' hj'
    by_cases hji' : j' = i
    · subst hji'
      refine ⟨k, ?_⟩
      rw [annV_self]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
      have hc' : ({ V j' with ann := some (Write.vcand c) } : NodeV).cur = { (V j').dur with vcand := c } := by
        unfold NodeV.cur Dur.after Write.apply; rfl
      refine ⟨a1, Or.inl hrdy1, ?_, ?_, ?_, ?_, a7, a8, a9, a10, a11, a12⟩
      · rw [hc']; rw [hcur] at a3; exact a3
      · rw [hc']; rw [hcur] at a4; exact a4
      · rw [hc']; exact setStr_get?_self a5
      · rw [hc']; rw [hcur] at a6; exact a6
    · obtain ⟨k', hN'⟩ := hS1.nodes j' hj'
      have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji'
      refine ⟨k', ?_⟩
      rw [annV_ne _ _ hji']
      apply SimNode.frame hN'
      all_goals first
        | rfl
        | exact setStr_get?_ne _ _ hne
  · intro j' hj' hl
    by_cases hji' : j' = i
    · subst hji'; rw [annV_self] at hl
      rw [annV_self]
      have hc' : ({ V j' with ann := some (Write.vcand c) } : NodeV).cur = { (V j').dur with vcand := c } := by
        unfold NodeV.cur Dur.after Write.apply; rfl
      have := hS1.leaderOk j' hj' hl
      rw [hcur] at this
      rw [hc']; exact this
    · rw [annV_ne _ _ hji'] at hl ⊢; exact hS1.leaderOk j' hj' hl
  · exact hS1.srvLen
  · intro j' hj'
    by_cases hji' : j' = i
    · subst hji'
      rw [annV_self]
      have hc' : ({ V j' with ann := some (Write.vcand c) } : NodeV).cur = { (V j').dur with vcand := c } := by
        unfold NodeV.cur Dur.after Write.apply; rfl
      rw [hc']
      obtain ⟨h1, h2⟩ := hS1.voteRec j' hj'
      rw [hcur] at h1 h2
      refine ⟨h1, fun h0 => ?_⟩
      obtain ⟨c', hc, _⟩ := h2 h0
      exact ⟨c', hc, fun e => absurd e hvt⟩
    · rw [annV_ne _ _ hji']; exact hS1.voteRec j' hj'
  · exact hS1.logs.annW (w := .vcand c) hann (fun _ => rfl) (by intro f es h; cases h)
      (by intro a b h; cases h) rfl
  · exact hS1.com.ann rfl rfl rfl rfl rfl rfl rfl (terms_same rfl)
      (fun _ => annCut_stable (by intro f es h; cases h) (by intro a b h; cases h) (by intro a h; cases h))
      (fun _ h => h) hann (Nat.le_refl _)
  · unfold annV; exact hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)

theorem nameOf_ne_nil {c : SID} (h : c ≠ []) : nameOf c ≠ [] := by
  unfold nameOf; simp [h]

theorem sim_stableSetVoteTerm : sim_stableSetVoteTerm.law := by
  intro cfg S σ V i c li lt hS hP hi hrdy hann hvt hvc hc htok hup
  apply ev_takes_of_step (fun S2 => Sim cfg S2 σ (annV V i (.vterm (V i).dur.term))) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hcur := NodeV.cur_none hann
  have hvle : (V i).dur.vterm < (V i).dur.term := by
    have := (hS1.voteRec i hi).1; rw [hcur] at this; omega
  have hct3 : S1.currentTerm[k]? = some ((V i).dur.term : Int) := by rw [hN.2.2.1, hcur]
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := get!_of hct3
  have hvt' : S1.voteTerm[k]! = ((V i).dur.vterm : Int) := by rw [get!_of hN.2.2.2.1, hcur]
  have hvf : S1.voteFor[k]! = nameOf c := by rw [get!_of hN.2.2.2.2.1, hcur, hvc]
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hname : S1.name k = nameOf i := get!_of hN.1
  have hnil : S1.cfg.nil = [] := by rw [hS1.cfg.1]; exact hS1.cfg.2.2
  have hmem : voteFactOf c (V i).dur.term li lt ∈ S1.msgs := by
    have := hfr.2.2.2 _ htok
    simp (config := { decide := true }) only [TokOk, voteFactOf, ↓reduceIte] at this
    rcases this with h | h
    · exact h
    · rw [not_over hct3] at h; cases h
  have hh : (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" (V i).dur.term)).has =
      fE ||| fKey ||| fValue ||| fNode := rfl
  have hE : (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" (V i).dur.term)).e_ = .ok go!"stable.set" :=
    e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" (V i).dur.term)).node_ = .ok (nameOf i) :=
    node_ok (by rw [hh]; decide) rfl
  have hK : (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" (V i).dur.term)).key_ = .ok go!"LastVoteTerm" :=
    key_ok (by rw [hh]; decide) rfl
  have hV : (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" (V i).dur.term)).value_ =
      .ok { isStr := false, int := (V i).dur.term } :=
    value_ok (by rw [hh]; decide) rfl
  have hI : Scalar.int_ { isStr := false, int := ((V i).dur.term : Int) } = .ok ((V i).dur.term : Int) := rfl
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr.1]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have hne1 : (S1.voteTerm[k]! == S1.currentTerm[k]!) = false := by
    rw [hct, hvt']; simp; omega
  have heq1 : (((V i).dur.term : Int) == S1.currentTerm[k]!) = true := by rw [hct]; simp
  have hne2 : (S1.voteFor[k]! == S1.cfg.nil) = false := by
    rw [hvf, hnil]; simp [nameOf_ne_nil hc]
  have hmay : S1.mayVote k (S1.voteFor[k]!) = true := by
    rw [hvf]
    unfold State.mayVote
    rw [List.any_eq_true]
    refine ⟨_, hmem, ?_⟩
    have hu := upToDate_logOf hlog (voteFactOf c (V i).dur.term li lt) rfl rfl hup
    simp only [voteFactOf] at hu
    simp [voteFactOf, hct, hu]
  let ns0 : State := { S1 with voteTerm := setInt S1.voteTerm k S1.currentTerm[k]!, votes := votesAdd S1.votes { voter := S1.name k, term := S1.currentTerm[k]!, cand := S1.voteFor[k]! } }
  have hb : S1.bind (atNode (nameOf i) (evStableSetU go!"LastVoteTerm" (V i).dur.term)) =
      .ok (some (S1.remember ns0 k (S1.pre k))) := by
    simp (config := { decide := true }) only [State.bind, State.stableSet, hE, hn, hK, hV, hI, hidx, hready,
      str_beq, ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_false]
    simp only [heq1, ↓reduceIte, State.setVoteTerm, hne1, hne2, hmay, Bool.not_true, Bool.false_eq_true]
    rfl
  have hvotes2 : ∀ v ∈ (S1.remember ns0 k (S1.pre k)).votes, v ∈ S1.votes ∨
      v = { voter := nameOf i, term := ((V i).dur.term : Int), cand := nameOf c } := by
    intro v hv
    have : v ∈ votesAdd S1.votes { voter := S1.name k, term := S1.currentTerm[k]!, cand := S1.voteFor[k]! } := hv
    rw [mem_votesAdd, hname, hct, hvf] at this
    exact this
  have hσv : σ.votes i (V i).dur.term = none := by
    cases hx : σ.votes i (V i).dur.term with
    | none => rfl
    | some x =>
      obtain ⟨c', L, b⟩ := x
      have h1 := (hP.2.2.2.2.1.1 i _ c' L b hx).2.2.1
      have h2 := (hS1.term i hi).2
      omega
  have hSim : Sim cfg (writeSucc S1 (S1.remember ns0 k (S1.pre k))) σ (annV V i (.vterm (V i).dur.term)) := by
    apply Sim.frameG hS1
    · rfl
    · intro m hm; exact Or.inl hm
    · intro m hm; exact hm
    · intro l hl; exact Or.inl hl
    · intro v hv
      rcases hvotes2 v hv with h | rfl
      · exact Or.inl h
      · refine Or.inr ⟨i, c, (V i).dur.term, rfl, Or.inr ⟨?_, ?_, hσv⟩⟩
        · rw [annV_self]
        · rw [annV_dur]; exact hvc
    · intro p hp; exact Or.inl hp
    · rfl
    · rfl
    · rfl
    · intro n hn'; exact Or.inl hn'
    · exact annV_dur V i _
    · exact annV_ann _ hann
    · intro j' hj'
      by_cases hji' : j' = i
      · subst hji'
        refine ⟨k, ?_⟩
        rw [annV_self]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
        have hc' : ({ V j' with ann := some (Write.vterm (V j').dur.term) } : NodeV).cur =
            { (V j').dur with vterm := (V j').dur.term } := by
          unfold NodeV.cur Dur.after Write.apply; rfl
        refine ⟨a1, Or.inl hrdy1, ?_, ?_, ?_, ?_, a7, a8, a9, a10, a11, a12⟩
        · rw [hc']; rw [hcur] at a3; exact a3
        · rw [hc']
          show (setInt S1.voteTerm k S1.currentTerm[k]!)[k]? = _
          rw [hct]; exact setInt_get?_self a4
        · rw [hc']; rw [hcur] at a5; exact a5
        · rw [hc']; rw [hcur] at a6; exact a6
      · obtain ⟨k', hN'⟩ := hS1.nodes j' hj'
        have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji'
        refine ⟨k', ?_⟩
        rw [annV_ne _ _ hji']
        apply SimNode.frame hN'
        all_goals first
          | rfl
          | exact setInt_get?_ne _ _ hne
    · intro j' hj' hl
      by_cases hji' : j' = i
      · subst hji'
        rw [annV_self] at hl ⊢
        have hc' : ({ V j' with ann := some (Write.vterm (V j').dur.term) } : NodeV).cur =
            { (V j').dur with vterm := (V j').dur.term } := by
          unfold NodeV.cur Dur.after Write.apply; rfl
        have := hS1.leaderOk j' hj' hl
        rw [hcur] at this
        rw [hc']
        exact ⟨this.1, this.2.1, this.2.2⟩
      · rw [annV_ne _ _ hji'] at hl ⊢; exact hS1.leaderOk j' hj' hl
    · exact hS1.srvLen
    · intro j' hj'
      by_cases hji' : j' = i
      · subst hji'
        rw [annV_self]
        have hc' : ({ V j' with ann := some (Write.vterm (V j').dur.term) } : NodeV).cur =
            { (V j').dur with vterm := (V j').dur.term } := by
          unfold NodeV.cur Dur.after Write.apply; rfl
        rw [hc']
        refine ⟨Nat.le_refl _, fun _ => ⟨c, ?_, fun _ => hvc.symm⟩⟩
        show _ ∈ votesAdd S1.votes { voter := S1.name k, term := S1.currentTerm[k]!, cand := S1.voteFor[k]! }
        rw [mem_votesAdd, hname, hct, hvf]
        exact Or.inr rfl
      · rw [annV_ne _ _ hji']
        obtain ⟨h1, h2⟩ := hS1.voteRec j' hj'
        refine ⟨h1, fun h0 => ?_⟩
        obtain ⟨c', hc', h3⟩ := h2 h0
        refine ⟨c', ?_, h3⟩
        show _ ∈ votesAdd S1.votes { voter := S1.name k, term := S1.currentTerm[k]!, cand := S1.voteFor[k]! }
        rw [mem_votesAdd]; exact Or.inl hc'
    · exact hS1.logs.annW (w := .vterm (V i).dur.term) hann (fun _ => rfl) (by intro f es h; cases h)
        (by intro a b h; cases h) rfl
    · exact hS1.com.ann rfl rfl rfl rfl rfl rfl rfl (terms_same rfl)
        (fun _ => AnnCut.vterm rfl (by
          have h1 := (hS1.voteRec i hi).1
          rw [hcur] at h1
          exact Nat.lt_of_le_of_ne h1 hvt))
        (fun _ h => h) hann (Nat.le_refl _)
    · unfold annV; exact hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember ns0 k (S1.pre k)) hE (Or.inl rfl) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hK, hV, hn, hidx, hready,
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
        ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok]
      exact ⟨_, rfl⟩)
    (by rw [get!_of hN.2.2.2.2.2.2.2.2.1]; decide)
    (fun h => h.1 h.2)
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (Int.lt_irrefl _)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl,
          show (S1.remember ns0 k (S1.pre k)).base = S1.base from rfl,
          get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  exact ⟨_, _, hst, hSim.violated, hSim⟩

theorem sim_stableSetElect : sim_stableSetElect.law := by
  intro cfg S σ V i k0 hS hP hi hrdy hann hrole hk0 hmay
  apply ev_takes_of_step (fun S2 => Sim cfg S2 σ (upd V i { V i with ann := some (.term ((V i).dur.term + 1)), xfer := false }) ∧
    TokOk S2 (.fact (voteFactOf i ((V i).dur.term + 1) (V i).dur.log.length
      (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log)))) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, hposN⟩ := hS1.node hi
  have hS1eq := hfr.1
  have hcfg1 : S1.cfg = S.cfg := by rw [hS1eq]
  have hkk : k = k0 := by
    have h1 := idx_of hS1.nodup (show S1.cfg.server[k0]? = some (nameOf i) by rw [hcfg1]; exact hk0)
    rw [hidx] at h1; exact Except.ok.inj h1
  subst hkk
  have hcur := NodeV.cur_none hann
  have hct3 : S1.currentTerm[k]? = some ((V i).dur.term : Int) := by rw [hN.2.2.1, hcur]
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := get!_of hct3
  have hrl : S1.role[k]! = candidate := by rw [get!_of hN.2.2.2.2.2.2.2.2.2.1, hrole]
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hname : S1.name k = nameOf i := get!_of hN.1
  have hcfgEq : S1.cfg = cfg := hS1.cfg.1
  -- MayStartElection
  have hmse : S1.mayStartElection k = true := by
    unfold State.mayStartElection
    rcases hmay with h | h | ⟨Q, hQnd, hQ, hQlen⟩
    · rw [hcfgEq, h]; rfl
    · rw [get!_of (hS1.own i hi k hN.1).1, h]; simp
    · have hq : S1.isQuorum (S1.preGranted k) = true := by
        unfold State.preGranted
        simp only [hname]
        obtain ⟨hsrt, hmem⟩ := foldl_cond_setAdd (fun j => j != nameOf i && factsHas S1.msgs
          { type := go!"pregrant", src := j, dst := nameOf i, term := S1.currentTerm[k]! + 1 })
          S1.cfg.server [nameOf i] (List.pairwise_singleton _ _)
        refine quorum_of hS1 hP Q hQnd (fun j hj => (hQ j hj).2.1) hQlen _ hsrt.nodup
          ((hmem _).2 (Or.inl (List.mem_singleton_self _))) ?_
        intro j hj
        obtain ⟨hjs, hji, htok⟩ := hQ j hj
        refine (hmem _).2 (Or.inr ⟨hS1.mem_server hjs, ?_⟩)
        have htok1 := hfr.2.2.2 _ htok
        simp (config := { decide := true }) only [TokOk, preGrantFactOf, ↓reduceIte] at htok1
        have hin : preGrantFactOf j i ((V i).dur.term + 1) ∈ S1.msgs := by
          rcases htok1 with h | h
          · exact h
          · rw [hposN, hct] at h; push_cast at h; omega
        have hne : (nameOf j != nameOf i) = true := by
          simp only [bne_iff_ne, ne_eq]; exact fun e => hji (ev_nameOf_inj e)
        rw [hne, Bool.true_and, ev_factsHas_iff, hct]
        unfold preGrantFactOf at hin
        push_cast at hin
        exact hin
      rw [hq]; simp
  have hvr : S1.voteRequest k (S1.currentTerm[k]! + 1) =
      voteFactOf i ((V i).dur.term + 1) (V i).dur.log.length (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log) := by
    unfold State.voteRequest State.lastTerm voteFactOf
    rw [hname, hlog, lastTerm_logOf, hct]
    simp [logOf]
  have hh : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" ((V i).dur.term + 1))).has = fE ||| fKey ||| fValue ||| fNode := rfl
  have hE : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" ((V i).dur.term + 1))).e_ = .ok go!"stable.set" :=
    e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" ((V i).dur.term + 1))).node_ = .ok (nameOf i) :=
    node_ok (by rw [hh]; decide) rfl
  have hK : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" ((V i).dur.term + 1))).key_ = .ok go!"CurrentTerm" :=
    key_ok (by rw [hh]; decide) rfl
  have hV : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" ((V i).dur.term + 1))).value_ =
      .ok { isStr := false, int := (((V i).dur.term + 1 : Nat) : Int) } :=
    value_ok (by rw [hh]; decide) rfl
  have hI : Scalar.int_ { isStr := false, int := (((V i).dur.term + 1 : Nat) : Int) } = .ok (((V i).dur.term + 1 : Nat) : Int) := rfl
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr.1]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have hne1 : ((((V i).dur.term + 1 : Nat) : Int) == S1.currentTerm[k]!) = false := by rw [hct]; simp; omega
  have heq2 : ((((V i).dur.term + 1 : Nat) : Int) == S1.currentTerm[k]! + 1) = true := by rw [hct]; simp
  have hrc : (S1.role[k]! == candidate) = true := by rw [hrl]; simp
  let ns0 : State := { S1 with currentTerm := setInt S1.currentTerm k (S1.currentTerm[k]! + 1), msgs := factsAdd S1.msgs (S1.voteRequest k (S1.currentTerm[k]! + 1)), transfer := setBool S1.transfer k false }
  have hb : S1.bind (atNode (nameOf i) (evStableSetU go!"CurrentTerm" ((V i).dur.term + 1))) =
      .ok (some (S1.remember ns0 k (S1.pre k))) := by
    simp (config := { decide := true }) only [State.bind, State.stableSet, hE, hn, hK, hV, hI, hidx, hready,
      ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, hrc, andM_true, heq2, State.startElection, hrl,
      bne_self_eq_false, hmse, Bool.not_true]
    rfl
  have hmsgs2 : (S1.remember ns0 k (S1.pre k)).msgs = factsAdd S1.msgs
      (voteFactOf i ((V i).dur.term + 1) (V i).dur.log.length (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log)) := by
    show factsAdd S1.msgs (S1.voteRequest k (S1.currentTerm[k]! + 1)) = _
    rw [hvr]
  have hct2 : (S1.remember ns0 k (S1.pre k)).currentTerm[k]? = some (((V i).dur.term + 1 : Nat) : Int) := by
    show (setInt S1.currentTerm k (S1.currentTerm[k]! + 1))[k]? = _
    rw [hct]; push_cast; exact setInt_get?_self hct3
  have hc' : ({ V i with ann := some (Write.term ((V i).dur.term + 1)) } : NodeV).cur = { (V i).dur with term := (V i).dur.term + 1 } := by
    unfold NodeV.cur Dur.after Write.apply; rfl
  have hSim0 : Sim cfg { writeSucc S1 (S1.remember ns0 k (S1.pre k)) with transfer := S1.transfer, tn := S1.tn } σ
      (annV V i (.term ((V i).dur.term + 1))) := by
    apply Sim.frameG hS1
    · rfl
    · intro m hm
      have : m ∈ (S1.remember ns0 k (S1.pre k)).msgs := hm
      rw [hmsgs2, ev_mem_factsAdd] at this
      rcases this with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨i, (V i).dur.term + 1, _, _, rfl, hi⟩))
    · intro m hm
      show m ∈ (S1.remember ns0 k (S1.pre k)).msgs
      rw [hmsgs2, ev_mem_factsAdd]; exact Or.inl hm
    · intro l hl; exact Or.inl hl
    · intro v hv; exact Or.inl hv
    · intro p hp; exact Or.inl hp
    · rfl
    · rfl
    · rfl
    · intro n hn'; exact Or.inl hn'
    · exact annV_dur V i _
    · exact annV_ann _ hann
    · intro j' hj'
      by_cases hji' : j' = i
      · subst hji'
        refine ⟨k, ?_⟩
        rw [annV_self]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
        refine ⟨a1, Or.inl hrdy1, ?_, ?_, ?_, ?_, a7, a8, a9, a10, a11, a12⟩
        · rw [hc']; exact hct2
        · rw [hc']; rw [hcur] at a4; exact a4
        · rw [hc']; rw [hcur] at a5; exact a5
        · rw [hc']; rw [hcur] at a6; exact a6
      · obtain ⟨k', hN'⟩ := hS1.nodes j' hj'
        have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji'
        refine ⟨k', ?_⟩
        rw [annV_ne _ _ hji']
        apply SimNode.frame hN'
        all_goals first
          | rfl
          | exact setInt_get?_ne _ _ hne
    · intro j' hj' hl
      by_cases hji' : j' = i
      · subst hji'; rw [annV_self] at hl; rw [hrole] at hl; exact absurd hl (by decide)
      · rw [annV_ne _ _ hji'] at hl ⊢; exact hS1.leaderOk j' hj' hl
    · exact hS1.srvLen
    · intro j' hj'
      by_cases hji' : j' = i
      · subst hji'
        rw [annV_self, hc']
        obtain ⟨h1, h2⟩ := hS1.voteRec j' hj'
        rw [hcur] at h1 h2
        refine ⟨by simp only; omega, fun h0 => ?_⟩
        obtain ⟨c, hc, _⟩ := h2 h0
        exact ⟨c, hc, fun e => by simp only at e; omega⟩
      · rw [annV_ne _ _ hji']; exact hS1.voteRec j' hj'
    · exact hS1.logs.annW (w := .term ((V i).dur.term + 1)) hann (fun _ => rfl) (by intro f es h; cases h)
        (by intro a b h; cases h) rfl
    · exact hS1.com.ann rfl rfl rfl rfl rfl rfl (setInt_raise hct3 (by rw [hct]; omega)).1
        (setInt_raise hct3 (by rw [hct]; omega)).2
        (fun _ => annCut_stable (by intro f es h; cases h) (by intro a b h; cases h) (by intro a h; cases h))
        (fun m hm => by
          show m ∈ (S1.remember ns0 k (S1.pre k)).msgs
          rw [hmsgs2, ev_mem_factsAdd]; exact Or.inl hm) hann (Nat.le_succ _)
    · unfold annV; exact hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)
  have hSim : Sim cfg (writeSucc S1 (S1.remember ns0 k (S1.pre k))) σ
      (upd V i { V i with ann := some (.term ((V i).dur.term + 1)), xfer := false }) :=
    Sim.retn S1.transfer S1.tn hSim0 (annX_fields V i _) (fun n hn => hS1.tn n (by
        have : n ∈ S1.tn := hn
        exact this) |>.imp (fun m hm => ⟨by
          show m ∈ (S1.remember ns0 k (S1.pre k)).msgs
          rw [hmsgs2, ev_mem_factsAdd]; exact Or.inl hm.1, hm.2⟩))
      (own_clear hS1 hi hN.1 rfl rfl rfl rfl rfl)
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember ns0 k (S1.pre k)) hE (Or.inl rfl) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hK, hV, hI, hn, hidx, hready,
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
        ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok, hrl]
      exact ⟨_, rfl⟩)
    (by rw [get!_of hN.2.2.2.2.2.2.2.2.1]; decide)
    (fun h => h.1 h.2)
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (by rw [ne_false_of_log (k := k) (show (S1.remember ns0 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (by rw [get!_of hct2, hct]; omega)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember ns0 k (S1.pre k)).snap = S1.snap from rfl,
          show (S1.remember ns0 k (S1.pre k)).base = S1.base from rfl,
          get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  refine ⟨_, _, hst, hSim.violated, hSim, ?_⟩
  simp (config := { decide := true }) only [TokOk, voteFactOf, ↓reduceIte]
  left
  show _ ∈ (S1.remember ns0 k (S1.pre k)).msgs
  rw [hmsgs2, ev_mem_factsAdd]; exact Or.inr rfl

set_option maxHeartbeats 400000 in
theorem sim_stableSetSame : sim_stableSetSame.law := by
  intro cfg S σ V i hS hP hi hrdy hann
  apply ev_takes_of_step (fun S2 => Sim cfg S2 σ (annV V i (.term (V i).dur.term))) hS hP
  intro S1 hS1 hfr
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hcur := NodeV.cur_none hann
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := by rw [get!_of hN.2.2.1, hcur]
  have hh : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (V i).dur.term)).has =
      fE ||| fKey ||| fValue ||| fNode := rfl
  have hE : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (V i).dur.term)).e_ = .ok go!"stable.set" :=
    e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (V i).dur.term)).node_ = .ok (nameOf i) :=
    node_ok (by rw [hh]; decide) rfl
  have hK : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (V i).dur.term)).key_ = .ok go!"CurrentTerm" :=
    key_ok (by rw [hh]; decide) rfl
  have hV : (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (V i).dur.term)).value_ =
      .ok { isStr := false, int := (V i).dur.term } :=
    value_ok (by rw [hh]; decide) rfl
  have hI : Scalar.int_ { isStr := false, int := ((V i).dur.term : Int) } = .ok ((V i).dur.term : Int) := rfl
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr.1]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have heq : (((V i).dur.term : Int) == S1.currentTerm[k]!) = true := by rw [hct]; simp
  have hb : S1.bind (atNode (nameOf i) (evStableSetU go!"CurrentTerm" (V i).dur.term)) =
      .ok (some (S1.remember S1 k (S1.pre k))) := by
    simp (config := { decide := true }) only [State.bind, State.stableSet, hE, hn, hK, hV, hI, hidx, hready,
      str_beq, ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [heq, ↓reduceIte]
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember S1 k (S1.pre k)) hE (Or.inl rfl) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hK, hV, hI, hn, hidx, hready,
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
        ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok]
      exact ⟨_, rfl⟩)
    (by rw [get!_of hN.2.2.2.2.2.2.2.2.1]; decide)
    (fun h => h.1 h.2)
    (by rw [ne_false_of_log (k := k) (show (S1.remember S1 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (by rw [ne_false_of_log (k := k) (show (S1.remember S1 k (S1.pre k)).log = S1.log from rfl)]; rfl)
    (Int.lt_irrefl _)
    (by rw [show (S1.remember S1 k (S1.pre k)).snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember S1 k (S1.pre k)).snap = S1.snap from rfl,
          show (S1.remember S1 k (S1.pre k)).base = S1.base from rfl,
          get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  have hc' : ({ V i with ann := some (Write.term (V i).dur.term) } : NodeV).cur = (V i).cur := by
    rw [hcur]; unfold NodeV.cur Dur.after Write.apply; rfl
  refine ⟨_, _, hst, violated_keep hS1.violated rfl rfl rfl, ?_⟩
  apply Sim.frame hS1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro n hn'; exact Or.inl hn'
  · exact annV_dur V i _
  · exact annV_ann _ hann
  · intro j' hj'
    by_cases hji' : j' = i
    · subst hji'
      refine ⟨k, ?_⟩
      rw [annV_self]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
      exact ⟨a1, Or.inl hrdy1, hc' ▸ a3, hc' ▸ a4, hc' ▸ a5, hc' ▸ a6, a7, a8, a9, a10, a11, a12⟩
    · obtain ⟨k', hN'⟩ := hS1.nodes j' hj'
      refine ⟨k', ?_⟩
      rw [annV_ne _ _ hji']
      apply SimNode.frame hN' <;> rfl
  · intro j' hj' hl
    by_cases hji' : j' = i
    · subst hji'; rw [annV_self] at hl ⊢; rw [hc']; exact hS1.leaderOk j' hj' hl
    · rw [annV_ne _ _ hji'] at hl ⊢; exact hS1.leaderOk j' hj' hl
  · exact hS1.srvLen
  · intro j' hj'
    by_cases hji' : j' = i
    · subst hji'; rw [annV_self, hc']; exact hS1.voteRec j' hj'
    · rw [annV_ne _ _ hji']; exact hS1.voteRec j' hj'
  · exact hS1.logs.annW (w := .term (V i).dur.term) hann (fun _ => rfl) (by intro f es h; cases h)
      (by intro a b h; cases h) rfl
  · refine hS1.com.keep rfl rfl rfl (fun l hl ho => hS1.com.ledHas l hl ho) (fun j hj => ?_) rfl
      (hS1.com.flight_keep (fun _ h => h) (fun j => ?_) (fun j _ => ?_)) ?_
    · by_cases e : j = i
      · subst e; rw [annV_self]
        exact annCut_stable (by intro f es h; cases h) (by intro a b h; cases h) (by intro a h; cases h)
      · rw [annV_ne _ _ e]; exact hS1.com.annCut j hj
    · by_cases e : j = i
      · subst e; rw [annV_self]
      · rw [annV_ne _ _ e]
    · by_cases e : j = i
      · subst e; rw [annV_self, hc']; exact Nat.le_refl _
      · rw [annV_ne _ _ e]; exact Nat.le_refl _
    · intro j hj
      by_cases e : j = i
      · subst e; rw [annV_self]; simp [NodeV.cur, Dur.after, Write.apply]
      · rw [annV_ne _ _ e]; exact hS1.com.curTerm j hj
  · unfold annV; exact hS1.own.keep rfl rfl rfl (upd_xt V i _ rfl rfl)

end HraftSim
end EtcdGrove
end Perennial

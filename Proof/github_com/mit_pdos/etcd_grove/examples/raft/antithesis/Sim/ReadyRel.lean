/-
Lean-first (no Rocq counterpart).

# The refinement to Antithesis's binding: the relation after a `ready` (#33 S4, the invariant phase)

What `Ready` (B 439-447) leaves at node `n` is `OnDisk`'s successor (`odS`: the node's term, vote,
log, commit, confirmation; the roles, facts, votes, leaders, leader logs, `chain`, `termLen` given)
with `InMemory`'s configuration fields (`rdS`), and `Step`'s `i` (`readyS`). `ready_rel`: under side
conditions on the new values (`ReadyOk`, which `Ready.lean` proves per kind of `Ready`), the
relation holds of it with the node's view replaced, and `GlobalOk` with it. The other nodes'
facts are kept since `msgs`, `votes`, `leaders` only grow, `ledLog` only grows (at most the node's
term changes, extended or added), `chain` is extended and `termLen` dominated.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.SendRel
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.ReadyOD
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.LiftC

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open AntCheck

section rel
variable [GooseExts]

/-! ## Helpers: lists, leader logs, `Sendable` -/

theorem rr_set_get {α : Type} [Inhabited α] {N : Nat} {l : List α} {n : Fin N} (x : α) (hl : l.length = N)
    (k : Fin N) : (l.set n.val x)[k.val]! = if k = n then x else l[k.val]! := by
  by_cases h : k = n
  · subst h; rw [if_pos rfl, get!_set_self _ (by omega)]
  · rw [if_neg h, get!_set_ne _ _ (fun e => h (Fin.ext e))]

theorem rr_take_prefix {α : Type} {a b : List α} {k : Nat} (h : a <+: b) (hk : k ≤ a.length) :
    b.take k = a.take k := by
  obtain ⟨e, rfl⟩ := h
  exact List.take_append_of_le_length hk

theorem rr_subSeq_append (s e : List Entry) (m k : Int) (h : k ≤ s.length) :
    subSeq (s ++ e) m k = subSeq s m k := by
  unfold subSeq
  by_cases h1 : m > k
  · simp only [h1, ite_true]
  · by_cases h2 : m < 1
    · simp only [h1, h2, true_or, ite_true, ite_false]
    · have h3 : ¬ (k > ((s ++ e).length : Int)) := by simp only [List.length_append]; omega
      have h4 : ¬ (k > (s.length : Int)) := by omega
      simp only [h1, h2, h3, h4, or_self, ite_false]
      congr 1
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem rr_termAt_append (s e : List Entry) (k : Int) (h : k ≤ s.length) :
    termAt (s ++ e) k = termAt s k := by
  unfold termAt
  by_cases h1 : k > 0
  · have h2 : k ≤ ((s ++ e).length : Int) := by simp only [List.length_append]; omega
    rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h⟩,
      getElem!_pos (s ++ e) _ (by simp only [List.length_append]; omega), getElem!_pos s _ (by omega),
      List.getElem_append_left]
  · rw [if_neg (fun h' => h1 h'.1), if_neg (fun h' => h1 h'.1)]

theorem rr_recordedIn_mono {ch ch' l l' : List Entry} {tl tl' : TermFn Int} {c t : Int}
    (hch : ch <+: ch') (hl : l <+: l') (htl : ∀ q ∈ tl, ∃ q' ∈ tl', q'.1 = q.1 ∧ q.2 ≤ q'.2)
    (h : recordedIn ch tl l c t = .ok true) : recordedIn ch' tl' l' c t = .ok true := by
  obtain ⟨e1, rfl⟩ := hch
  obtain ⟨e2, rfl⟩ := hl
  unfold recordedIn at h ⊢
  cases hc : (decide (c ≤ (l.length : Int)) && decide (c ≤ (ch.length : Int)))
  · simp only [hc, Bool.not_false, ite_true] at h; cases h
  have hc2 : c ≤ l.length ∧ c ≤ ch.length := by simpa using hc
  have hc' : (decide (c ≤ ((l ++ e2).length : Int)) && decide (c ≤ ((ch ++ e1).length : Int))) = true := by
    simp only [List.length_append, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hc, hc', Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
  cases ha : tl.any (fun p => decide (p.1 ≤ t) && decide (p.2 ≥ c))
  · simp only [ha, Bool.not_false, ite_true] at h; cases h
  have ha' : tl'.any (fun p => decide (p.1 ≤ t) && decide (p.2 ≥ c)) = true := by
    obtain ⟨q, hq, hq2⟩ := List.any_eq_true.mp ha
    obtain ⟨q', hq', h1, h2⟩ := htl q hq
    refine List.any_eq_true.mpr ⟨q', hq', ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2 ⊢; omega
  simp only [ha, ha', Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
  rw [rr_subSeq_append _ _ _ _ hc2.2, rr_subSeq_append _ _ _ _ hc2.1]
  exact h

/-- `Sendable` is kept when the leaders grow, the leader logs are extended, `chain` is extended and
`termLen` dominated. -/
theorem rr_sendableIn_mono {ld ld' : List LeaderRec} {ll ll' : TermFn (List Entry)} {ch ch' : List Entry}
    {tl tl' : TermFn Int} {f : AppendFact}
    (hld : ∀ x ∈ ld, x ∈ ld') (hll : ∀ t l, ll.get t = .ok l → ∃ e, ll'.get t = .ok (l ++ e))
    (hch : ch <+: ch') (htl : ∀ q ∈ tl, ∃ q' ∈ tl', q'.1 = q.1 ∧ q.2 ≤ q'.2)
    (h : sendableIn ld ll ch tl f = .ok true) : sendableIn ld' ll' ch' tl' f = .ok true := by
  unfold sendableIn at h ⊢
  cases h1 : ld.contains { server := f.src, term := f.term } <;>
    simp only [h1, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h
  · cases h
  have h1' : ld'.contains { server := f.src, term := f.term } = true :=
    List.contains_iff_mem.mpr (hld _ (List.contains_iff_mem.mp h1))
  cases h2 : ll.has f.term <;>
    simp only [h2, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h
  · cases h
  cases hg : ll.get f.term with
  | error e => rw [hg] at h; cases h
  | ok l =>
    rw [hg, eok_bind] at h
    obtain ⟨e, hg'⟩ := hll _ _ hg
    simp only [h1', TermFn.has_of_get hg', hg', Bool.not_true, Bool.false_eq_true, ite_false, eok_bind]
    by_cases h3 : ¬ (f.prevLogIndex + (f.entries.length : Int) ≤ (l.length : Int))
    · simp only [h3, decide_false, Bool.not_false, ite_true] at h; cases h
    have h3 := Classical.not_not.mp h3
    have h3' : f.prevLogIndex + (f.entries.length : Int) ≤ ((l ++ e).length : Int) := by
      simp only [List.length_append]; omega
    simp only [h3, h3', decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
    have hp : f.prevLogIndex ≤ l.length := by omega
    rw [rr_termAt_append _ _ _ hp, rr_subSeq_append _ _ _ _ h3]
    by_cases h4 : (f.prevLogTerm != termAt l f.prevLogIndex) = true
    · simp only [h4, ite_true] at h; cases h
    simp only [Bool.not_eq_true] at h4
    simp only [h4, Bool.false_eq_true, ite_false] at h ⊢
    cases hs : subSeq l (f.prevLogIndex + 1) (f.prevLogIndex + (f.entries.length : Int)) with
    | error e => rw [hs] at h; cases h
    | ok sub =>
      simp only [hs, eok_bind] at h ⊢
      cases he : entriesEqual f.entries sub with
      | error e => rw [he] at h; cases h
      | ok b =>
        simp only [he, eok_bind] at h ⊢
        cases b
        · simp only [Bool.not_false, ite_true] at h; cases h
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
        cases hz : (f.commit == 0)
        · simp only [hz] at h ⊢
          change AntCheck.orM (.ok false) _ = _ at h
          change AntCheck.orM (.ok false) _ = _
          rw [orM_false] at h ⊢
          exact rr_recordedIn_mono hch ⟨e, rfl⟩ htl h
        · rfl

theorem rr_get_cons {α : Type} (q : Int × α) (qs : TermFn α) (t : Int) :
    TermFn.get (q :: qs) t = if q.1 = t then .ok q.2 else TermFn.get qs t := by
  unfold TermFn.get
  by_cases h : q.1 = t
  · simp only [List.find?_cons, h, beq_self_eq_true, if_true]; rfl
  · have : (q.1 == t) = false := by simpa using h
    simp only [List.find?_cons, this, if_neg h]

theorem rr_get_with_self {α : Type} (f : TermFn α) (t : Int) (v : α) : (f.with t v).get t = .ok v := by
  induction f with
  | nil => simp only [TermFn.with, rr_get_cons, if_true]
  | cons q qs ih =>
    unfold TermFn.with
    split
    · rw [rr_get_cons, if_pos rfl]
    · rw [rr_get_cons, if_neg (by omega)]; exact ih

theorem rr_get_with_ne {α : Type} (f : TermFn α) {t t' : Int} (v : α) (h : t' ≠ t) :
    (f.with t v).get t' = f.get t' := by
  induction f with
  | nil =>
    simp only [TermFn.with, rr_get_cons, if_neg (Ne.symm h)]
  | cons q qs ih =>
    unfold TermFn.with
    split
    · rw [rr_get_cons, if_neg (Ne.symm h)]
      split
      · rename_i he; rw [rr_get_cons, if_neg (by rw [he]; exact Ne.symm h)]
      · rfl
    · rw [rr_get_cons, rr_get_cons, ih]

theorem rr_mem_with {α : Type} {f : TermFn α} {t : Int} {v : α} {x : Int × α} (h : x ∈ f.with t v) :
    x ∈ f ∨ x = (t, v) := by
  induction f with
  | nil => simp only [TermFn.with, List.mem_singleton] at h; exact .inr h
  | cons q qs ih =>
    unfold TermFn.with at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr h
      · split at h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inl h
    · rcases List.mem_cons.mp h with h | h
      · exact .inl (h ▸ List.mem_cons_self ..)
      · exact (ih h).imp (List.mem_cons_of_mem _) id

theorem rr_get_of_has {α : Type} {f : TermFn α} {t : Int} (h : f.has t = true) : ∃ x, f.get t = .ok x := by
  unfold TermFn.has at h; unfold TermFn.get
  cases hf : f.find? (fun p => p.1 == t) with
  | some p => exact ⟨p.2, rfl⟩
  | none =>
    obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp h
    exact absurd hf (by rw [List.find?_eq_none]; intro hn; exact (hn p hp) hpt |>.elim)

theorem rr_has_with {α : Type} {f : TermFn α} {t t' : Int} (v : α) (h : f.has t' = true) :
    (f.with t v).has t' = true := by
  by_cases ht : t' = t
  · subst ht; exact TermFn.has_of_get (rr_get_with_self f t' v)
  · obtain ⟨x, hx⟩ := rr_get_of_has h
    exact TermFn.has_of_get (x := x) (by rw [rr_get_with_ne f v ht]; exact hx)

theorem rr_granted_mono {s1 s : State} (i : Nat) (hcfg : s1.cfg = s.cfg)
    (hct : s1.currentTerm[i]! = s.currentTerm[i]!)
    (hm : ∀ f ∈ s.msgs, f ∈ s1.msgs) (hv : ∀ y ∈ s.votes, y ∈ s1.votes) {x : Str}
    (hx : (s.granted i).has x = true) : (s1.granted i).has x = true := by
  unfold State.granted at hx ⊢
  rw [hcfg, hct]
  simp only [SSet.has, List.contains_iff_mem] at hx ⊢
  have hfold := foldl_setAdd_mono (P := fun j => (j != s.cfg.server[i]! &&
      s.msgs.contains { type := go!"grant", src := j, dst := s.cfg.server[i]!, term := s.currentTerm[i]! }) = true)
    (P' := fun j => (j != s.cfg.server[i]! &&
      s1.msgs.contains { type := go!"grant", src := j, dst := s.cfg.server[i]!, term := s.currentTerm[i]! }) = true)
    (fun j hj => by
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hj ⊢
      exact ⟨hj.1, hm _ hj.2⟩) x s.cfg.server [] []
  split at hx <;> split
  · rcases mem_setAdd.mp hx with h | h
    · exact mem_setAdd.mpr (.inl (hfold (fun _ h => h) h))
    · exact mem_setAdd.mpr (.inr h)
  · rename_i h1 h2
    exact absurd (hv _ h1) h2
  · exact mem_setAdd.mpr (.inl (hfold (fun _ h => h) hx))
  · exact hfold (fun _ h => h) hx

/-- The state after a `ready` report at node `n` (`Ready`'s result, with `Step`'s `i`). -/
def readyS (S : State) (n : Nat) (t1 : Int) (vo : Option Str) (L1 : List Entry) (c : Int)
    (ro : List Str) (cf : Confirmed) (M : List Fact) (Vs : List VoteRec) (ld : List LeaderRec)
    (ll : TermFn (List Entry)) (p : Pre) (ch : List Entry) (tl : TermFn Int) (vi : SSet)
    (r : MemResult) : State :=
  { rdS (odS S n t1 vo L1 c ro cf M Vs ld ll p ch tl vi) r with i := S.i + 1 }

/-- **The side conditions of a `ready` at node `n`** leaving the new view `w` (its protocol state
`w.ps`) and the binding's new values: the node's durable fields are `w`'s; facts, votes and
leaders only grow, by the node's own (an ack of the node at its new term, covered by its new
confirmation or commit; its vote at its new term; its leadership at its term), each certified by
`G`; the leader logs unchanged, or the node's term's set to its new log (a leader's win or store,
extending what was there); `chain` extended, `termLen` dominated, the node's commit within and
agreeing with `chain`, recorded; the confirmation kept or moved to the new term (never lower at
the same term), a prefix of its term's leader log; the node's C2 and drain facts at the new
state. -/
structure ReadyOk (R : RunCfg) (dec : CCDec) (S : State) (V : Fin R.N → NodeView) (net : List Msg)
    (G : RaftFacts) (n : Fin R.N)
    (w : NodeView) (t1 : Int) (vo : Option Str) (L1 : List Entry) (c : Int)
    (ro : List Str) (cf : Confirmed) (M : List Fact) (Vs : List VoteRec) (ld : List LeaderRec)
    (ll : TermFn (List Entry)) (p : Pre) (ch : List Entry) (tl : TermFn Int) (vi : SSet)
    (r : MemResult) : Prop where
  -- the node's durable fields
  hterm : t1 = uint.Z w.ps.term
  tge : S.currentTerm[n.val]! ≤ t1
  hvote : match vo with
    | some x => x = nameOf w.ps.vote ∧ S.bootTerm < t1
    | none => (t1 = S.currentTerm[n.val]! ∧ S.vote n.val = nameOf w.ps.vote) ∨
        (S.currentTerm[n.val]! < t1 ∧ w.ps.vote = W64 0)
  hlog : L1 = logOf w.ps.log
  hcommit : c = uint.Z w.ps.commit
  cge : S.commitIndex[n.val]! ≤ c
  hrole : ro[n.val]! = roleOf w.ps.role
  rlen : ro.length = R.N
  rother : ∀ k : Fin R.N, k ≠ n → ro[k.val]! = S.role[k.val]!
  rstay : ro[n.val]! = candidate → t1 = S.currentTerm[n.val]! → S.role[n.val]! = candidate
  hdel : w.delivered = (V n).delivered
  -- the node's view: its disk raft's state (no ghost prefix), the announced write the old disk,
  -- not made; queue, reads and configuration kept; raft's facts
  hfp : w.r.fp = []
  hdur : w.dur = durOf w.r
  hundo : w.undo = some (V n).dur
  hmade : w.made = false
  hmems : w.mems = (V n).mems
  hreads : w.reads = (V n).reads
  hcfg : w.conf = (V n).conf ∧ w.confAt = (V n).confAt
  confLag : ConfLag dec R w
  facts : NodeFacts R n w
  hmem : r.config = S.config ∧ r.confAt = S.confAt
  hviol : vi = []
  pre : PreOk S n.val L1 p
  pconf : p.confirmed = S.confirmed[n.val]!
  pmsgs : ∀ a, a ∈ p.msgs ↔ a ∈ M ∧ a ∉ S.msgs
  /-- the announced write's votes are the new ones (`OnDisk`'s `pre`; #33 parity B2, Sim round 27) -/
  pvotes : ∀ y, y ∈ p.votes ↔ y ∈ Vs ∧ y ∉ S.votes
  /-- a new vote request is the node's, above its old term (`elect`, B 312, 409) -/
  mvote : ∀ f ∈ M, f ∉ S.msgs → f.type = go!"vote" → f.src = nameOf (nodeId n) ∧ S.currentTerm[n.val]! < f.term
  /-- a new leader record is at the node's old term (`OnDisk`, B 300; a win keeps the term) -/
  lterm : ∀ l ∈ ld, l ∉ S.leaders → t1 = S.currentTerm[n.val]!
  /-- a new vote for another node answers its vote request (`OnDisk`'s `voted`, B 318-326) -/
  vcause : ∀ y ∈ Vs, y ∉ S.votes → y.voter ≠ y.cand →
    ∃ m ∈ net, m.ty = .vote ∧ nameOf m.src = y.cand ∧ uint.Z m.term = y.term
  -- facts, votes, leaders
  msub : ∀ f ∈ S.msgs, f ∈ M
  mnew : ∀ f ∈ M, f ∉ S.msgs → (f.type = go!"vote" ∧ S.bootTerm < f.term) ∨
    (f.type = go!"ack" ∧ f.src = nameOf (nodeId n) ∧ (∃ j : Fin R.N, f.dst = nameOf (nodeId j)) ∧
      f.term = t1 ∧ ((cf.term = f.term ∧ f.index ≤ cf.index) ∨ f.index ≤ c))
  vsub : ∀ y ∈ S.votes, y ∈ Vs
  vnew : ∀ y ∈ Vs, y ∉ S.votes →
    y = { voter := nameOf (nodeId n), term := t1, cand := nameOf w.ps.vote } ∧ w.ps.vote ≠ W64 0 ∧
      (nodeId n, w.ps.term, w.ps.vote) ∈ G.votes
  vin : vo ≠ none → { voter := nameOf (nodeId n), term := t1, cand := nameOf w.ps.vote } ∈ Vs
  lsub : ∀ l ∈ S.leaders, l ∈ ld
  lnew : ∀ l ∈ ld, l ∉ S.leaders →
    l = { server := nameOf (nodeId n), term := t1 } ∧ ro[n.val]! = leader ∧
      (nodeId n, w.ps.term) ∈ G.leaders
  glead : ro[n.val]! = leader → (nodeId n, w.ps.term) ∈ G.leaders
  -- leader logs
  hll : ll = S.ledLog ∨
    (ll = S.ledLog.with t1 L1 ∧ ro[n.val]! = leader ∧ t1 = S.currentTerm[n.val]! ∧
      (∀ l, S.ledLog.get t1 = .ok l → l <+: L1) ∧ { server := nameOf (nodeId n), term := t1 } ∈ ld ∧
      ∃ t l0, uint.Z t = t1 ∧ (t, l0) ∈ G.camps ∧ l0 <+: w.ps.log)
  -- chain and termLen
  hchain : S.chain <+: ch
  chainC : c ≤ ch.length ∧ ch.take c.toNat = L1.take c.toNat
  tlLen : ∀ q ∈ tl, q.2 ≤ ch.length
  tlC : c = 0 ∨ ∃ q ∈ tl, q.1 ≤ t1 ∧ c ≤ q.2
  tlDom : ∀ q ∈ S.termLen, ∃ q' ∈ tl, q'.1 = q.1 ∧ q.2 ≤ q'.2
  chainG : ∃ c' ≤ G.committed.length, ch = logOf (G.committed.take c')
  tlG : ∀ q ∈ tl, 0 ≤ q.2 ∧ ∃ x, uint.Z x = q.1 ∧ (x, q.2.toNat) ∈ G.commits
  logG : w.ps.log ∈ G.logs
  -- the confirmation
  cmono : cf = S.confirmed[n.val]! ∨
    (cf.term = t1 ∧ ll.has t1 = true ∧
      ((S.confirmed[n.val]!).term = t1 → (S.confirmed[n.val]!).index ≤ cf.index))
  hconf : ∀ l, ll.get cf.term = .ok l →
    cf.index ≤ L1.length ∧ cf.index ≤ l.length ∧ L1.take cf.index.toNat = l.take cf.index.toNat
  -- the node's C2 and drain facts
  lpart : LeaderPart (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) n w
  cpart : CandPart (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) n w
  hpend : ∀ q ∈ w.pend, PendOk R.N (nodeId n) w q
  hxpend : ∀ x ∈ w.xpend, XPendOk R.N (nodeId n) w.ps x
  hqs : ∀ q ∈ w.qs, QsOk R (readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) n w q
  drain : w.told = (V n).told ∧ w.cause = (V n).cause ∧ w.xcause = (V n).xcause
  hlead : LeadOk n w
  hvself : VoteSelf n w
  -- C3's recorded commits, C4's leader commits
  rnf : ro[n.val]! ≠ follower → t1 = S.currentTerm[n.val]! → S.role[n.val]! ≠ follower
  tlMono : ∀ T, tlOld S.termLen T ≤ tlOld tl T
  tlNew : ∀ T, tlOld S.termLen T < tlOld tl T → T = t1 ∧ (∃ l ∈ ld, l.term = t1) ∧
    ∀ k : Fin R.N, k ≠ n → S.role[k.val]! = leader → S.currentTerm[k.val]! = t1 →
      ∃ c0, S.memCommit k.val = .ok c0 ∧ tlOld tl t1 ≤ c0
  tlSelf : ro[n.val]! = leader → (termAt L1 c = t1 → c ≤ tlOld tl t1) ∧ tlOld tl t1 ≤ c
  -- C3's leader configurations
  lconf : ∀ T, ll.has T = true → ∃ (l : List EntryM) (a : Nat) (cs : CCState),
    ll.get T = .ok (logOf l) ∧ r.ledAt.get T = .ok (a : Int) ∧ cfgFold dec R.c0 (l.take a) = some cs ∧
    r.ledConf.get T = .ok (confView R.N cs) ∧ (R.md.confChanges = false → EntsNormal l)
  -- C3's `termLen` sorted
  tlSort : tl.Pairwise (fun a b => a.1 < b.1)

/-! ## The new state, piece by piece -/

section main
variable {R : RunCfg} {dec : CCDec} {xnet : List XMsg} {S : State} {V : Fin R.N → NodeView} {net : List Msg} {G : RaftFacts} {n : Fin R.N}
    {w : NodeView} {t1 : Int} {vo : Option Str} {L1 : List Entry} {c : Int} {ro : List Str}
    {cf : Confirmed} {M : List Fact} {Vs : List VoteRec} {ld : List LeaderRec}
    {ll : TermFn (List Entry)} {p : Pre} {ch : List Entry} {tl : TermFn Int} {vi : SSet}
    {r : MemResult}

set_option hygiene false in
local notation "S₂" => readyS S n.val t1 vo L1 c ro cf M Vs ld ll p ch tl vi r

theorem rr_nameOf_zero : nameOf (W64 0) = [] := by unfold nameOf; simp

set_option hygiene false in
local notation "S₂[" v "]" => readyS S n.val t1 v L1 c ro cf M Vs ld ll p ch tl vi r

/-- What the vote is at the new state. -/
def VoteAt (S S2 : State) (n : Fin R.N) (w : NodeView) (t1 : Int) (Vs : List VoteRec) : Prop :=
  S2.vote n.val = nameOf w.ps.vote ∧
    (S2.vote n.val ≠ [] → { voter := nameOf (nodeId n), term := t1, cand := S2.vote n.val } ∈ Vs) ∧
    (∀ k : Fin R.N, k ≠ n → S2.vote k.val = S.vote k.val) ∧
    S2.voteTerm[n.val]! ≤ t1 ∧ (∀ k : Fin R.N, k ≠ n → S2.voteTerm[k.val]! = S.voteTerm[k.val]!)

/-- The leader logs only grow. -/
theorem rr_ll (hok : ReadyOk R dec S V net G n w t1 vo L1 c ro cf M Vs ld ll p ch tl vi r) :
    (∀ t l, S.ledLog.get t = .ok l → ∃ e, ll.get t = .ok (l ++ e)) ∧
    (∀ t, S.ledLog.has t = true → ll.has t = true) := by
  rcases hok.hll with h | ⟨h, -, -, hpre, -⟩
  · subst h; exact ⟨fun t l hl => ⟨[], by rw [hl, List.append_nil]⟩, fun t h => h⟩
  · subst h
    refine ⟨fun t l hl => ?_, fun t ht => rr_has_with _ ht⟩
    by_cases ht : t = t1
    · subst ht
      obtain ⟨e, he⟩ := hpre l hl
      exact ⟨e, by rw [rr_get_with_self, he]⟩
    · exact ⟨[], by rw [rr_get_with_ne _ _ ht, hl, List.append_nil]⟩

theorem rr_ct_n (h : S.currentTerm.length = R.N) : (S₂).currentTerm[n.val]! = t1 :=
  get!_set_self _ (by omega)
theorem rr_ct_o {k : Fin R.N} (hk : k ≠ n) : (S₂).currentTerm[k.val]! = S.currentTerm[k.val]! :=
  get!_set_ne _ _ (fun e => hk (Fin.ext e))
theorem rr_log_n (h : S.log.length = R.N) : (S₂).log[n.val]! = L1 := get!_set_self _ (by omega)
theorem rr_log_o {k : Fin R.N} (hk : k ≠ n) : (S₂).log[k.val]! = S.log[k.val]! :=
  get!_set_ne _ _ (fun e => hk (Fin.ext e))
theorem rr_cm_n (h : S.commitIndex.length = R.N) : (S₂).commitIndex[n.val]! = c := get!_set_self _ (by omega)
theorem rr_cm_o {k : Fin R.N} (hk : k ≠ n) : (S₂).commitIndex[k.val]! = S.commitIndex[k.val]! :=
  get!_set_ne _ _ (fun e => hk (Fin.ext e))
theorem rr_cf_n (h : S.confirmed.length = R.N) : (S₂).confirmed[n.val]! = cf := get!_set_self _ (by omega)
theorem rr_cf_o {k : Fin R.N} (hk : k ≠ n) : (S₂).confirmed[k.val]! = S.confirmed[k.val]! :=
  get!_set_ne _ _ (fun e => hk (Fin.ext e))

theorem rr_vote_ne_ack : (go!"vote" : Str) ≠ go!"ack" := by decide

end main

end rel

end AntSim
end EtcdGrove
end Perennial

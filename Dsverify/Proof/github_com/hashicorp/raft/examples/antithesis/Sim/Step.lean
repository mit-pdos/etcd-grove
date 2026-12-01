/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): taking a report, generically

The part of every `sim_<kind>.law`'s proof that does not depend on the event: `Checker.next` first
runs the `GC` steps due (`gcLoop`), which keep `Sim`, the reports' tokens (`TokOk`) and the
invariants `violated` tests, and terminate within `gcFuel` (each removes a fact or a leader log);
then the step. `takes_of_step`: to take `ev` from `S`, it suffices that `ev`'s step, from any state
`GC` reaches from `S` with nothing more due, gives a state related by `Sim` (whose `violated` is
then empty: `violated_nil`).

Also the small facts about the checker's operations the laws share (`Fact.equal`, `factsHas`, the
servers' positions in a configuration built by `setOf`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.proto.Invariant
public import Perennial.Golang.Theory.String

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-! ## Equality tests -/

theorem entriesEqual_iff (a b : List HraftCheck.Entry) : entriesEqual a b = true ↔ a = b := by
  unfold entriesEqual
  constructor
  · intro h
    split at h
    · cases h
    · exact beq_iff_eq.mp h
  · intro h
    subst h
    simp

theorem entriesEqual_self (a : List HraftCheck.Entry) : entriesEqual a a = true :=
  (entriesEqual_iff a a).mpr rfl

theorem Fact.equal_iff (f g : Fact) : f.equal g = true ↔ f = g := by
  constructor
  · intro h
    unfold Fact.equal at h
    simp only [Bool.and_eq_true, beq_iff_eq, entriesEqual_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    cases f
    cases g
    simp_all
  · intro h
    subst h
    unfold Fact.equal
    simp [entriesEqual_self]

theorem factsHas_iff (s : List Fact) (f : Fact) : factsHas s f = true ↔ f ∈ s := by
  unfold factsHas
  rw [List.any_eq_true]
  constructor
  · rintro ⟨g, hg, he⟩
    rw [Fact.equal_iff] at he
    subst he
    exact hg
  · intro h
    exact ⟨f, h, (Fact.equal_iff f f).mpr rfl⟩

theorem mem_factsAdd (s : List Fact) (f x : Fact) : x ∈ factsAdd s f ↔ x ∈ s ∨ x = f := by
  unfold factsAdd
  split
  · rename_i h
    rw [factsHas_iff] at h
    constructor
    · exact Or.inl
    · rintro (h' | h')
      · exact h'
      · subst h'; exact h
  · simp

theorem mem_factsMinus (s t : List Fact) (x : Fact) : x ∈ factsMinus s t ↔ x ∈ s ∧ x ∉ t := by
  unfold factsMinus
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 => ?_⟩
    rw [← factsHas_iff] at h3
    rw [h3] at h2
    cases h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases h : factsHas t x
    · rfl
    · exact absurd ((factsHas_iff t x).mp h) h2

/-! ## Positions of servers -/

theorem strLess_irrefl (a : Str) : strLess a a = false := by
  unfold strLess
  simp [go.goStringLt_irrefl]

theorem strLess_trans {a b c : Str} (h1 : strLess a b = true) (h2 : strLess b c = true) :
    strLess a c = true := by
  unfold strLess at *
  simp only [decide_eq_true_eq] at *
  exact go.goStringLt_trans h1 h2

theorem strLess_total {a b : Str} (h1 : strLess a b = false) (h2 : a ≠ b) : strLess b a = true := by
  unfold strLess at *
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *
  exact Classical.byContradiction (fun h3 => h2 (go.goStringLt_eq_of_not_lt h1 h3))

/-- A sorted set (`setAdd`'s invariant). -/
def Sorted (s : SSet) : Prop := s.Pairwise (fun a b => strLess a b = true)

theorem mem_takeWhile_imp' {α : Type} {p : α → Bool} : ∀ {l : List α} {y : α}, y ∈ l.takeWhile p → p y = true
  | [], _, h => by simp at h
  | x :: xs, y, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i hx
      rcases List.mem_cons.mp h with h | h
      · subst h; exact hx
      · exact mem_takeWhile_imp' h
    · simp at h

theorem setAdd_sorted (s : SSet) (x : Str) (h : Sorted s) : Sorted (setAdd s x) := by
  unfold setAdd
  simp only
  generalize ht : s.takeWhile (fun y => strLess y x) = t
  generalize hd' : s.dropWhile (fun y => strLess y x) = d
  have hs : s = t ++ d := by rw [← ht, ← hd']; exact List.takeWhile_append_dropWhile.symm
  have hall : ∀ a ∈ t, strLess a x = true := by
    intro a ha; rw [← ht] at ha; exact mem_takeWhile_imp' (p := fun y => strLess y x) ha
  have htk : s.take t.length = t := by rw [hs]; simp
  have hdr : s.drop t.length = d := by rw [hs]; simp
  split
  · exact h
  · rename_i hne
    unfold Sorted at *
    rw [htk, hdr]
    rw [hs, List.pairwise_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.pairwise_append]
    refine ⟨h1, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, h2⟩
      cases hd : d with
      | nil => simp
      | cons y ys =>
        have hy : strLess y x = false := by
          have hne' : s.dropWhile (fun y => strLess y x) ≠ [] := by rw [hd', hd]; simp
          have := List.head_dropWhile_not (fun y => strLess y x) hne'
          simpa [hd', hd] using this
        have hyx : y ≠ x := by
          intro hyx
          apply hne
          rw [hs, List.getElem?_append_right (Nat.le_refl _)]
          simp [hd, hyx]
        have hxy : strLess x y = true := strLess_total hy hyx
        rw [hd] at h2
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · subst hz; exact hxy
        · exact strLess_trans hxy ((List.pairwise_cons.mp h2).1 z hz)
    · intro a ha b hb
      rcases List.mem_cons.mp hb with hb | hb
      · rw [hb]; exact hall a ha
      · exact h3 a ha b hb

theorem mem_setAdd (s : SSet) (x y : Str) : y ∈ setAdd s x ↔ y = x ∨ y ∈ s := by
  unfold setAdd
  simp only
  split
  · rename_i h
    constructor
    · exact Or.inr
    · rintro (h' | h')
      · subst h'; exact List.mem_of_getElem? h
      · exact h'
  · constructor
    · intro h
      rw [List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact Or.inr (List.mem_of_mem_take h)
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_drop h)
    · rintro (h | h)
      · subst h; simp
      · conv at h => rw [← List.take_append_drop (s.takeWhile (fun y => strLess y x)).length s]
        rw [List.mem_append] at h
        rw [List.mem_append, List.mem_cons]
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem setOf_sorted_aux (l : List Str) : ∀ s : SSet, Sorted s → Sorted (l.foldl setAdd s) := by
  induction l with
  | nil => intro s h; exact h
  | cons x xs ih => intro s h; exact ih _ (setAdd_sorted s x h)

theorem setOf_nodup (l : List Str) : (setOf l).Nodup := by
  have h : Sorted (setOf l) := setOf_sorted_aux l [] List.Pairwise.nil
  unfold Sorted at h
  refine h.imp ?_
  intro a b hab heq
  subst heq
  rw [strLess_irrefl] at hab
  cases hab

/-- In a list without duplicates, the position `pos` finds is the one holding the name. -/
theorem pos_of_getElem? {S : State} {k : Nat} {n : Str} (hnd : S.cfg.server.Nodup)
    (hk : S.cfg.server[k]? = some n) : S.pos n = k := by
  unfold State.pos
  have hlt : k < S.cfg.server.length := (List.getElem?_eq_some_iff.mp hk).1
  have hkn : S.cfg.server[k] = n := (List.getElem?_eq_some_iff.mp hk).2
  have : S.cfg.server.idxOf? n = some k := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hlt, hkn, ?_⟩
    intro j hj hjn
    have := (hnd.getElem_inj (hi := Nat.lt_trans hj hlt) (hj := hlt)).mp (hjn.trans hkn.symm)
    omega
  rw [this]

theorem idx_of_getElem? {S : State} {k : Nat} {n : Str} (hnd : S.cfg.server.Nodup)
    (hk : S.cfg.server[k]? = some n) : S.idx n = .ok k := by
  unfold State.idx
  rw [pos_of_getElem? hnd hk]
  rfl

/-! ## experiment -/

/-! ## Fields of reports

The report builders' `has` sets are `|||`s of `1 <<< j`; their bits are read with `Nat.testBit`
(`Nat.lor` is not exposed, so a literal value would not reduce). -/

theorem testBit_shl (j i : Nat) : (1 <<< j).testBit i = decide (j = i) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem testBit_fE (i : Nat) : fE.testBit i = decide (0 = i) := testBit_shl 0 i
theorem testBit_fNode (i : Nat) : fNode.testBit i = decide (1 = i) := testBit_shl 1 i
theorem testBit_fTerm (i : Nat) : fTerm.testBit i = decide (2 = i) := testBit_shl 2 i
theorem testBit_fVoteTerm (i : Nat) : fVoteTerm.testBit i = decide (3 = i) := testBit_shl 3 i
theorem testBit_fVoteFor (i : Nat) : fVoteFor.testBit i = decide (4 = i) := testBit_shl 4 i
theorem testBit_fLastIndex (i : Nat) : fLastIndex.testBit i = decide (5 = i) := testBit_shl 5 i
theorem testBit_fLastTerm (i : Nat) : fLastTerm.testBit i = decide (6 = i) := testBit_shl 6 i
theorem testBit_fSnapIndex (i : Nat) : fSnapIndex.testBit i = decide (7 = i) := testBit_shl 7 i
theorem testBit_fSnapTerm (i : Nat) : fSnapTerm.testBit i = decide (8 = i) := testBit_shl 8 i
theorem testBit_fFirstIndex (i : Nat) : fFirstIndex.testBit i = decide (9 = i) := testBit_shl 9 i
theorem testBit_fKey (i : Nat) : fKey.testBit i = decide (10 = i) := testBit_shl 10 i
theorem testBit_fValue (i : Nat) : fValue.testBit i = decide (11 = i) := testBit_shl 11 i
theorem testBit_fFirst (i : Nat) : fFirst.testBit i = decide (12 = i) := testBit_shl 12 i
theorem testBit_fEntries (i : Nat) : fEntries.testBit i = decide (13 = i) := testBit_shl 13 i
theorem testBit_fFrom (i : Nat) : fFrom.testBit i = decide (14 = i) := testBit_shl 14 i
theorem testBit_fTo (i : Nat) : fTo.testBit i = decide (15 = i) := testBit_shl 15 i
theorem testBit_fRole (i : Nat) : fRole.testBit i = decide (16 = i) := testBit_shl 16 i
theorem testBit_fKind (i : Nat) : fKind.testBit i = decide (17 = i) := testBit_shl 17 i
theorem testBit_fPeer (i : Nat) : fPeer.testBit i = decide (18 = i) := testBit_shl 18 i
theorem testBit_fSrc (i : Nat) : fSrc.testBit i = decide (19 = i) := testBit_shl 19 i
theorem testBit_fReq (i : Nat) : fReq.testBit i = decide (20 = i) := testBit_shl 20 i
theorem testBit_fResp (i : Nat) : fResp.testBit i = decide (21 = i) := testBit_shl 21 i
theorem testBit_fCommit (i : Nat) : fCommit.testBit i = decide (22 = i) := testBit_shl 22 i
theorem testBit_fIndex (i : Nat) : fIndex.testBit i = decide (23 = i) := testBit_shl 23 i
theorem testBit_fEntry (i : Nat) : fEntry.testBit i = decide (24 = i) := testBit_shl 24 i
theorem testBit_qTerm (i : Nat) : qTerm.testBit i = decide (0 = i) := testBit_shl 0 i
theorem testBit_qLastLogIndex (i : Nat) : qLastLogIndex.testBit i = decide (1 = i) := testBit_shl 1 i
theorem testBit_qLastLogTerm (i : Nat) : qLastLogTerm.testBit i = decide (2 = i) := testBit_shl 2 i
theorem testBit_qPrevLogIndex (i : Nat) : qPrevLogIndex.testBit i = decide (3 = i) := testBit_shl 3 i
theorem testBit_qPrevLogTerm (i : Nat) : qPrevLogTerm.testBit i = decide (4 = i) := testBit_shl 4 i
theorem testBit_qEntries (i : Nat) : qEntries.testBit i = decide (5 = i) := testBit_shl 5 i
theorem testBit_qCommit (i : Nat) : qCommit.testBit i = decide (6 = i) := testBit_shl 6 i
theorem testBit_qIndex (i : Nat) : qIndex.testBit i = decide (7 = i) := testBit_shl 7 i
theorem testBit_qLastTerm (i : Nat) : qLastTerm.testBit i = decide (8 = i) := testBit_shl 8 i
theorem testBit_rGranted (i : Nat) : rGranted.testBit i = decide (0 = i) := testBit_shl 0 i
theorem testBit_rSuccess (i : Nat) : rSuccess.testBit i = decide (1 = i) := testBit_shl 1 i
theorem testBit_rTerm (i : Nat) : rTerm.testBit i = decide (2 = i) := testBit_shl 2 i

/-- The simp set of the bits. -/
theorem ne_zero_of_testBit {x j : Nat} (h : x.testBit j = true) : x &&& (1 <<< j) ≠ 0 := by
  intro h0
  have : (x &&& (1 <<< j)).testBit j = true := by
    rw [Nat.testBit_and, h, testBit_shl]
    simp
  rw [h0, Nat.zero_testBit] at this
  cases this

theorem Event.need_bit (ev : Event) (j : Nat) (h : ev.has.testBit j = true) (hb : ev.bad = 0) :
    ev.need (1 <<< j) = .ok () := by
  unfold Event.need
  have h1 := ne_zero_of_testBit h
  simp only [h1, hb, Nat.zero_and, ↓reduceIte, ne_eq, not_true_eq_false]
  rfl

theorem Req.need_bit (r : Req) (j : Nat) (h : r.has.testBit j = true) (hb : r.bad = 0) :
    r.need (1 <<< j) = .ok () := by
  unfold Req.need
  have h1 := ne_zero_of_testBit h
  simp only [h1, hb, Nat.zero_and, ↓reduceIte, ne_eq, not_true_eq_false]
  rfl

theorem Resp.need_bit (r : Resp) (j : Nat) (h : r.has.testBit j = true) (hb : r.bad = 0) :
    r.need (1 <<< j) = .ok () := by
  unfold Resp.need
  have h1 := ne_zero_of_testBit h
  simp only [h1, hb, Nat.zero_and, ↓reduceIte, ne_eq, not_true_eq_false]
  rfl

/-! ### The accessors on a report with the field -/

section accessors
variable (ev : Event) (hb : ev.bad = 0)
include hb

theorem Event.e_of (h : ev.has.testBit 0 = true) : ev.e_ = .ok ev.e := by
  unfold Event.e_; rw [show fE = 1 <<< 0 from rfl, Event.need_bit ev 0 h hb]; rfl
theorem Event.node_of (h : ev.has.testBit 1 = true) : ev.node_ = .ok ev.node := by
  unfold Event.node_; rw [show fNode = 1 <<< 1 from rfl, Event.need_bit ev 1 h hb]; rfl
theorem Event.kind_of (h : ev.has.testBit 17 = true) : ev.kind_ = .ok ev.kind := by
  unfold Event.kind_; rw [show fKind = 1 <<< 17 from rfl, Event.need_bit ev 17 h hb]; rfl
theorem Event.peer_of (h : ev.has.testBit 18 = true) : ev.peer_ = .ok ev.peer := by
  unfold Event.peer_; rw [show fPeer = 1 <<< 18 from rfl, Event.need_bit ev 18 h hb]; rfl
theorem Event.src_of (h : ev.has.testBit 19 = true) : ev.src_ = .ok ev.src := by
  unfold Event.src_; rw [show fSrc = 1 <<< 19 from rfl, Event.need_bit ev 19 h hb]; rfl
theorem Event.req_of (h : ev.has.testBit 20 = true) : ev.req_ = .ok ev.req := by
  unfold Event.req_; rw [show fReq = 1 <<< 20 from rfl, Event.need_bit ev 20 h hb]; rfl
theorem Event.resp_of (h : ev.has.testBit 21 = true) : ev.resp_ = .ok ev.resp := by
  unfold Event.resp_; rw [show fResp = 1 <<< 21 from rfl, Event.need_bit ev 21 h hb]; rfl
theorem Event.commit_of (h : ev.has.testBit 22 = true) : ev.commit_ = .ok ev.commit := by
  unfold Event.commit_; rw [show fCommit = 1 <<< 22 from rfl, Event.need_bit ev 22 h hb]; rfl
theorem Event.index_of (h : ev.has.testBit 23 = true) : ev.index_ = .ok ev.index := by
  unfold Event.index_; rw [show fIndex = 1 <<< 23 from rfl, Event.need_bit ev 23 h hb]; rfl
theorem Event.entry_of (h : ev.has.testBit 24 = true) : ev.entry_ = .ok ev.entry := by
  unfold Event.entry_; rw [show fEntry = 1 <<< 24 from rfl, Event.need_bit ev 24 h hb]; rfl

end accessors

section raccessors
variable (r : Req) (hb : r.bad = 0)
include hb

theorem Req.term_of (h : r.has.testBit 0 = true) : r.term_ = .ok r.term := by
  unfold Req.term_; rw [show qTerm = 1 <<< 0 from rfl, Req.need_bit r 0 h hb]; rfl
theorem Req.lastLogIndex_of (h : r.has.testBit 1 = true) : r.lastLogIndex_ = .ok r.lastLogIndex := by
  unfold Req.lastLogIndex_; rw [show qLastLogIndex = 1 <<< 1 from rfl, Req.need_bit r 1 h hb]; rfl
theorem Req.lastLogTerm_of (h : r.has.testBit 2 = true) : r.lastLogTerm_ = .ok r.lastLogTerm := by
  unfold Req.lastLogTerm_; rw [show qLastLogTerm = 1 <<< 2 from rfl, Req.need_bit r 2 h hb]; rfl
theorem Req.prevLogIndex_of (h : r.has.testBit 3 = true) : r.prevLogIndex_ = .ok r.prevLogIndex := by
  unfold Req.prevLogIndex_; rw [show qPrevLogIndex = 1 <<< 3 from rfl, Req.need_bit r 3 h hb]; rfl
theorem Req.prevLogTerm_of (h : r.has.testBit 4 = true) : r.prevLogTerm_ = .ok r.prevLogTerm := by
  unfold Req.prevLogTerm_; rw [show qPrevLogTerm = 1 <<< 4 from rfl, Req.need_bit r 4 h hb]; rfl
theorem Req.entries_of (h : r.has.testBit 5 = true) : r.entries_ = .ok r.entries := by
  unfold Req.entries_; rw [show qEntries = 1 <<< 5 from rfl, Req.need_bit r 5 h hb]; rfl
theorem Req.commit_of (h : r.has.testBit 6 = true) : r.commit_ = .ok r.commit := by
  unfold Req.commit_; rw [show qCommit = 1 <<< 6 from rfl, Req.need_bit r 6 h hb]; rfl

end raccessors

section paccessors
variable (r : Resp) (hb : r.bad = 0)
include hb

theorem Resp.granted_of (h : r.has.testBit 0 = true) : r.granted_ = .ok r.granted := by
  unfold Resp.granted_; rw [show rGranted = 1 <<< 0 from rfl, Resp.need_bit r 0 h hb]; rfl
theorem Resp.success_of (h : r.has.testBit 1 = true) : r.success_ = .ok r.success := by
  unfold Resp.success_; rw [show rSuccess = 1 <<< 1 from rfl, Resp.need_bit r 1 h hb]; rfl
theorem Resp.term_of (h : r.has.testBit 2 = true) : r.term_ = .ok r.term := by
  unfold Resp.term_; rw [show rTerm = 1 <<< 2 from rfl, Resp.need_bit r 2 h hb]; rfl

end paccessors

/-- Closes `x.has.testBit j = true` for a report (or request, response) built by `Sim/Defs.lean`'s
builders. -/
macro "bits" : tactic => `(tactic| (simp only [atNode, evSend, evFail, evReturn, evRecv, evReply, evReplyTN,
  evApply, evRole, evStableSetU, evStableSetS, evLogStore, evLogDelete, aeReqOf, rvReqOf, aeRespOf,
  rvRespOf, Nat.testBit_or, testBit_fE, testBit_fNode, testBit_fTerm, testBit_fKey, testBit_fValue,
  testBit_fFirst, testBit_fEntries, testBit_fFrom, testBit_fTo, testBit_fRole, testBit_fKind,
  testBit_fPeer, testBit_fSrc, testBit_fReq, testBit_fResp, testBit_fCommit, testBit_fIndex,
  testBit_fEntry, testBit_qTerm, testBit_qLastLogIndex, testBit_qLastLogTerm, testBit_qPrevLogIndex,
  testBit_qPrevLogTerm, testBit_qEntries, testBit_qCommit, testBit_rGranted, testBit_rSuccess,
  testBit_rTerm] <;> decide))

/-! ## `filterM` -/

theorem filterM_ok_aux {α : Type} (f : α → EvalM Bool) :
    ∀ (xs acc : List α), (∀ x ∈ xs, ∃ b, f x = .ok b) →
      ∃ r, xs.foldlM (fun out x => do if (← f x) then pure (out ++ [x]) else pure out) acc = .ok r := by
  intro xs
  induction xs with
  | nil => intro acc _; exact ⟨acc, rfl⟩
  | cons x xs ih =>
    intro acc h
    obtain ⟨b, hb⟩ := h x (List.mem_cons_self ..)
    rw [List.foldlM_cons, hb]
    cases b with
    | true => exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))
    | false => exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem filterM_ok {α : Type} (xs : List α) (f : α → EvalM Bool) (h : ∀ x ∈ xs, ∃ b, f x = .ok b) :
    ∃ r, filterM xs f = .ok r :=
  filterM_ok_aux f xs [] h

theorem filterM_mem_aux {α : Type} (f : α → EvalM Bool) (y : α) :
    ∀ (xs acc g : List α),
      xs.foldlM (fun out x => do if (← f x) then pure (out ++ [x]) else pure out) acc = .ok g →
      y ∈ g → y ∈ acc ∨ (y ∈ xs ∧ f y = .ok true) := by
  intro xs
  induction xs with
  | nil =>
    intro acc g h hy
    simp only [List.foldlM_nil, pure, Except.pure] at h
    cases h
    exact Or.inl hy
  | cons x xs ih =>
    intro acc g h hy
    rw [List.foldlM_cons] at h
    cases hfx : f x with
    | error e => rw [hfx] at h; cases h
    | ok b =>
      rw [hfx] at h
      cases b with
      | true =>
        rcases ih _ _ h hy with h1 | ⟨h1, h2⟩
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact Or.inl h2
          · rw [List.mem_singleton] at h2
            subst h2
            exact Or.inr ⟨List.mem_cons_self .., hfx⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      | false =>
        rcases ih _ _ h hy with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem filterM_mem {α : Type} {xs g : List α} {f : α → EvalM Bool} (h : filterM xs f = .ok g) {y : α}
    (hy : y ∈ g) : y ∈ xs ∧ f y = .ok true := by
  rcases filterM_mem_aux f y xs [] g h hy with h1 | h1
  · cases h1
  · exact h1

/-! ## Positions -/

theorem idx_ok_of_mem {S : State} {n : Str} (h : n ∈ S.cfg.server) : ∃ k, S.idx n = .ok k := by
  unfold State.idx State.pos
  have hs : (S.cfg.server.idxOf? n).isSome := List.isSome_idxOf?.mpr h
  cases hk : S.cfg.server.idxOf? n with
  | none => rw [hk] at hs; cases hs
  | some k =>
    refine ⟨k, ?_⟩
    simp only
    rw [if_neg (by omega)]
    rfl

theorem posN_of_idx {S : State} {n : Str} {k : Nat} (h : S.idx n = .ok k) : posN S n = k := by
  unfold State.idx at h
  unfold posN
  simp only at h
  split at h
  · cases h
  · cases h; rfl

/-! ## GC under `Sim` -/

/-- The names `isGarbage` looks up in a fact are servers, and its type is one of the seven. -/
def Named (cfg : Config) (m : Fact) : Prop :=
  (m.type = go!"append" ∧ m.dst ∈ cfg.server) ∨ m.type = go!"vote" ∨
  (m.type = go!"grant" ∧ m.dst ∈ cfg.server) ∨ (m.type = go!"prevote" ∧ m.src ∈ cfg.server) ∨
  (m.type = go!"pregrant" ∧ m.dst ∈ cfg.server) ∨ m.type = go!"timeoutnow" ∨
  (m.type = go!"ack" ∧ m.dst ∈ cfg.server)

theorem isGarbage_ok (S : State) (m : Fact) (h : Named S.cfg m) : ∃ b, S.isGarbage m = .ok b := by
  unfold State.isGarbage
  rcases h with ⟨ht, hd⟩ | ht | ⟨ht, hd⟩ | ⟨ht, hd⟩ | ⟨ht, hd⟩ | ht | ⟨ht, hd⟩
  · obtain ⟨k, hk⟩ := idx_ok_of_mem hd
    simp +decide only [ht, hk, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  · simp +decide only [ht, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    exact ⟨_, rfl⟩
  · obtain ⟨k, hk⟩ := idx_ok_of_mem hd
    simp +decide only [ht, hk, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  · obtain ⟨k, hk⟩ := idx_ok_of_mem hd
    simp +decide only [ht, hk, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  · obtain ⟨k, hk⟩ := idx_ok_of_mem hd
    simp +decide only [ht, hk, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  · simp +decide only [ht, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    exact ⟨_, rfl⟩
  · obtain ⟨k, hk⟩ := idx_ok_of_mem hd
    simp +decide only [ht, hk, bind, Except.bind, pure, Except.pure, ↓reduceIte]
    repeat' split
    all_goals exact ⟨_, rfl⟩

theorem garbage_ok (S : State) (h : ∀ m ∈ S.msgs, Named S.cfg m) : ∃ g, S.garbage = .ok g :=
  filterM_ok S.msgs S.isGarbage (fun m hm => isGarbage_ok S m (h m hm))

/-- The state `GC` makes, for the garbage `g`. -/
def gcState (S : State) (g : List Fact) : State :=
  { S with
    ledLog := S.ledLog.filter (fun p => !intsHas S.staleLed p.1)
    msgs := factsMinus S.msgs g
    done := S.done.map (fun d => d.filter (fun p => factsHas (factsMinus S.msgs g) p.m)) }

theorem gc_eq {S : State} {g : List Fact} (hg : S.garbage = .ok g) : S.gc = .ok (gcState S g) := by
  unfold State.gc
  rw [hg]
  rfl

theorem gcDue_eq {S : State} {g : List Fact} (hg : S.garbage = .ok g) :
    S.gcDue = .ok (decide (g.length ≥ gcBatch) || S.staleLed.length != 0) := by
  unfold State.gcDue HraftCheck.orM
  rw [hg]
  simp only [bind, Except.bind, pure, Except.pure]
  cases decide (g.length ≥ gcBatch) <;> rfl

/-- A due `GC` removes a fact or a leader log. -/
theorem gc_measure {S : State} {g : List Fact} (hg : S.garbage = .ok g)
    (hdue : (decide (g.length ≥ gcBatch) || S.staleLed.length != 0) = true) :
    (gcState S g).msgs.length + (gcState S g).ledLog.length < S.msgs.length + S.ledLog.length := by
  show (factsMinus S.msgs g).length + (S.ledLog.filter (fun p => !intsHas S.staleLed p.1)).length < _
  have hm : (factsMinus S.msgs g).length ≤ S.msgs.length := List.length_filter_le _ _
  have hl : (S.ledLog.filter (fun p => !intsHas S.staleLed p.1)).length ≤ S.ledLog.length :=
    List.length_filter_le _ _
  rcases Bool.or_eq_true_iff.mp hdue with h | h
  · have hlen : g.length ≥ gcBatch := of_decide_eq_true h
    have hne : g ≠ [] := by
      intro h0; rw [h0] at hlen; unfold gcBatch at hlen; simp at hlen
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil g hne
    have hy' := (filterM_mem hg hy).1
    have : (factsMinus S.msgs g).length < S.msgs.length := by
      unfold factsMinus
      rw [List.length_filter_lt_length_iff_exists]
      refine ⟨y, hy', ?_⟩
      simp [(factsHas_iff g y).mpr hy]
    omega
  · have hne : S.staleLed ≠ [] := by
      intro h0; rw [h0] at h; simp at h
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    unfold State.staleLed at ht
    obtain ⟨p, hp, hpt⟩ := List.mem_filterMap.mp ht
    have hpt' : p.1 = t := by
      split at hpt
      · cases hpt; rfl
      · cases hpt
    have : (S.ledLog.filter (fun p => !intsHas S.staleLed p.1)).length < S.ledLog.length := by
      rw [List.length_filter_lt_length_iff_exists]
      refine ⟨p, hp, ?_⟩
      unfold intsHas
      simp only [Bool.not_eq_true']
      intro hf
      rw [List.any_eq_false] at hf
      exact hf t ht (by simp [hpt'])
    omega

/-- `GC` steps from `S` to `S'`. -/
inductive GcStar : State → State → Prop
  | refl (S : State) : GcStar S S
  | step (S S₁ S₂ : State) : S.gc = .ok S₁ → GcStar S₁ S₂ → GcStar S S₂

theorem named_gc {S S' : State} (hn : ∀ m ∈ S.msgs, Named S.cfg m) (h : S.gc = .ok S') :
    ∀ m ∈ S'.msgs, Named S'.cfg m := by
  intro m hm
  have hc : S'.cfg = S.cfg := (gc_keeps S S' h).2.2.2.2.2.2.2.2.2.2
  rw [hc]
  exact hn m (gc_msgs_sub S S' h hm)

/-- `gcLoop` with enough fuel, from a state whose facts are `Named` and with no violation, ends
without a verdict, where no `GC` is due. -/
theorem gcLoop_ok_of : ∀ (fuel : Nat) (S : State), S.msgs.length + S.ledLog.length < fuel →
    (∀ m ∈ S.msgs, Named S.cfg m) → violated S = [] →
    ∃ S₁, gcLoop fuel S = .ok (S₁, none) ∧ GcStar S S₁ ∧ S₁.gcDue = .ok false := by
  intro fuel
  induction fuel with
  | zero => intro S h; omega
  | succ fuel ih =>
    intro S hlt hn hv
    obtain ⟨g, hg⟩ := garbage_ok S hn
    have hdue := gcDue_eq hg
    cases hb : (decide (g.length ≥ gcBatch) || S.staleLed.length != 0) with
    | false =>
      refine ⟨S, ?_, GcStar.refl S, by rw [hdue, hb]⟩
      unfold gcLoop
      rw [hdue, hb]
      rfl
    | true =>
      have hgc := gc_eq hg
      have hmeas := gc_measure hg hb
      have hv' : violated (gcState S g) = [] := (violated_gc S _ hgc).trans hv
      obtain ⟨S₁, h1, h2, h3⟩ := ih (gcState S g) (by omega) (named_gc hn hgc) hv'
      refine ⟨S₁, ?_, GcStar.step _ _ _ hgc h2, h3⟩
      unfold gcLoop
      rw [hdue, hb]
      simp only [bind, Except.bind, pure, Except.pure, Bool.not_true]
      rw [hgc]
      simp only [hv', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact h1

/-! ## `Except` -/

theorem ebind_ok {α β : Type} {x : EvalM α} {f : α → EvalM β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-! ## What `isGarbage` says of a fact it removes -/

theorem garbage_true {S : State} {g : List Fact} {m : Fact} (hg : S.garbage = .ok g)
    (hm : m ∈ S.msgs) (hm' : m ∉ (gcState S g).msgs) : S.isGarbage m = .ok true := by
  have : m ∈ g := by
    by_cases h : m ∈ g
    · exact h
    · exact absurd ((mem_factsMinus S.msgs g m).mpr ⟨hm, h⟩) hm'
  exact (filterM_mem hg this).2

theorem isGarbage_vote {S : State} {m : Fact} (ht : m.type = go!"vote") (h : S.isGarbage m = .ok true) :
    S.over m.term = true := by
  unfold State.isGarbage at h
  simp +decide only [ht, bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
  injection h

theorem isGarbage_grant {S : State} {m : Fact} (ht : m.type = go!"grant") (h : S.isGarbage m = .ok true) :
    S.currentTerm[posN S m.dst]! > m.term := by
  unfold State.isGarbage at h
  simp +decide only [ht, ↓reduceIte] at h
  obtain ⟨k, hk, h2⟩ := ebind_ok h
  rw [posN_of_idx hk]
  injection h2 with h2
  exact of_decide_eq_true h2

theorem isGarbage_pregrant {S : State} {m : Fact} (ht : m.type = go!"pregrant")
    (h : S.isGarbage m = .ok true) : S.currentTerm[posN S m.dst]! ≥ m.term := by
  unfold State.isGarbage at h
  simp +decide only [ht, ↓reduceIte] at h
  obtain ⟨k, hk, h2⟩ := ebind_ok h
  rw [posN_of_idx hk]
  injection h2 with h2
  exact of_decide_eq_true h2

/-- (helper hn: moved here from `Sim/Commit.lean`, for `tokOk_gc`.) -/
theorem isGarbage_prevote_true {S : State} {m : Fact} (ht : m.type = go!"prevote")
    (h : S.isGarbage m = .ok true) : S.currentTerm[posN S m.src]! ≥ m.term := by
  unfold State.isGarbage at h
  simp +decide only [ht, ↓reduceIte] at h
  obtain ⟨k, hk, h2⟩ := ebind_ok h
  rw [posN_of_idx hk]
  injection h2 with h2
  exact of_decide_eq_true h2

/-- An ack fact (src, dst, term) with an index. -/
def SameAck (m a : Fact) : Prop :=
  a.type = go!"ack" ∧ a.src = m.src ∧ a.dst = m.dst ∧ a.term = m.term

theorem isGarbage_ack {S : State} {m : Fact} (ht : m.type = go!"ack") (h : S.isGarbage m = .ok true) :
    (S.commitIndex[posN S m.dst]! ≥ m.index ∧
      ∀ l ∈ S.leaders, l.server = m.dst → l.term ≥ m.term → S.over l.term = true) ∨
    ∃ a ∈ S.msgs, SameAck m a ∧ a.index > m.index := by
  unfold State.isGarbage at h
  simp +decide only [ht, ↓reduceIte] at h
  obtain ⟨k, hk, h2⟩ := ebind_ok h
  rw [posN_of_idx hk]
  have hany : (S.msgs.any (fun a => a.type == go!"ack" && a.src == m.src && a.dst == m.dst &&
      a.term == m.term && decide (a.index > m.index))) = true →
      ∃ a ∈ S.msgs, SameAck m a ∧ a.index > m.index := by
    intro ha
    rw [List.any_eq_true] at ha
    obtain ⟨a, ha, he⟩ := ha
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    exact ⟨a, ha, ⟨he.1.1.1.1, he.1.1.1.2, he.1.1.2, he.1.2⟩, he.2⟩
  split at h2
  · rename_i hc
    split at h2
    · rename_i hl
      left
      refine ⟨hc, ?_⟩
      intro l hl' hs hterm
      rw [List.all_eq_true] at hl
      have := hl l hl'
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
        decide_eq_false_iff_not, Bool.not_eq_false'] at this
      rcases this with (h3 | h3) | h3
      · exact absurd hs h3
      · exact absurd hterm h3
      · exact h3
    · injection h2 with h2
      exact Or.inr (hany h2)
  · injection h2 with h2
    exact Or.inr (hany h2)

theorem exists_max {α : Type} (P : α → Prop) (f : α → Int) :
    ∀ (l : List α) (a : α), a ∈ l → P a →
      ∃ b ∈ l, P b ∧ f a ≤ f b ∧ ∀ c ∈ l, P c → f c ≤ f b := by
  intro l
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    intro a ha hPa
    by_cases hex : ∃ c ∈ xs, P c
    · obtain ⟨c, hc, hPc⟩ := hex
      obtain ⟨b', hb', hPb', -, hmax⟩ := ih c hc hPc
      by_cases hx : P x ∧ f x > f b'
      · refine ⟨x, List.mem_cons_self .., hx.1, ?_, ?_⟩
        · rcases List.mem_cons.mp ha with h | h
          · rw [h]; exact Int.le_refl _
          · have := hmax a h hPa; omega
        · intro d hd hPd
          rcases List.mem_cons.mp hd with h | h
          · rw [h]; exact Int.le_refl _
          · have := hmax d h hPd; omega
      · refine ⟨b', List.mem_cons_of_mem _ hb', hPb', ?_, ?_⟩
        · rcases List.mem_cons.mp ha with h | h
          · subst h
            by_cases hfx : f a > f b'
            · exact absurd ⟨hPa, hfx⟩ hx
            · omega
          · exact hmax a h hPa
        · intro d hd hPd
          rcases List.mem_cons.mp hd with h | h
          · subst h
            by_cases hfx : f d > f b'
            · exact absurd ⟨hPd, hfx⟩ hx
            · omega
          · exact hmax d h hPd
    · have hax : a = x := by
        rcases List.mem_cons.mp ha with h | h
        · exact h
        · exact absurd ⟨a, h, hPa⟩ hex
      subst hax
      refine ⟨a, List.mem_cons_self .., hPa, Int.le_refl _, ?_⟩
      intro d hd hPd
      rcases List.mem_cons.mp hd with h | h
      · rw [h]; exact Int.le_refl _
      · exact absurd ⟨d, h, hPd⟩ hex

/-! ## The tokens survive `GC` -/

/-! ## What `Sim` gives -/


/-- **`OwnOk` after a step of node `i`** (at position `k`) that sets its own TimeoutNow state to its new
view's (`xfer`, `tnIn`), leaving every other node's. (Helper sg.) -/
theorem OwnOk.set {S S' : State} {σ : PState} {V : SID → NodeV} {i : SID} {k : Nat} {v' : NodeV}
    (h : OwnOk S σ V) (hnd : S.cfg.server.Nodup) (hcfg : S'.cfg = S.cfg) (hk : S.cfg.server[k]? = some (nameOf i))
    (htr : ∀ k', k' ≠ k → S'.transfer[k']? = S.transfer[k']?)
    (htn : ∀ n, n ≠ nameOf i → (n ∈ S'.tn ↔ n ∈ S.tn))
    (hx : S'.transfer[k]? = some v'.xfer) (ht : nameOf i ∈ S'.tn ↔ v'.tnIn = true) :
    OwnOk S' σ (upd V i v') := by
  intro j hj k' hk'
  rw [hcfg] at hk'
  by_cases hji : j = i
  · subst hji
    have : k' = k := by
      have := (idx_of_getElem? hnd hk').symm.trans (idx_of_getElem? hnd hk)
      exact Except.ok.inj this
    subst this
    have e : upd V j v' j = v' := by unfold upd; simp
    rw [e]
    exact ⟨hx, ht⟩
  · have hkk : k' ≠ k := by
      intro e; subst e; rw [hk] at hk'; exact hji (nameOf_inj (Option.some.inj hk')).symm
    have e : upd V i v' j = V j := by unfold upd; simp [hji]
    rw [e, htr k' hkk, htn _ (fun e => hji (nameOf_inj e))]
    exact h j hj k' hk'

/-- Membership in `setRemove`. (Helper sg.) -/
theorem mem_setRemove_iff (s : SSet) (x y : Str) : y ∈ setRemove s x ↔ y ∈ s ∧ y ≠ x := by
  unfold setRemove
  split
  · rename_i h
    constructor
    · intro hy; refine ⟨hy, ?_⟩; rintro rfl
      simp [SSet.has] at h; exact h hy
    · exact fun h => h.1
  · simp [List.mem_filter]

/-- Another name's membership, kept by `setAdd`/`setRemove` of `x`. -/
theorem mem_setAdd_ne (s : SSet) (x y : Str) (h : y ≠ x) : y ∈ setAdd s x ↔ y ∈ s := by
  rw [mem_setAdd]; simp [h]

theorem mem_setRemove_ne (s : SSet) (x y : Str) (h : y ≠ x) : y ∈ setRemove s x ↔ y ∈ s := by
  rw [mem_setRemove_iff]; simp [h]

/-- `setBool` at a position of the list, and elsewhere. -/
theorem setBool_get_self (l : List Bool) (k : Nat) (v : Bool) (hk : k < l.length) :
    (setBool l k v)[k]? = some v := by
  unfold setBool setAt
  rw [if_neg (by omega)]
  simp [hk]

theorem setBool_get_ne (l : List Bool) (k k' : Nat) (v : Bool) (h : k' ≠ k) :
    (setBool l k v)[k']? = l[k']? := by
  unfold setBool setAt
  simp only [Int.natCast_nonneg, Int.not_lt.mpr, ↓reduceIte, Int.toNat_natCast]
  simp [List.getElem?_set, Ne.symm h]

theorem server_nodup {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V) :
    S.cfg.server.Nodup := by
  rw [hS.cfg.1, hS.cfg.2.1]
  exact setOf_nodup _

theorem idx_node {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} {k : Nat} (hk : S.cfg.server[k]? = some (nameOf i)) : S.idx (nameOf i) = .ok k :=
  idx_of_getElem? (server_nodup hS) hk

theorem mem_server {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) : nameOf i ∈ S.cfg.server := by
  obtain ⟨k, hk⟩ := hS.nodes i hi
  exact List.mem_of_getElem? hk.1

theorem electionSafety_of_sim {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV}
    (hS : Sim cfg S σ V) : S.electionSafety = true := by
  unfold State.electionSafety
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨ℓ, T, rfl, hT⟩ := hS.leaders a ha
  obtain ⟨ℓ', T', rfl, hT'⟩ := hS.leaders b hb
  by_cases hTT : T = T'
  · subst hTT
    obtain rfl : ℓ = ℓ' := Option.some.inj (hT.symm.trans hT')
    simp
  · have : ((T : Int) == (T' : Int)) = false := by simp; omega
    simp [this]

theorem oneVotePerTerm_of_sim {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV}
    (hS : Sim cfg S σ V) : S.oneVotePerTerm = true := by
  unfold State.oneVotePerTerm
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨j, c, T, rfl, hv⟩ := hS.votes a ha
  obtain ⟨j', c', T', rfl, hv'⟩ := hS.votes b hb
  by_cases hjj : j = j'
  · subst hjj
    by_cases hTT : T = T'
    · subst hTT
      have hcc : c = c' := by
        rcases hv with ⟨L, x, hv⟩ | ⟨_, hc, hn⟩ <;> rcases hv' with ⟨L', x', hv'⟩ | ⟨_, hc', hn'⟩
        · rw [hv] at hv'; exact (Prod.mk.inj (Option.some.inj hv')).1
        · rw [hn'] at hv; cases hv
        · rw [hn] at hv'; cases hv'
        · rw [← hc, ← hc']
      subst hcc
      simp
    · have : ((T : Int) == (T' : Int)) = false := by simp; omega
      simp [this]
  · have : (nameOf j == nameOf j') = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun h => hjj (nameOf_inj h)
    simp [this]

theorem violated_nil {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V) :
    violated S = [] := by
  unfold violated
  rw [electionSafety_of_sim hS, oneVotePerTerm_of_sim hS]
  simp [hS.viol]

theorem named_of_sim {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) : ∀ m ∈ S.msgs, Named S.cfg m := by
  intro m hm
  have hP' := hP
  unfold PInv at hP'
  obtain ⟨-, hLead, -, -, hVotes, -⟩ := hP'
  unfold IVotes at hVotes
  unfold ILeaders at hLead
  rcases hS.facts m hm with ⟨src, dst, T, prev, pt, ents, lci, rfl, -, hd, -⟩ | ⟨c, T, li, lt, rfl, -⟩ |
      ⟨j, c, T, rfl, L, b, hv⟩ | ⟨j, ℓ, T, k, rfl, hl, -⟩ | ⟨i, j, rfl, -, -⟩ | ⟨c, T, li, lt, rfl, hc⟩ |
      ⟨j, c, T, rfl, -, hc⟩
  · exact Or.inl ⟨rfl, mem_server hS hd⟩
  · exact Or.inr (Or.inl rfl)
  · have hc : c ∈ σ.srvs := by
      obtain ⟨-, -, -, ⟨li, lt, hcand, -⟩, -⟩ := hVotes.1 j T c L b hv
      exact (hVotes.2.2 c T _ hcand).1
    exact Or.inr (Or.inr (Or.inl ⟨rfl, mem_server hS hc⟩))
  · have hl' : ℓ ∈ σ.srvs := (hLead.1 T ℓ hl).1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, mem_server hS hl'⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mem_server hS hc⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mem_server hS hc⟩))))

/-! ## `GC` steps: what they keep -/

theorem gc_keeps_pending {S S' : State} (h : S.gc = .ok S') {m : Fact} {k : Nat} (hm : m ∈ S.msgs)
    (ht : m.type = go!"append") (hk : S.idx m.dst = .ok k) (hp : S.pending[k]! = some m) :
    m ∈ S'.msgs := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    cases h
    by_cases hk' : m ∈ (gcState S g).msgs
    · exact hk'
    · have h1 := garbage_true hg hm hk'
      unfold State.isGarbage at h1
      have heq : m.equal m = true := (Fact.equal_iff m m).mpr rfl
      simp +decide only [ht, ↓reduceIte, hk, hp, heq, bind, Except.bind, pure, Except.pure] at h1
      cases h1

/-! ## `GC` keeps a request with copies in flight (helper se) -/

/-- Filtering a `done` list keeps its count of `m` when it keeps every point at `m`. -/
theorem find?_filter_keep (l : List DoneItem) (q : DoneItem → Bool) (m : Fact)
    (h : ∀ p ∈ l, p.m.equal m = true → q p = true) :
    (l.filter q).find? (fun p => p.m.equal m) = l.find? (fun p => p.m.equal m) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases he : p.m.equal m with
    | true =>
      have hq : q p = true := h p List.mem_cons_self he
      simp [List.filter_cons, hq, List.find?_cons, he]
    | false =>
      cases hq : q p <;> simp [List.filter_cons, hq, List.find?_cons, he, ih']

theorem count_filter_keep (l : List DoneItem) (q : DoneItem → Bool) (m : Fact)
    (h : ∀ p ∈ l, p.m.equal m = true → q p = true) : count (l.filter q) m = count l m := by
  unfold count; rw [find?_filter_keep l q m h]

theorem getElem!_map_list {α β : Type} [Inhabited α] [Inhabited β] (l : List α) (f : α → β) (k : Nat)
    (hd : f default = default) : (l.map f)[k]! = f (l[k]!) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? with
  | none => exact hd.symm
  | some a => rfl

/-- **A `GC` step keeps an append request with copies in flight** (`Count(done[n], m) > 0`) to a node
not past its term (B 599-603), and its count. -/
theorem gc_keeps_counted {S S' : State} (h : S.gc = .ok S') {m : Fact} {k : Nat}
    (ht : m.type = go!"append") (hk : S.idx m.dst = .ok k) (hterm : S.currentTerm[k]! ≤ m.term)
    (hm : m ∈ S.msgs) (hc : 0 < count (S.done[k]!) m) : m ∈ S'.msgs ∧ 0 < count (S'.done[k]!) m := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    cases h
    have hng : S.isGarbage m = .ok false := by
      have hnt : ¬ (S.currentTerm[k]! > m.term) := by omega
      have hnc : ¬ (count (S.done[k]!) m ≤ 0) := by omega
      unfold State.isGarbage
      simp +decide only [ht, ↓reduceIte, hk, bind, Except.bind, pure, Except.pure]
      repeat' split
      all_goals first
        | rfl
        | simp only [decide_eq_false hnt, decide_eq_false hnc, Bool.or_false]
    have hin : m ∈ (gcState S g).msgs := by
      by_cases hk' : m ∈ (gcState S g).msgs
      · exact hk'
      · have h1 := garbage_true hg hm hk'
        rw [hng] at h1; cases h1
    refine ⟨hin, ?_⟩
    show 0 < count ((S.done.map (fun d => d.filter (fun p => factsHas (factsMinus S.msgs g) p.m)))[k]!) m
    rw [getElem!_map_list S.done (fun d => d.filter (fun p => factsHas (factsMinus S.msgs g) p.m)) k rfl,
      count_filter_keep _ _ _ ?_]
    · exact hc
    · intro p _ he
      rw [(Fact.equal_iff _ _).mp he]
      exact (factsHas_iff _ _).mpr hin

/-- **`GC` steps keep an append request with copies in flight** to a node not past its term. -/
theorem gcStar_keeps_counted {S S₁ : State} (h : GcStar S S₁) {m : Fact} {k : Nat}
    (ht : m.type = go!"append") (hk : S.idx m.dst = .ok k) (hterm : S.currentTerm[k]! ≤ m.term)
    (hm : m ∈ S.msgs) (hc : 0 < count (S.done[k]!) m) : m ∈ S₁.msgs := by
  induction h with
  | refl S => exact hm
  | step S S₁ S₂ hgc _ ih =>
    have hfr1 := gc_frame S S₁ hgc
    obtain ⟨h1, h2⟩ := gc_keeps_counted hgc ht hk hterm hm hc
    exact ih (by rw [hfr1]; exact hk) (by rw [hfr1]; exact hterm) h1 h2

/-- `over t`: every term above `t`. -/
theorem over_get {S : State} {t : Int} (h : S.over t = true) {k : Nat} (hk : k < S.currentTerm.length) :
    S.currentTerm[k]! > t := by
  unfold State.over at h
  rw [List.all_eq_true] at h
  have := h _ (List.getElem_mem hk)
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  simpa using this

/-- A recorded leader's name is a server's, with its term. -/
theorem leader_pos {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) {l : LeaderRec} (hl : l ∈ S.leaders) : posN S l.server < S.currentTerm.length := by
  obtain ⟨ℓ, T, rfl, hT⟩ := hS.leaders l hl
  have hP' := hP
  unfold PInv at hP'
  obtain ⟨-, hLead, -⟩ := hP'
  unfold ILeaders at hLead
  have hℓ : ℓ ∈ σ.srvs := (hLead.1 T ℓ hT).1
  obtain ⟨k, hk⟩ := hS.nodes ℓ hℓ
  show posN S (nameOf ℓ) < _
  rw [posN_of_idx (idx_node hS hk.1)]
  exact (List.getElem?_eq_some_iff.mp hk.2.2.1).1

theorem tokOk_gc {cfg : Config} {S S' : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) (h : S.gc = .ok S') (t : Tok) (ht : TokOk S t) : TokOk S' t := by
  have hn := named_of_sim hS hP
  obtain ⟨g, hg⟩ := garbage_ok S hn
  rw [gc_eq hg] at h
  cases h
  have keep : ∀ m ∈ S.msgs, m ∈ (gcState S g).msgs ∨ S.isGarbage m = .ok true := by
    intro m hm
    by_cases hk : m ∈ (gcState S g).msgs
    · exact Or.inl hk
    · exact Or.inr (garbage_true hg hm hk)
  cases t with
  | term n x => exact ht
  | leader n T => exact ht
  | vote j T c => exact ht
  | ready n => exact ht
  | cidx n c => exact ht
  | recd T c => exact ht
  | reci T c => exact ht
  | fact m =>
    unfold TokOk at ht ⊢
    by_cases h1 : m.type = go!"vote"
    · simp only [h1, ↓reduceIte] at ht ⊢
      rcases ht with hm | ho
      · rcases keep m hm with hk | hk
        · exact Or.inl hk
        · have := isGarbage_vote (S := S) h1 hk
          exact Or.inr this
      · exact Or.inr ho
    by_cases h2 : m.type = go!"timeoutnow"
    · simp +decide only [h2, ↓reduceIte] at ht ⊢
      exact gc_keeps_timeoutnow S _ (gc_eq hg) m ht h2
    by_cases h3 : m.type = go!"grant"
    · simp +decide only [h3, ↓reduceIte] at ht ⊢
      rcases ht with hm | ho
      · rcases keep m hm with hk | hk
        · exact Or.inl hk
        · have := isGarbage_grant (S := S) h3 hk
          exact Or.inr this
      · exact Or.inr ho
    by_cases h4 : m.type = go!"pregrant"
    · simp +decide only [h4, ↓reduceIte] at ht ⊢
      rcases ht with hm | ho
      · rcases keep m hm with hk | hk
        · exact Or.inl hk
        · have := isGarbage_pregrant (S := S) h4 hk
          exact Or.inr this
      · exact Or.inr ho
    by_cases h5 : m.type = go!"ack"
    · simp +decide only [h5, ↓reduceIte] at ht ⊢
      obtain ⟨hL, ht⟩ := ht
      refine ⟨hL, ?_⟩
      rcases ht with ⟨a, ha, hat, has, had, hatm, hai⟩ | ho
      · obtain ⟨b, hb, hPb, hab, hmax⟩ := exists_max (SameAck m) (fun x => x.index) S.msgs a ha
          ⟨hat, has, had, hatm⟩
        have hab' : a.index ≤ b.index := hab
        rcases keep b hb with hk | hk
        · exact Or.inl ⟨b, hk, hPb.1, hPb.2.1, hPb.2.2.1, hPb.2.2.2, by omega⟩
        · rcases isGarbage_ack hPb.1 hk with ⟨hc, hl⟩ | ⟨c, hc, hPc, hci⟩
          · right
            rw [hPb.2.2.1] at hc hl
            rw [hPb.2.2.2] at hl
            have hov : S.over m.term = true := hl _ hL rfl (Int.le_refl _)
            have hpos : posN S m.dst < S.currentTerm.length := leader_pos hS hP hL
            have hci : S.commitIndex[posN S m.dst]! ≥ m.index := by omega
            exact ⟨over_get hov hpos, hci, (hS.com.cidxRec _).mono_c hci,
              fun l hl' hs ht' => Or.inl (hl l hl' hs ht')⟩
          · have hPc' : SameAck m c := ⟨hPc.1, hPc.2.1.trans hPb.2.1, hPc.2.2.1.trans hPb.2.2.1,
              hPc.2.2.2.trans hPb.2.2.2⟩
            have : c.index ≤ b.index := hmax c hc hPc'
            omega
      · exact Or.inr ho
    by_cases h6 : m.type = go!"prevote"
    · simp +decide only [h6, ↓reduceIte] at ht ⊢
      rcases ht with hm | ho
      · rcases keep m hm with hk | hk
        · exact Or.inl hk
        · exact Or.inr (isGarbage_prevote_true (S := S) h6 hk)
      · exact Or.inr ho
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at ht

/-! ## `GC` keeps `Sim` (helper se: moved here from `Sim/Defs.lean`, for `gc_keeps_pending`) -/

/-- **`SimC` kept by a `GC` step** (it drops only facts and the leader logs of terms over; helper sd). -/
theorem SimC.gc {S S' : State} {σ : PState} {V : SID → NodeV} (h : SimC S σ V) (hgc : S.gc = .ok S')
    (hpend : ∀ j ∈ σ.srvs, ∀ m, (V j).flight = some m → m ∈ S.msgs → m ∈ S'.msgs) :
    SimC S' σ V := by
  have hfr := gc_frame S S' hgc
  obtain ⟨_, _, hct, _, _, _, hci, hch, _, _, hcfg⟩ := gc_keeps S S' hgc
  have hl' : S'.leaders = S.leaders := (gc_keeps S S' hgc).1
  refine ⟨?_, h.annCut, ?_, by rw [hcfg, hfr]; exact h.confLen, ?_, fun k => by rw [hfr]; exact h.cidxRec k, h.curTerm⟩
  rotate_left 2
  · intro j hj m hm
    obtain ⟨h1, h2, h3⟩ := h.flightOk j hj m hm
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl (hpend j hj m hm h3)
    · exact Or.inr h3
  · intro j hj k hk; rw [hcfg] at hk; rw [hci, hch]; exact h.commitOk j hj k hk
  · intro l hlm ho
    rw [hl'] at hlm; rw [over_congr hct] at ho
    have hh := h.ledHas l hlm ho
    unfold State.gc at hgc
    cases hg : S.garbage with
    | error e => rw [hg] at hgc; cases hgc
    | ok g =>
      rw [hg] at hgc
      simp only [bind, Except.bind, pure, Except.pure] at hgc
      cases hgc
      unfold TermFn.has at hh ⊢
      obtain ⟨p, hp, hpt⟩ := List.any_eq_true.1 hh
      refine List.any_eq_true.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, hpt⟩
      have hpt' : p.1 = l.term := by simpa using hpt
      cases hs : intsHas S.staleLed p.1
      · rfl
      · have := mem_staleLed hs; rw [hpt', ho] at this; cases this

/-- **`sim_gc.law` holds.** -/
theorem sim_gc : sim_gc.law := by
  intro cfg S S' σ V hS hgc
  obtain ⟨hL, hV, _hT, _hLog, _hR, _hP, _hC, hCh, hVi, hTn, hCfg⟩ := gc_keeps S S' hgc
  have hTL := gc_keeps_termLen S S' hgc
  refine ⟨?_, violated_gc S S' hgc⟩
  have hfr := gc_frame S S' hgc
  constructor
  · rw [hCfg]; exact hS.cfg
  · intro i hi
    obtain ⟨k, hk⟩ := hS.nodes i hi
    refine ⟨k, ?_⟩
    rw [hfr]
    exact hk
  · exact hS.log
  · exact hS.term
  · intro m hm; exact hS.facts m (gc_msgs_sub S S' hgc hm)
  · rw [hL]; exact hS.leaders
  · rw [hV]; exact hS.votes
  · intro p hp; exact hS.ledLog p (gc_ledLog_sub S S' hgc hp)
  · rw [hCh]; exact hS.chain
  · rw [hTL, hCh]; exact hS.termLen
  · rw [hVi]; exact hS.viol
  · rw [hL]; exact hS.leaderOk
  · have hSL : S'.srvLen = S.srvLen := by rw [hfr]
    rw [hSL, hCfg, hCh]; exact hS.srvLen
  · rw [hV]; exact hS.voteRec
  · intro n hn
    rw [hTn] at hn
    obtain ⟨m, hm, hty, hdst⟩ := hS.tn n hn
    exact ⟨m, gc_keeps_timeoutnow S S' hgc m hm hty, hty, hdst⟩
  · exact hS.logs.ledLog_sub (gc_ledLog_sublist S S' hgc)
  · refine hS.com.gc hgc (fun j hj m hm hin => ?_)
    obtain ⟨k, hk⟩ := hS.nodes j hj
    obtain ⟨h1, h2, -⟩ := hS.com.flightOk j hj m hm
    refine gc_keeps_pending hgc hin h1 (by rw [h2]; exact idx_node hS hk.1) ?_
    have hp := hk.2.2.2.2.2.2.2.2.2.2.2
    rw [hm] at hp
    simp [hp]
  · exact hS.own.keep (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (fun _ => ⟨rfl, rfl⟩)


/-- What `GC` steps keep: `Sim` (`sim_gc`), the tokens (`tokOk_gc`), every field but `ledLog`,
`msgs` and `done`, and a pending request's fact. -/
theorem gcStar_props {S S₁ : State} (h : GcStar S S₁) (hn : ∀ m ∈ S.msgs, Named S.cfg m) :
    (∀ cfg σ V, Sim cfg S σ V → Sim cfg S₁ σ V) ∧
    (∀ cfg σ V, Sim cfg S σ V → PInv σ → ∀ t, TokOk S t → TokOk S₁ t) ∧
    (∃ l ms d, S₁ = { S with ledLog := l, msgs := ms, done := d }) ∧ S₁.msgs ⊆ S.msgs ∧
    (∀ m k, m ∈ S.msgs → m.type = go!"append" → S.idx m.dst = .ok k → S.pending[k]! = some m →
      m ∈ S₁.msgs) := by
  induction h with
  | refl S =>
    refine ⟨fun _ _ _ h => h, fun _ _ _ _ _ _ h => h, ⟨S.ledLog, S.msgs, S.done, rfl⟩, fun _ h => h,
      fun _ _ h _ _ _ => h⟩
  | step S S₁ S₂ hgc _ ih =>
    obtain ⟨i1, i2, ⟨l, ms, d, hfr⟩, i4, i5⟩ := ih (named_gc hn hgc)
    have hfr1 := gc_frame S S₁ hgc
    refine ⟨fun cfg σ V hS => i1 cfg σ V (sim_gc cfg S S₁ σ V hS hgc).1,
      fun cfg σ V hS hP t ht => i2 cfg σ V (sim_gc cfg S S₁ σ V hS hgc).1 hP t (tokOk_gc hS hP hgc t ht),
      ⟨l, ms, d, ?_⟩,
      fun m hm => gc_msgs_sub S S₁ hgc (i4 hm), ?_⟩
    · rw [hfr, hfr1]
    · intro m k hm ht hk hp
      have hm1 := gc_keeps_pending hgc hm ht hk hp
      refine i5 m k hm1 ht ?_ ?_
      · rw [hfr1]; exact hk
      · rw [hfr1]; exact hp

/-! ## Taking a report -/

/-- **To take `ev`, compute its step**: from every state `GC` reaches from `S` (with no `GC` due),
the step gives a state with no violation satisfying `P`. -/
theorem takes_of_step {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} {ev : Event}
    (P : State → Prop) (hS : Sim cfg S σ V) (hP : PInv σ)
    (H : ∀ S₁, GcStar S S₁ → S₁.gcDue = .ok false →
      ∃ S' notes, S₁.step ev = .ok (some (S', notes)) ∧ violated S' = [] ∧ P S') :
    ∃ S', Takes S ev S' ∧ P S' := by
  obtain ⟨S₁, h1, h2, h3⟩ := gcLoop_ok_of (gcFuel S) S (by unfold gcFuel; omega)
    (named_of_sim hS hP) (violated_nil hS)
  obtain ⟨S', notes, hst, hv, hP'⟩ := H S₁ h2 h3
  refine ⟨S', ⟨{ state := S' }, ?_, rfl, rfl⟩, hP'⟩
  simp only [Checker.next, h1, hst, hv, bind, Except.bind, pure, Except.pure]
  rfl

/-- `State.step`, from its parts. -/
theorem step_eq {S ns ns1 ns2 : State} {ev : Event} {e n : Str} {tn : SSet} {k : Nat}
    {junk : List Int} {notes : SSet}
    (he : ev.e_ = .ok e) (hEnd : e ≠ go!"End") (hb : S.bind ev = .ok (some ns))
    (hn : ev.node_ = .ok n) (hr : S.replied ns ev = .ok ns1) (ht : S.track ns1 n ev = .ok ns2)
    (htn : S.stepTn n e ev = .ok tn) (hk : S.idx n = .ok k) (hj : S.stepJunk n e k ev = .ok junk)
    (hno : S.notes n ev = .ok notes) :
    S.step ev = .ok (some ({ ns2 with tn, junk, i := S.i + 1 }, notes.union (ns2.viol.minus S.viol))) := by
  have hE : (e == go!"End") = false := by simp [hEnd]
  unfold State.step
  simp only [he, hE, hb, hn, hr, ht, htn, hk, hj, hno, bind, Except.bind, pure, Except.pure,
    Bool.false_eq_true, ↓reduceIte]

theorem isPrefix_nil (l : List HraftCheck.Entry) : isPrefix [] l = .ok true := by
  unfold isPrefix subSeq
  simp [entriesEqual, bind, Except.bind, pure, Except.pure]

/-- **`Track` of a step that commits nothing and leaves the node's log, term, role, snapshot and
FSM position as they were**: no violation, `chain`, `termLen`, `srvLen` unchanged. -/
theorem track_quiet {S ns : State} {ev : Event} {n e : Str} {k : Nat}
    (hrec : S.commitRecOf n ev = .ok {}) (hk : S.idx n = .ok k) (he : ev.e_ = .ok e)
    (hfsm : e ≠ go!"fsm.apply") (hboot : e ≠ go!"boot")
    (hlog : ns.log[k]! = S.log[k]!) (hct : ns.currentTerm[k]! = S.currentTerm[k]!)
    (hrole : ns.role[k]! = S.role[k]!) (hsnap : ns.snap[k]! = []) (hsnapS : S.snap[k]! = [])
    (hbase : ns.base[k]! = 0) (hla : ns.lastApplied[k]! = S.lastApplied[k]!) :
    S.track ns n ev =
      .ok { ns with chain := S.chain, termLen := S.termLen, srvLen := S.srvLen, viol := S.viol } := by
  have hf : (e == go!"fsm.apply") = false := by simp [hfsm]
  have hb : (e == go!"boot") = false := by simp [hboot]
  unfold State.track State.trackOut State.trackViol State.commitSafetyBad State.stateMachineSafetyBad
    State.leaderCompletenessBad State.logMatchingBad State.committedEntriesPreservedBad violAdd
  simp only [hrec, hk, he, hf, hb, hlog, hct, hrole, hsnap, hsnapS, hbase, hla, isPrefix_nil,
    entriesEqual_self, HraftCheck.andM, HraftCheck.notM, bind, Except.bind, pure, Except.pure,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, decide_false, gt_iff_lt, List.foldl,
    List.length_nil, Int.natCast_zero, bne, Bool.not_and_self, Int.lt_irrefl, decide_false]
  all_goals try rfl

end HraftSim
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): the log store's writes, the write made, the boot (laws proved)

`sim_logStoreLeader` (log.store by a leader, B 178 `LeaderAppend`), `sim_logStoreFollower` (log.store by a
follower, B 179 `StoreEntries` through `Storing`), `sim_logDelete` (log.delete, B 201 `DeleteSuffix`
through `Deleting`), `sim_made` (the announced write made: raft's ghost step at the store's commit), and
`sim_boot` (the boot report, B 133 `Boot`'s first arm) with `sim_init` (`Sim` at the checker's
`init0` and raft's bootstrapped state). Defs tier (pure lemmas); `notes/hraft-antithesis-h2-refinement.md`
§2, §8.

`Track`'s `LogMatching` and `CommittedEntriesPreserved` are where these laws differ from the stable
store's: the first holds because every node's checker log is log-matching for raft's leader logs, but
for a leader's announced append on top of its term's leader log (`LogInv.lm`), the second because a
node's committed length `srvLen` is within raft's durable prefix (`Sim.srvLen`, I4), which a truncation
never reaches (`tr_gt_dur`) and an append keeps.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Role
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Rpc
public import Dsverify.Proof.github_com.hashicorp.raft.proto.Laws

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftSim

open HraftCheck
open github_com.hashicorp.raft.proto

/-! ## Log matching of the checker's logs -/

/-- A log the checker holds: log-matching for `σ`'s leader logs, or a leader's (`ℓ`'s) announced
append on top of its term's leader log. -/
def XLog (σ : PState) (ℓ : SID) (A : RLog) : Prop :=
  LMok σ A ∨ ∃ T es, A = σ.llog T ++ es ∧ (∀ e ∈ es, e.term = T) ∧ σ.leader T = some ℓ

/-- The term at a position of a list of entries of term `T`. -/
theorem termAt_of_terms {es : RLog} {T x : Nat} (h : ∀ e ∈ es, e.term = T) (h1 : 1 ≤ x)
    (h2 : x ≤ es.length) : github_com.hashicorp.raft.proto.termAt es x = T := by
  obtain ⟨e, he⟩ := ent_isSome es x h1 h2
  rw [termAt_of_ent he]
  apply h
  unfold ent at he
  have hx : ¬ x = 0 := by omega
  simp only [hx, ↓reduceIte] at he
  exact List.mem_of_getElem? he

/-- Each position of a checker's log is covered by a log-matching log, or past its leader log. -/
theorem xlog_pos {σ : PState} (hP : PInv σ) {ℓ : SID} {A : RLog} (hA : XLog σ ℓ A) {p : Nat}
    (_h1 : 1 ≤ p) (h2 : p ≤ A.length) :
    (∃ L, LMok σ L ∧ p ≤ L.length ∧ agree A L p) ∨
    (∃ T, σ.leader T = some ℓ ∧ github_com.hashicorp.raft.proto.termAt A p = T ∧ (σ.llog T).length < p) := by
  rcases hA with hA | ⟨T, es, rfl, hes, hl⟩
  · exact Or.inl ⟨A, hA, h2, agree_refl A p h2⟩
  · by_cases hp : p ≤ (σ.llog T).length
    · exact Or.inl ⟨σ.llog T, hP.2.2.1.2.1 T, hp, agree_append_left es (agree_refl _ p hp)⟩
    · right
      refine ⟨T, hl, ?_, by omega⟩
      rw [termAt_append_right _ _ _ (by omega)]
      simp only [List.length_append] at h2
      exact termAt_of_terms hes (by omega) (by omega)

/-- **Two checker's logs of different nodes agree up to a position of equal terms.** -/
theorem xlog_agree {σ : PState} (hP : PInv σ) {a b : SID} {A B : RLog} (hA : XLog σ a A) (hB : XLog σ b B)
    (hab : a ≠ b) {p : Nat} (h1 : 1 ≤ p) (hpA : p ≤ A.length) (hpB : p ≤ B.length)
    (ht : github_com.hashicorp.raft.proto.termAt A p = github_com.hashicorp.raft.proto.termAt B p) :
    agree A B p := by
  rcases xlog_pos hP hA h1 hpA with ⟨L1, hL1, hp1, hag1⟩ | ⟨T1, hl1, ht1, hlt1⟩ <;>
    rcases xlog_pos hP hB h1 hpB with ⟨L2, hL2, hp2, hag2⟩ | ⟨T2, hl2, ht2, hlt2⟩
  · have e1 := agree_termAt hag1 (Nat.le_refl p)
    have e2 := agree_termAt hag2 (Nat.le_refl p)
    have hL := LMok_agree hL1 hL2 h1 hp1 hp2 (by rw [← e1, ← e2, ht])
    exact agree_trans (agree_trans hag1 hL) (agree_symm hag2)
  · have e1 := agree_termAt hag1 (Nat.le_refl p)
    have := (LMok_termAt hL1 h1 hp1).1
    rw [← e1, ht, ht2] at this
    omega
  · have e2 := agree_termAt hag2 (Nat.le_refl p)
    have := (LMok_termAt hL2 h1 hp2).1
    rw [← e2, ← ht, ht1] at this
    omega
  · rw [ht1, ht2] at ht
    subst ht
    rw [hl1] at hl2
    exact absurd (Option.some.inj hl2) hab

theorem getElem!_eq_of_take {α : Type} [Inhabited α] {l1 l2 : List α} {n j : Nat} (h : l1.take n = l2.take n)
    (hj : j < n) : l1[j]! = l2[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  have := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_take, hj, ↓reduceIte] at this
  rw [this]

theorem logOf_getElem! (A : RLog) {i : Nat} (h : i < A.length) : (logOf A)[i]! = entOf A[i] := by
  rw [List.getElem!_eq_getElem?_getD]
  unfold logOf
  rw [List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem termAt_succ_getElem (A : RLog) {i : Nat} (h : i < A.length) :
    github_com.hashicorp.raft.proto.termAt A (i + 1) = A[i].term := by
  apply termAt_of_ent
  rw [ent_succ, List.getElem?_eq_getElem h]

/-- **`Matching` of two reported logs** that agree up to every position of equal terms (B 636-638). -/
theorem matching_of {A B : RLog}
    (hag : ∀ p, 1 ≤ p → p ≤ A.length → p ≤ B.length →
      github_com.hashicorp.raft.proto.termAt A p = github_com.hashicorp.raft.proto.termAt B p → agree A B p) :
    matching (logOf A) (logOf B) = true := by
  unfold matching
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hlA : (logOf A).length = A.length := List.length_map _
  have hlB : (logOf B).length = B.length := List.length_map _
  rw [hlA, hlB] at hi
  have hiA : i < A.length := by omega
  have hiB : i < B.length := by omega
  split
  · rename_i heq
    rw [logOf_getElem! A hiA, logOf_getElem! B hiB] at heq
    have ht : github_com.hashicorp.raft.proto.termAt A (i + 1) = github_com.hashicorp.raft.proto.termAt B (i + 1) := by
      rw [termAt_succ_getElem A hiA, termAt_succ_getElem B hiB]
      simp [entOf] at heq; exact_mod_cast heq
    have hag' := hag (i + 1) (by omega) (by omega) (by omega) ht
    have htk : (logOf A).take (i + 1) = (logOf B).take (i + 1) := by
      unfold logOf; rw [← List.map_take, ← List.map_take, hag'.2.2]
    rw [getElem!_eq_of_take htk (show i < i + 1 by omega),
      getElem!_eq_of_take htk (show i - 1 < i + 1 by omega)]
    simp
  · rfl

/-- The checker's log of a node, by `LogInv.lm`, is of the checker's kind. -/
theorem xlog_of_lm {σ : PState} {j : SID} {v : NodeV} (h : LMok σ v.cur.log ∨ LeadApp σ j v) :
    XLog σ j v.cur.log := by
  rcases h with h | ⟨es, ha, _, hl, hd, hes⟩
  · exact Or.inl h
  · right
    refine ⟨v.dur.term, es, ?_, hes, hl⟩
    unfold NodeV.cur Dur.after; rw [ha]; unfold Write.apply
    simp only [Nat.add_sub_cancel]
    rw [List.take_of_length_le (Nat.le_refl _), hd]

/-- **`LogMatching` (B 698-699) of a node's new log**, of the checker's kind, against every other
node's. -/
theorem lmBad_ok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V) (hP : PInv σ)
    {i : SID} {k : Nat} (hk : S.cfg.server[k]? = some (nameOf i)) {A : RLog} (hA : XLog σ i A)
    {out : State} (hout : out.log[k]! = logOf A) (lc : Bool) : S.logMatchingBad out k lc = false := by
  unfold State.logMatchingBad
  rw [hout]
  have hany : ((List.range S.cfg.server.length).any fun b => b != k && !matching (logOf A) (S.log[b]!)) =
      false := by
    rw [List.any_eq_false]
    intro b hb hbad
    rw [List.mem_range] at hb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hbad
    obtain ⟨hbk, hm⟩ := hbad
    obtain ⟨x, hx⟩ : ∃ x, S.cfg.server[b]? = some x := ⟨_, List.getElem?_eq_getElem hb⟩
    obtain ⟨j, hj, rfl⟩ := hS.server_name (List.mem_of_getElem? hx)
    obtain ⟨k', hN'⟩ := hS.nodes j hj
    have hbk' : b = k' := by
      have e1 := idx_of hS.nodup hx
      have e2 := idx_of hS.nodup hN'.1
      rw [e1] at e2; exact Except.ok.inj e2
    subst hbk'
    have hji : i ≠ j := by
      intro e; subst e
      apply hbk
      have e1 := idx_of hS.nodup hx
      have e2 := idx_of hS.nodup hk
      rw [e1] at e2; exact Except.ok.inj e2
    have hlog : S.log[b]! = logOf (V j).cur.log := get!_of hN'.2.2.2.2.2.1
    rw [hlog] at hm
    have := matching_of (fun p h1 h2 h3 ht => xlog_agree hP hA (xlog_of_lm (hS.logs.lm j hj)) hji h1 h2 h3 ht)
    rw [this] at hm; cases hm
  rw [hany]; simp

theorem andM_pure_false (b : Bool) : HraftCheck.andM (pure b) (Except.ok false) = Except.ok false := by
  cases b <;> rfl

/-- **`CommittedEntriesPreserved` (B 700-701) of a node's new log** that keeps its durable prefix:
`chain[1..srvLen]` is raft's committed log there (`Sim.srvLen`, `IDur`, `ICommits`). -/
theorem cepBad_ok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V) (hP : PInv σ)
    {i : SID} (hi : i ∈ σ.srvs) {k : Nat} (hk : S.cfg.server[k]? = some (nameOf i)) {M : RLog}
    (hM1 : (σ.srv i).dur.1 ≤ M.length) (hM2 : M.take (σ.srv i).dur.1 = (V i).dur.log.take (σ.srv i).dur.1)
    {out : State} (hout : out.log[k]! = logOf M) (hch : out.chain = S.chain) (hsl : out.srvLen = S.srvLen)
    (lc : Bool) : out.committedEntriesPreservedBad k false lc = .ok false := by
  unfold State.committedEntriesPreservedBad
  obtain ⟨n, hn, hnc, hnd⟩ := hS.srvLen i hi k hk
  obtain ⟨L, hchL, hpre⟩ := hS.chain
  have hLlen : (logOf L).length = L.length := List.length_map _
  rw [hout, hch, hsl, get!_of hn, hchL]
  have hp : (do isPrefix (← subSeq (logOf L) 1 (n : Int)) (logOf M)) = .ok true := by
    apply prefix_chain_ok L M n (by rw [hchL, hLlen] at hnc; omega) (by omega)
    simp only [Int.toNat_natCast]
    by_cases h0 : n = 0
    · subst h0; simp
    · have hD := (hP.2.2.2.2.2.2.2.2.2.1 i hi).1
      rcases hD with hd0 | ⟨_, ⟨k', p', hk', hcm⟩, hag⟩
      · omega
      · have hagC := (hP.2.2.2.2.2.2.2.2.1.1 _ _ _ hcm).2.2
        have hnL : n ≤ L.length := by rw [hchL, hLlen] at hnc; exact hnc
        have h1 : L.take n = σ.C.take n := by
          obtain ⟨t, ht⟩ := hpre
          rw [← ht, List.take_append_of_le_length hnL]
        have h2 : σ.C.take n = (σ.llog (σ.srv i).dur.2).take n := take_eq_of_take_eq hagC.2.2 (by omega)
        have h3 : (σ.log i).take n = (σ.llog (σ.srv i).dur.2).take n := take_eq_of_take_eq hag.2.2 hnd
        have h4 : M.take n = (V i).dur.log.take n := take_eq_of_take_eq hM2 hnd
        rw [h1, h2, ← h3, h4, hS.log i hi]
  rw [hp, notM_ok]
  exact andM_pure_false _

/-! ## The binding's checks of an append request (B 299-338) -/

theorem atE_ok' (l : List HraftCheck.Entry) (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ l.length) :
    ∃ e, atE l x = .ok e ∧ e.term = HraftCheck.termAt l x := by
  refine ⟨l[(x - 1).toNat]!, ?_, ?_⟩
  · unfold atE; rw [if_neg (by omega)]; rfl
  · unfold HraftCheck.termAt; rw [if_pos (by omega)]

theorem prevOk_eval (s : State) (k : Nat) (m : Fact) (hp : 0 ≤ m.prevLogIndex) :
    ∃ b, s.prevOk k m = .ok b := by
  unfold State.prevOk
  by_cases h0 : m.prevLogIndex = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  · have h0' : (m.prevLogIndex == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    by_cases hl : m.prevLogIndex ≤ ((s.log[k]!).length : Int)
    · obtain ⟨e, he, -⟩ := atE_ok' (s.log[k]!) m.prevLogIndex (by omega) hl
      simp only [decide_eq_true hl, andM_true, he, ev_ok_bind, ev_pure]
      exact ⟨_, rfl⟩
    · simp only [decide_eq_false hl, andM_false]
      exact ⟨_, rfl⟩

theorem prevOk_true {s : State} {k : Nat} {m : Fact} {L : RLog} {prev pt : Nat} (hL : s.log[k]! = logOf L)
    (hp : m.prevLogIndex = prev) (hpt : m.prevLogTerm = pt) (h : prevMatch L prev pt) :
    s.prevOk k m = .ok true := by
  unfold State.prevOk
  by_cases h0 : prev = 0
  · subst h0; simp [hp]
  · have h0' : (m.prevLogIndex == 0) = false := by simp [hp]; omega
    rcases h with h | ⟨hle, ht⟩
    · exact absurd h h0
    have hlen : (logOf L).length = L.length := List.length_map _
    have hl : m.prevLogIndex ≤ ((s.log[k]!).length : Int) := by rw [hL, hlen, hp]; omega
    obtain ⟨e, he, het⟩ := atE_ok' (s.log[k]!) m.prevLogIndex (by omega) hl
    simp only [h0', Bool.false_eq_true, ↓reduceIte, decide_eq_true hl, andM_true, he, ev_ok_bind, ev_pure]
    rw [het, hL, hp, termAt_logOf, ht, hpt]
    simp

theorem hasFirstLoop_eval (s : State) (k : Nat) (m : Fact) (hp : 0 ≤ m.prevLogIndex) :
    ∀ qs : List Int, (∀ q ∈ qs, 1 ≤ q ∧ q ≤ m.entries.length) → ∃ b, s.hasFirstLoop k m qs = .ok b := by
  intro qs
  induction qs with
  | nil => intro _; exact ⟨true, rfl⟩
  | cons q qs ih =>
    intro hq
    obtain ⟨hq1, hq2⟩ := hq q List.mem_cons_self
    obtain ⟨b, hb⟩ := ih (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    unfold State.hasFirstLoop
    by_cases hl : m.prevLogIndex + q ≤ ((s.log[k]!).length : Int)
    · obtain ⟨e1, he1, -⟩ := atE_ok' (s.log[k]!) (m.prevLogIndex + q) (by omega) hl
      obtain ⟨e2, he2, -⟩ := atE_ok' m.entries q hq1 hq2
      simp only [decide_eq_true hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he1, he2, ev_ok_bind]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨b, hb⟩
    · simp only [decide_eq_false hl, Bool.not_false, ↓reduceIte]
      exact ⟨_, rfl⟩

theorem hasFirst_eval (s : State) (k : Nat) (m : Fact) (hp : 0 ≤ m.prevLogIndex) (n : Int)
    (hn : n ≤ m.entries.length) : ∃ b, s.hasFirst k m n = .ok b := by
  unfold State.hasFirst
  apply hasFirstLoop_eval s k m hp
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  rw [List.mem_range] at hq'
  omega

theorem hasFirst_true {s : State} {k : Nat} {m : Fact} {L ents : RLog} {prev j : Nat}
    (hL : s.log[k]! = logOf L) (hp : m.prevLogIndex = prev) (he : m.entries = logOf ents)
    (hm : matchedUpTo L prev ents j) : s.hasFirst k m (j : Int) = .ok true := by
  unfold State.hasFirst
  have hlen : (logOf L).length = L.length := List.length_map _
  have helen : (logOf ents).length = ents.length := List.length_map _
  have key : ∀ qs : List Int, (∀ q ∈ qs, ∃ q' : Nat, q' < j ∧ q = (q' : Int) + 1) →
      s.hasFirstLoop k m qs = .ok true := by
    intro qs
    induction qs with
    | nil => intro _; rfl
    | cons q qs ih =>
      intro hq
      obtain ⟨q', hq'j, rfl⟩ := hq _ List.mem_cons_self
      obtain ⟨hle, ht⟩ := hm.2 q' hq'j
      have hjl := hm.1
      unfold State.hasFirstLoop
      have hl : m.prevLogIndex + ((q' : Int) + 1) ≤ ((s.log[k]!).length : Int) := by
        rw [hL, hlen, hp]; omega
      obtain ⟨e1, he1, ht1⟩ := atE_ok' (s.log[k]!) (m.prevLogIndex + ((q' : Int) + 1)) (by omega) hl
      obtain ⟨e2, he2, ht2⟩ := atE_ok' m.entries ((q' : Int) + 1) (by omega) (by rw [he, helen]; omega)
      have hte : e1.term = e2.term := by
        rw [ht1, ht2, hL, he, hp]
        have a1 := termAt_logOf L (prev + 1 + q')
        have a2 := termAt_logOf ents (q' + 1)
        push_cast at a1 a2
        rw [show (prev : Int) + ((q' : Int) + 1) = (prev : Int) + 1 + (q' : Int) by omega, a1, a2, ht]
      simp only [decide_eq_true hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he1, he2, ev_ok_bind, hte,
        bne_self_eq_false]
      exact ih (fun x hx => hq x (List.mem_cons_of_mem _ hx))
  apply key
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  rw [List.mem_range] at hq'
  exact ⟨q', by omega, rfl⟩

theorem ite_none_or {c : Prop} [Decidable c] {x : EvalM (Option State)} {w : State}
    (h : x = .ok none ∨ x = .ok (some w)) :
    (if c then (Except.ok none : EvalM (Option State)) else x) = .ok none ∨
    (if c then (Except.ok none : EvalM (Option State)) else x) = .ok (some w) := by
  split
  · exact Or.inl rfl
  · exact h

/-- **`StoreEntries` of any request `Storing` accepts** (B 328-338): no successor, or the one that
appends the reported entries (the same for every request: its log and its `confirmed`). -/
theorem storeEntries_cases (s : State) (k : Nat) (m : Fact) (first : Int) (es : List HraftCheck.Entry)
    (hp : 0 ≤ m.prevLogIndex) (hq1 : first > m.prevLogIndex) (hq2 : first - m.prevLogIndex ≤ m.entries.length)
    (hsub : subSeq m.entries (first - m.prevLogIndex) m.entries.length = .ok es)
    (hfirst : first = (s.log[k]!).length + 1) :
    s.storeEntries k m (first - m.prevLogIndex) = .ok none ∨
    s.storeEntries k m (first - m.prevLogIndex) = .ok (some { s with
      log := setLog s.log k (concat (s.log[k]!) es),
      confirmed := setConfirmed s.confirmed k { term := m.term, index := first - 1 + es.length } }) := by
  obtain ⟨b1, hb1⟩ := prevOk_eval s k m hp
  obtain ⟨b2, hb2⟩ := hasFirst_eval s k m hp (first - m.prevLogIndex - 1) (by omega)
  have hlen : es.length = m.entries.length - (first - m.prevLogIndex) + 1 := by
    unfold subSeq at hsub
    rw [if_neg (by omega), if_neg (by omega)] at hsub
    cases hsub
    simp only [List.length_take, List.length_drop]
    omega
  have hidx : m.prevLogIndex + m.entries.length = first - 1 + es.length := by omega
  have hq : (m.prevLogIndex + (first - m.prevLogIndex) != (s.log[k]!).length + 1) = false := by
    rw [show m.prevLogIndex + (first - m.prevLogIndex) = first by omega, hfirst]; simp
  unfold State.storeEntries
  simp only [hb1, hb2, hsub, hq, ev_ok_bind, ev_pure, Bool.false_eq_true, ↓reduceIte]
  rw [hidx]
  repeat apply ite_none_or
  exact Or.inr rfl

/-- **`DeleteSuffix` of any request `Deleting` accepts** (B 313-325): no successor, or the one that
truncates the log before `from` (the same for every request). -/
theorem deleteSuffix_cases (s : State) (k : Nat) (m : Fact) (frm : Int)
    (hp : 0 ≤ m.prevLogIndex) (hq1 : frm > m.prevLogIndex) (hq2 : frm - m.prevLogIndex ≤ m.entries.length)
    (hsnap : s.snap[k]! = []) :
    s.deleteSuffix k m (frm - m.prevLogIndex) = .ok none ∨
    s.deleteSuffix k m (frm - m.prevLogIndex) = .ok (some { s with
      log := setLog s.log k ((s.log[k]!).take (frm - 1).toNat),
      confirmed := setConfirmed s.confirmed k { term := m.term, index := frm - 1 } }) := by
  obtain ⟨b1, hb1⟩ := prevOk_eval s k m hp
  obtain ⟨b2, hb2⟩ := hasFirst_eval s k m hp (frm - m.prevLogIndex - 1) (by omega)
  have he : m.prevLogIndex + (frm - m.prevLogIndex) = frm := by omega
  unfold State.deleteSuffix
  simp only [hb1, hb2, he, hsnap, ev_ok_bind, ev_pure, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  by_cases hl : frm ≤ ((s.log[k]!).length : Int)
  · obtain ⟨e1, he1, -⟩ := atE_ok' (s.log[k]!) frm (by omega) hl
    obtain ⟨e2, he2, -⟩ := atE_ok' m.entries (frm - m.prevLogIndex) (by omega) hq2
    have hsub : subSeq (s.log[k]!) 1 (frm - 1) = .ok ((s.log[k]!).take (frm - 1).toNat) := by
      by_cases h1 : 1 > frm - 1
      · unfold subSeq; rw [if_pos h1]
        rw [show (frm - 1).toNat = 0 by omega]; simp
      · exact subSeq_take _ _ (by omega) (by omega)
    simp only [decide_eq_true hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, he1, he2, hsub,
      ev_ok_bind, show decide (frm > ((([] : List HraftCheck.Entry)).length : Int)) = true by simp; omega]
    repeat apply ite_none_or
    exact Or.inr rfl
  · simp only [decide_eq_false hl, Bool.not_false, ↓reduceIte]
    repeat apply ite_none_or
    exact Or.inl rfl

/-- A fold whose every step gives the accumulator or `some w`, `some w` at `m0` or from `some w`. -/
theorem foldlM_wit {w : State} {m0 : Fact} (P : Fact → Prop) (f : Option State → Fact → EvalM (Option State))
    (hf : ∀ acc x, P x → (acc = none ∨ acc = some w) →
      ∃ a', f acc x = .ok a' ∧ (a' = none ∨ a' = some w) ∧ (x = m0 ∨ acc = some w → a' = some w)) :
    ∀ (xs : List Fact) (acc : Option State), (∀ m ∈ xs, P m) → (acc = none ∨ acc = some w) →
      ∃ r, xs.foldlM f acc = .ok r ∧ (r = none ∨ r = some w) ∧ (m0 ∈ xs ∨ acc = some w → r = some w) := by
  intro xs
  induction xs with
  | nil =>
    intro acc _ hacc
    refine ⟨acc, rfl, hacc, ?_⟩
    rintro (h | h)
    · cases h
    · exact h
  | cons x xs ih =>
    intro acc hxs hacc
    rw [List.foldlM_cons]
    obtain ⟨a', ha', hor, hm⟩ := hf acc x (hxs x List.mem_cons_self) hacc
    rw [ha', ev_ok_bind]
    obtain ⟨r, hr, hr1, hr2⟩ := ih a' (fun m hm => hxs m (List.mem_cons_of_mem _ hm)) hor
    refine ⟨r, hr, hr1, ?_⟩
    rintro (h | h)
    · rcases List.mem_cons.1 h with h | h
      · exact hr2 (Or.inr (hm (Or.inl h.symm)))
      · exact hr2 (Or.inl h)
    · exact hr2 (Or.inr (hm (Or.inr h)))

theorem foldlM_wit_eq {w : State} {m0 : Fact} {xs : List Fact} (P : Fact → Prop)
    (f : Option State → Fact → EvalM (Option State))
    (hf : ∀ acc x, P x → (acc = none ∨ acc = some w) →
      ∃ a', f acc x = .ok a' ∧ (a' = none ∨ a' = some w) ∧ (x = m0 ∨ acc = some w → a' = some w))
    (hP : ∀ m ∈ xs, P m) (hm0 : m0 ∈ xs) : xs.foldlM f none = .ok (some w) := by
  obtain ⟨r, hr, -, hr2⟩ := foldlM_wit P f hf xs none hP (Or.inl rfl)
  rw [hr, hr2 (Or.inl hm0)]

/-- **`Storing`'s and `Deleting`'s witnesses** (`State.witnesses`): when every request `ok` accepts
gives no successor or `w`, and one gives `w`, the result is `w` (no `NondetError`). -/
theorem witnesses_eq {s : State} {k : Nat} {what : String} {ok : Fact → EvalM Bool}
    {step : Fact → EvalM (Option State)} {w : State}
    (hall : ∀ m ∈ s.msgs, ok m = .ok false ∨ (ok m = .ok true ∧ (step m = .ok none ∨ step m = .ok (some w))))
    {m0 : Fact} (hm0 : m0 ∈ s.msgs) (hok0 : ok m0 = .ok true) (hst0 : step m0 = .ok (some w)) :
    s.witnesses k what ok step = .ok (some w) := by
  unfold State.witnesses
  refine foldlM_wit_eq (m0 := m0) (fun m => m ∈ s.msgs) _ ?_ (fun _ h => h) hm0
  intro acc x hx hacc
  rcases hall x hx with h | ⟨h1, h2 | h2⟩
  · simp only [h, ev_ok_bind, Bool.not_false, ↓reduceIte, ev_pure]
    refine ⟨acc, rfl, hacc, ?_⟩
    rintro (rfl | h')
    · rw [hok0] at h; cases h
    · exact h'
  · simp only [h1, h2, ev_ok_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ev_pure]
    refine ⟨acc, rfl, hacc, ?_⟩
    rintro (rfl | h')
    · rw [hst0] at h2; cases h2
    · exact h'
  · simp only [h1, h2, ev_ok_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hacc with rfl | rfl
    · exact ⟨some w, rfl, Or.inr rfl, fun _ => rfl⟩
    · simp only [entriesEqual_refl, beq_self_eq_true, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ev_pure]
      exact ⟨some w, rfl, Or.inr rfl, fun _ => rfl⟩

/-! ## A node's log write, taken -/

/-- `X` is `S` with node `k`'s log `L`, and bookkeeping `Sim` does not read (`confirmed`, `undo`, `i`;
the leader logs, given apart). -/
structure LogStep (S X : State) (k : Nat) (L : List HraftCheck.Entry) : Prop where
  cfg : X.cfg = S.cfg
  ready : X.ready = S.ready
  currentTerm : X.currentTerm = S.currentTerm
  voteTerm : X.voteTerm = S.voteTerm
  voteFor : X.voteFor = S.voteFor
  log : X.log = setLog S.log k L
  snap : X.snap = S.snap
  base : X.base = S.base
  junk : X.junk = S.junk
  role : X.role = S.role
  lastApplied : X.lastApplied = S.lastApplied
  pending : X.pending = S.pending
  msgs : X.msgs = S.msgs
  leaders : X.leaders = S.leaders
  votes : X.votes = S.votes
  chain : X.chain = S.chain
  termLen : X.termLen = S.termLen
  srvLen : X.srvLen = S.srvLen
  viol : X.viol = S.viol
  tn : X.tn = S.tn

theorem setLog_get?_self {l : List (List HraftCheck.Entry)} {k : Nat} {v w : List HraftCheck.Entry}
    (h : l[k]? = some w) : (setLog l k v)[k]? = some v := by
  unfold HraftCheck.setLog; rw [setAt_nat]; exact set_get?_self h

theorem setLog_get?_ne (l : List (List HraftCheck.Entry)) {k j : Nat} (v : List HraftCheck.Entry) (h : j ≠ k) :
    (setLog l k v)[j]? = l[j]? := by
  unfold HraftCheck.setLog; rw [setAt_nat]; exact set_get?_ne _ _ h

theorem annV_cur (V : SID → NodeV) (i : SID) (w : Write) : (annV V i w i).cur = w.apply (V i).dur := by
  rw [annV_self]; rfl

/-- **`Sim` after a node's log write is taken** (log.store, log.delete): node `i`'s checker log is its
stores' after the write, nothing else `Sim` reads moves but the leader logs (`hll`), and the checker's
logs are as `LogInv` says. -/
theorem sim_logWrite {cfg : Config} {S X : State} {σ : PState} {V : SID → NodeV} {i : SID} {k : Nat}
    {w : Write} (hS : Sim cfg S σ V) (hN : SimNode S k i (V i)) (hann : (V i).ann = none)
    (hrdy : nameOf i ∈ S.ready)
    (hw : ∀ d : Dur, (w.apply d).term = d.term ∧ (w.apply d).vterm = d.vterm ∧ (w.apply d).vcand = d.vcand)
    (hX : LogStep S X k (logOf (w.apply (V i).dur).log))
    (hll : ∀ p ∈ X.ledLog, p ∈ S.ledLog ∨ ∃ (ℓ : SID) (T : Nat), p.1 = T ∧ σ.leader T = some ℓ ∧
      (p.2 = logOf (σ.llog T) ∨ ∃ first es, (annV V i w ℓ).ann = some (.store first es) ∧
        LeadApp σ ℓ (annV V i w ℓ) ∧ (annV V i w ℓ).dur.term = T ∧ p.2 = logOf (σ.llog T ++ es)))
    (hLI : LogInv X σ (annV V i w)) : Sim cfg X σ (annV V i w) := by
  have hcur := NodeV.cur_none hann
  have hc' := annV_cur V i w
  apply Sim.frameG hS hX.cfg
  · intro m hm; rw [hX.msgs] at hm; exact Or.inl hm
  · intro m hm; rw [hX.msgs]; exact hm
  · intro l hl; rw [hX.leaders] at hl; exact Or.inl hl
  · intro v hv; rw [hX.votes] at hv; exact Or.inl hv
  · exact hll
  · exact hX.chain
  · exact hX.termLen
  · exact hX.viol
  · intro n hn; rw [hX.tn] at hn; exact Or.inl hn
  · exact annV_dur V i w
  · exact annV_ann w hann
  · intro j hj
    by_cases hji : j = i
    · subst hji
      refine ⟨k, ?_⟩
      obtain ⟨a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
      rw [hcur] at a3 a4 a5
      refine ⟨hX.cfg ▸ a1, Or.inl (hX.ready ▸ hrdy), ?_, ?_, ?_, ?_, hX.snap ▸ a7, hX.base ▸ a8,
        hX.junk ▸ a9, ?_, ?_, ?_⟩
      · rw [hX.currentTerm, hc', (hw _).1]; exact a3
      · rw [hX.voteTerm, hc', (hw _).2.1]; exact a4
      · rw [hX.voteFor, hc', (hw _).2.2]; exact a5
      · rw [hX.log, hc']; exact setLog_get?_self a6
      · rw [hX.role, annV_self]; exact a10
      · rw [hX.lastApplied, annV_self]; exact a11
      · rw [hX.pending, annV_self]; exact a12
    · obtain ⟨k', hN'⟩ := hS.nodes j hj
      have hne : k' ≠ k := pos_ne hN.1 hN'.1 hji
      refine ⟨k', ?_⟩
      rw [annV_ne _ _ hji]
      apply SimNode.frame hN' hX.cfg hX.ready
      · rw [hX.currentTerm]
      · rw [hX.voteTerm]
      · rw [hX.voteFor]
      · rw [hX.log]; exact setLog_get?_ne _ _ hne
      · rw [hX.snap]
      · rw [hX.base]
      · rw [hX.junk]
      · rw [hX.role]
      · rw [hX.lastApplied]
      · rw [hX.pending]
  · intro j hj hl
    by_cases hji : j = i
    · subst hji
      rw [annV_self] at hl
      have h3 := hS.leaderOk j hj hl
      rw [hcur] at h3
      rw [annV_cur, (hw _).1, hX.leaders, annV_self]
      exact h3
    · rw [annV_ne _ _ hji] at hl ⊢
      rw [hX.leaders]; exact hS.leaderOk j hj hl
  · rw [hX.srvLen, hX.cfg, hX.chain]; exact hS.srvLen
  · intro j hj
    by_cases hji : j = i
    · subst hji
      have h6 := hS.voteRec j hj
      rw [hcur] at h6
      rw [annV_cur, (hw _).1, (hw _).2.1, (hw _).2.2, hX.votes]
      exact h6
    · rw [annV_ne _ _ hji, hX.votes]; exact hS.voteRec j hj
  · exact hLI

/-- **`LogInv` after node `i` announces a write `w`** (from nothing announced): its checker log is
log-matching or its leader append, a reported leader announces only its append, its append is in
the checker's leader log of its term, and the leader logs moved only at its term, which it leads. -/
theorem LogInv.annLog {S X : State} {σ : PState} {V : SID → NodeV} {i : SID} {w : Write}
    (h : LogInv S σ V) (hann : (V i).ann = none)
    (hlm : LMok σ (w.apply (V i).dur).log ∨ LeadApp σ i (annV V i w i))
    (hal : (V i).role = leader →
      (∀ mn mx, w ≠ .del mn mx) ∧ (∀ f es, w = .store f es → LeadApp σ i (annV V i w i)))
    (hla : ∀ f es, w = .store f es → σ.leader (V i).dur.term = some i →
      ∀ p ∈ X.ledLog, p.1 = ((V i).dur.term : Int) → p.2 = logOf (σ.llog (V i).dur.term ++ es))
    (hll : ∀ p ∈ X.ledLog, p ∈ S.ledLog ∨ (p.1 = ((V i).dur.term : Int) ∧ σ.leader (V i).dur.term = some i))
    (hs : X.ledLog.Pairwise (fun a b => a.1 < b.1)) : LogInv X σ (annV V i w) where
  lm := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [annV_cur]; exact hlm
    · rw [annV_ne _ _ hji]; exact h.lm j hj
  annLead := by
    intro j hj hrole w' hw'
    by_cases hji : j = i
    · subst hji
      rw [annV_self] at hrole hw'
      simp only [Option.some.injEq] at hw'
      subst hw'
      exact hal hrole
    · rw [annV_ne _ _ hji] at hrole hw' ⊢; exact h.annLead j hj hrole w' hw'
  ledAnn := by
    intro ℓ hℓ f es hw' hlead p hp hp1
    by_cases hli : ℓ = i
    · subst hli
      rw [annV_self] at hw' hlead hp1 ⊢
      simp only [Option.some.injEq] at hw'
      exact hla f es hw' hlead p hp hp1
    · rw [annV_ne _ _ hli] at hw' hlead hp1 ⊢
      rcases hll p hp with h1 | ⟨h1, h2⟩
      · exact h.ledAnn ℓ hℓ f es hw' hlead p h1 hp1
      · rw [hp1] at h1
        have e : (V ℓ).dur.term = (V i).dur.term := by exact_mod_cast h1
        rw [e, h2] at hlead
        exact absurd (Option.some.inj hlead).symm hli
  ledSorted := hs

/-- Raft's durable prefix is within the node's log. -/
theorem dur_le_log {σ : PState} (hP : PInv σ) {i : SID} (hi : i ∈ σ.srvs) :
    (σ.srv i).dur.1 ≤ (σ.log i).length := by
  rcases (hP.2.2.2.2.2.2.2.2.2.1 i hi).1 with h | ⟨_, _, hag⟩
  · omega
  · exact hag.1

/-- The step of a log write keeps `Track`'s `CommittedEntriesPreserved` when the new log keeps the
durable prefix. -/
theorem take_dur_append {σ : PState} {V : SID → NodeV} {cfg : Config} {S : State} (hS : Sim cfg S σ V)
    (hP : PInv σ) {i : SID} (hi : i ∈ σ.srvs) (es : RLog) :
    (σ.srv i).dur.1 ≤ ((V i).dur.log ++ es).length ∧
      ((V i).dur.log ++ es).take (σ.srv i).dur.1 = (V i).dur.log.take (σ.srv i).dur.1 := by
  have h := dur_le_log hP hi
  rw [hS.log i hi] at h
  refine ⟨by simp; omega, List.take_append_of_le_length h⟩

/-- **`sim_logStoreLeader.law` holds.** -/
theorem sim_logStoreLeader : sim_logStoreLeader.law := by
  intro cfg S σ V i es hS hP hi hrdy hann hrole hlead _hterm hes hest
  refine takes_of_step (fun S2 => Sim cfg S2 σ (annV V i (.store ((V i).dur.log.length + 1) es))) hS hP ?_
  intro S1 hstar _
  obtain ⟨hS1, -, ⟨l0, ms0, d0, hfr⟩, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have hcur := NodeV.cur_none hann
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := by rw [get!_of hN.2.2.1, hcur]
  have hrl : S1.role[k]! = leader := by rw [get!_of hN.2.2.2.2.2.2.2.2.2.1, hrole]
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hlen : (logOf (V i).dur.log).length = (V i).dur.log.length := List.length_map _
  obtain ⟨_, _, hLd⟩ := hS1.leaderOk i hi hrole
  rw [hcur] at hLd
  have hh : (atNode (nameOf i) (evLogStore ((V i).dur.log.length + 1) es)).has =
      fE ||| fFirst ||| fEntries ||| fNode := rfl
  have hE : (atNode (nameOf i) (evLogStore ((V i).dur.log.length + 1) es)).e_ = .ok go!"log.store" :=
    e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evLogStore ((V i).dur.log.length + 1) es)).node_ = .ok (nameOf i) :=
    node_ok (by rw [hh]; decide) rfl
  have hF : (atNode (nameOf i) (evLogStore ((V i).dur.log.length + 1) es)).first_ =
      .ok (((V i).dur.log.length + 1 : Nat) : Int) := first_ok (by rw [hh]; decide) rfl
  have hEs : (atNode (nameOf i) (evLogStore ((V i).dur.log.length + 1) es)).entries_ = .ok (logOf es) :=
    entries_ok (by rw [hh]; decide) rfl
  have hfirst : ((((V i).dur.log.length + 1 : Nat) : Int) != ((S1.log[k]!).length : Int) + 1) = false := by
    rw [hlog, hlen]; simp
  have hall : ((logOf es).all fun e => e.term == S1.currentTerm[k]!) = true := by
    rw [List.all_eq_true]
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    rw [hct]; simp [entOf, hest e' he']
  have hpos : decide ((logOf es).length > 0) = true := by
    have : es.length > 0 := by cases es with
      | nil => exact absurd rfl hes
      | cons _ _ => simp
    simp [logOf]; omega
  let W : State := { S1 with
    log := setLog S1.log k (concat (S1.log[k]!) (logOf es)),
    ledLog := S1.ledLog.with (S1.currentTerm[k]!) (concat (S1.log[k]!) (logOf es)) }
  have hb : S1.bind (atNode (nameOf i) (evLogStore ((V i).dur.log.length + 1) es)) =
      .ok (some (S1.remember W k (S1.pre k))) := by
    simp (config := { decide := true }) only [State.bind, State.logStore, hE, hn, hF, hEs, hidx, hready,
      str_beq, ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfirst, hrl]
    simp only [State.leaderAppend, hrl, hall, hpos, bne_self_eq_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  have hnew : concat (S1.log[k]!) (logOf es) = logOf ((V i).dur.log ++ es) := by
    rw [hlog]; unfold concat logOf; rw [List.map_append]
  have happ : (Write.apply (.store ((V i).dur.log.length + 1) es) (V i).dur).log = (V i).dur.log ++ es := by
    unfold Write.apply; simp
  have hout : (keepTrack S1 (S1.remember W k (S1.pre k))).log[k]! = logOf ((V i).dur.log ++ es) := by
    show (setLog S1.log k (concat (S1.log[k]!) (logOf es)))[k]! = _
    rw [get!_of (setLog_get?_self hN.2.2.2.2.2.1), hnew]
  have hXL : XLog σ i ((V i).dur.log ++ es) := Or.inr ⟨(V i).dur.term, es, by rw [hLd], hest, hlead⟩
  obtain ⟨hM1, hM2⟩ := take_dur_append hS1 hP hi es
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember W k (S1.pre k)) hE (Or.inr (Or.inl rfl)) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hn, hidx, hready,
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true, Bool.false_eq_true,
        ↓reduceIte, decide_false, ite_ok, decide_true, andM_ok_ok]
      exact ⟨_, rfl⟩)
    (by rw [get!_of hN.2.2.2.2.2.2.2.2.1]; decide)
    (fun h => h.1 hrl)
    (lmBad_ok hS1 hP hN.1 hXL hout _)
    (cepBad_ok hS1 hP hi hN.1 hM1 hM2 hout rfl rfl _)
    (Int.lt_irrefl _)
    (by rw [show (S1.remember W k (S1.pre k)).snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember W k (S1.pre k)).snap = S1.snap from rfl,
          show (S1.remember W k (S1.pre k)).base = S1.base from rfl,
          get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  have hLA : LeadApp σ i (annV V i (.store ((V i).dur.log.length + 1) es) i) := by
    rw [annV_self]; exact ⟨es, rfl, hes, hlead, hLd, hest⟩
  have hledLog : (writeSucc S1 (S1.remember W k (S1.pre k))).ledLog =
      S1.ledLog.with ((V i).dur.term : Int) (logOf ((V i).dur.log ++ es)) := by
    show S1.ledLog.with (S1.currentTerm[k]!) (concat (S1.log[k]!) (logOf es)) = _
    rw [hct, hnew]
  have hSim : Sim cfg (writeSucc S1 (S1.remember W k (S1.pre k))) σ
      (annV V i (.store ((V i).dur.log.length + 1) es)) := by
    apply sim_logWrite hS1 hN hann hrdy1 (fun _ => ⟨rfl, rfl, rfl⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      show setLog S1.log k (concat (S1.log[k]!) (logOf es)) = _
      rw [hnew, happ]
    · intro p hp
      rw [hledLog] at hp
      rcases termFn_with_mem _ _ _ _ hp with rfl | h
      · right
        refine ⟨i, (V i).dur.term, rfl, hlead, Or.inr ⟨_, es, by rw [annV_self], hLA, by rw [annV_dur], ?_⟩⟩
        show logOf ((V i).dur.log ++ es) = _
        rw [hLd]
      · exact Or.inl h
    · apply hS1.logs.annLog hann (Or.inr hLA)
      · intro _
        exact ⟨(fun mn mx h => by cases h), fun f es' _ => hLA⟩
      · intro f es' he _ p hp hp1
        simp only [Write.store.injEq] at he
        obtain ⟨_, rfl⟩ := he
        rw [hledLog] at hp
        have := termFn_with_key _ _ _ hS1.logs.ledSorted p hp hp1
        rw [this, hLd]
      · intro p hp
        rw [hledLog] at hp
        rcases termFn_with_mem _ _ _ _ hp with rfl | h
        · exact Or.inr ⟨rfl, hlead⟩
        · exact Or.inl h
      · rw [hledLog]; exact termFn_with_sorted _ _ _ hS1.logs.ledSorted
  exact ⟨_, _, hst, hSim.violated, hSim⟩

/-! ## A follower's append and truncation -/

/-- Every fact's previous index is a natural number (`FactOk`). -/
theorem Sim.prev_nonneg {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    {m : Fact} (hm : m ∈ S.msgs) : 0 ≤ m.prevLogIndex := by
  rcases hS.facts m hm with ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ |
    ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
    simp [aeFact, voteFactOf, grantFactOf, ackFactOf, preGrantFactOf]

theorem subSeq_drop_logOf (ents : RLog) (j : Nat) (hj : j < ents.length) :
    subSeq (logOf ents) ((j : Int) + 1) ((logOf ents).length : Int) = .ok (logOf (ents.drop j)) := by
  have hl : (logOf ents).length = ents.length := List.length_map _
  unfold subSeq
  rw [hl, if_neg (by omega), if_neg (by omega)]
  simp only [show ((j : Int) + 1 - 1).toNat = j by omega]
  unfold logOf
  rw [← List.map_drop, List.take_of_length_le (by simp; omega)]
  rfl

theorem storeEntries_some (s : State) (k : Nat) (m : Fact) (first : Int) (es : List HraftCheck.Entry)
    (hq1 : first > m.prevLogIndex) (hq2 : first - m.prevLogIndex ≤ m.entries.length)
    (hsub : subSeq m.entries (first - m.prevLogIndex) m.entries.length = .ok es)
    (hfirst : first = (s.log[k]!).length + 1)
    (hf : factsHas s.msgs m = true) (hty : m.type = go!"append") (hdst : m.dst = s.name k)
    (htm : m.term = s.currentTerm[k]!) (hpo : s.prevOk k m = .ok true)
    (hhf : s.hasFirst k m (first - m.prevLogIndex - 1) = .ok true) :
    s.storeEntries k m (first - m.prevLogIndex) = .ok (some { s with
      log := setLog s.log k (concat (s.log[k]!) es),
      confirmed := setConfirmed s.confirmed k { term := m.term, index := first - 1 + es.length } }) := by
  have hlen : es.length = m.entries.length - (first - m.prevLogIndex) + 1 := by
    unfold subSeq at hsub
    rw [if_neg (by omega), if_neg (by omega)] at hsub
    cases hsub
    simp only [List.length_take, List.length_drop]
    omega
  have hidx : m.prevLogIndex + m.entries.length = first - 1 + es.length := by omega
  have hq : (m.prevLogIndex + (first - m.prevLogIndex) != (s.log[k]!).length + 1) = false := by
    rw [show m.prevLogIndex + (first - m.prevLogIndex) = first by omega, hfirst]; simp
  have hd : decide (1 ≤ first - m.prevLogIndex ∧ first - m.prevLogIndex ≤ (m.entries.length : Int)) = true := by
    simp only [decide_eq_true_eq]; omega
  unfold State.storeEntries
  simp only [hf, hty, hdst, htm, hpo, hhf, hsub, hq, hd, beq_self_eq_true, bne_self_eq_false, Bool.and_self,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ev_ok_bind, ev_pure]
  rw [hidx]

/-- Raft never stores a follower's append on a leader of its term: its log is its leader log
(`ICurrent`), which the request's entries do not pass. -/
theorem fstore_not_leader {σ : PState} (hP : PInv σ) {i : SID} (hi : i ∈ σ.srvs) {prev pt lci j : Nat}
    {ents : RLog} (hae : AEok σ (σ.term i) prev pt ents lci) (hlen : (σ.log i).length = prev + j)
    (hj : j < ents.length) (hl : σ.leader (σ.term i) = some i) : False := by
  have h1 := hP.2.2.2.1 i hi hl
  have h2 := hae.2.1
  rw [← h1] at h2
  omega

/-- **`sim_logStoreFollower.law` holds.** -/
theorem sim_logStoreFollower : sim_logStoreFollower.law := by
  intro cfg S σ V i src prev pt ents lci j hS hP hi hrdy hann hrole hterm hfl hmem hae hpm hmu hj hlenj
  refine takes_of_step (fun S2 => Sim cfg S2 σ (annV V i (.store (prev + j + 1) (ents.drop j)))) hS hP ?_
  intro S1 hstar _
  obtain ⟨k0, hN0, hidx0, _, _⟩ := hS.node hi
  obtain ⟨hS1, -, ⟨l0, ms0, d0, hfr⟩, hpend⟩ := gc_reach hS hP hstar
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hm1 : aeFact src i (V i).dur.term prev pt ents lci ∈ S1.msgs :=
    hpend _ k0 hmem rfl hidx0 (by rw [get!_of hN0.2.2.2.2.2.2.2.2.2.2.2, hfl])
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have hcur := NodeV.cur_none hann
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := by rw [get!_of hN.2.2.1, hcur]
  have hrl : decide (S1.role[k]! = leader) = false := by
    rw [get!_of hN.2.2.2.2.2.2.2.2.2.1]; simpa using hrole
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hlen : (logOf (V i).dur.log).length = (V i).dur.log.length := List.length_map _
  have hname : S1.name k = nameOf i := get!_of hN.1
  have hσlog := hS1.log i hi
  have hfsp : followerStorePre σ i prev pt ents lci j :=
    ⟨hi, by rw [hterm]; exact hae, by rw [hσlog]; exact hpm, by rw [hσlog]; exact hmu, hj,
      by rw [hσlog]; exact hlenj⟩
  have hdrop : (V i).dur.log.take (prev + j) = (V i).dur.log := List.take_of_length_le (by omega)
  have happ : (Write.apply (.store (prev + j + 1) (ents.drop j)) (V i).dur).log = (V i).dur.log ++ ents.drop j := by
    unfold Write.apply; simp only [Nat.add_sub_cancel]; rw [hdrop]
  have hLM : LMok σ ((V i).dur.log ++ ents.drop j) := by
    rw [← hσlog, fs_log_eq hP hfsp]; exact LMok_take (hP.2.2.1.2.1 _) _
  let first : Int := ((prev + j + 1 : Nat) : Int)
  let W : State := { S1 with
    log := setLog S1.log k (concat (S1.log[k]!) (logOf (ents.drop j))),
    confirmed := setConfirmed S1.confirmed k
      { term := S1.currentTerm[k]!, index := first - 1 + ((logOf (ents.drop j)).length : Int) } }
  have hh : (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j))).has =
      fE ||| fFirst ||| fEntries ||| fNode := rfl
  have hE : (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j))).e_ = .ok go!"log.store" :=
    e_ok (by rw [hh]; decide) rfl
  have hn : (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j))).node_ = .ok (nameOf i) :=
    node_ok (by rw [hh]; decide) rfl
  have hF : (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j))).first_ = .ok first :=
    first_ok (by rw [hh]; decide) rfl
  have hEs : (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j))).entries_ =
      .ok (logOf (ents.drop j)) := entries_ok (by rw [hh]; decide) rfl
  have hfirst : (first != ((S1.log[k]!).length : Int) + 1) = false := by
    rw [hlog, hlen]; simp [first]; omega
  have hfirst' : first = ((S1.log[k]!).length : Int) + 1 := by rw [hlog, hlen]; simp [first]; omega
  -- every request `Storing` accepts stores the same
  have hall : ∀ m ∈ S1.msgs,
      (do
        if !(decide (m.type = go!"append") && decide (m.dst = nameOf i) && m.term == S1.currentTerm[k]! &&
            decide (first > m.prevLogIndex) && decide (first - m.prevLogIndex ≤ m.entries.length)) then
          return false
        return entriesEqual (← subSeq m.entries (first - m.prevLogIndex) m.entries.length) (logOf (ents.drop j))
        : EvalM Bool) = .ok false ∨
      ((do
        if !(decide (m.type = go!"append") && decide (m.dst = nameOf i) && m.term == S1.currentTerm[k]! &&
            decide (first > m.prevLogIndex) && decide (first - m.prevLogIndex ≤ m.entries.length)) then
          return false
        return entriesEqual (← subSeq m.entries (first - m.prevLogIndex) m.entries.length) (logOf (ents.drop j))
        : EvalM Bool) = .ok true ∧
        (S1.storeEntries k m (first - m.prevLogIndex) = .ok none ∨
          S1.storeEntries k m (first - m.prevLogIndex) = .ok (some W))) := by
    intro m hm
    have hp0 := hS1.prev_nonneg hm
    by_cases hg : (decide (m.type = go!"append") && decide (m.dst = nameOf i) && m.term == S1.currentTerm[k]! &&
        decide (first > m.prevLogIndex) && decide (first - m.prevLogIndex ≤ m.entries.length)) = true
    · have hg' := hg
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg'
      obtain ⟨⟨⟨⟨_, _⟩, htm⟩, hq1⟩, hq2⟩ := hg'
      have hsub : subSeq m.entries (first - m.prevLogIndex) m.entries.length =
          .ok ((m.entries.drop (first - m.prevLogIndex - 1).toNat).take
            (m.entries.length - (first - m.prevLogIndex) + 1).toNat) := by
        unfold subSeq; rw [if_neg (by omega), if_neg (by omega)]; rfl
      simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, ev_ok_bind, ev_pure]
      by_cases he : entriesEqual ((m.entries.drop (first - m.prevLogIndex - 1).toNat).take
          (m.entries.length - (first - m.prevLogIndex) + 1).toNat) (logOf (ents.drop j)) = true
      · right
        refine ⟨by rw [he], ?_⟩
        rw [(ev_entriesEqual_iff _ _).1 he] at hsub
        rcases storeEntries_cases S1 k m first _ hp0 hq1 hq2 hsub hfirst' with h | h
        · exact Or.inl h
        · right; rw [h, htm]
      · left; simp only [Bool.not_eq_true] at he; rw [he]
    · left
      simp only [Bool.not_eq_true] at hg
      simp only [hg, Bool.not_false, ↓reduceIte, ev_pure]
  have hok0 : (do
        if !(decide ((aeFact src i (V i).dur.term prev pt ents lci).type = go!"append") &&
            decide ((aeFact src i (V i).dur.term prev pt ents lci).dst = nameOf i) &&
            (aeFact src i (V i).dur.term prev pt ents lci).term == S1.currentTerm[k]! &&
            decide (first > (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex) &&
            decide (first - (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex ≤
              (aeFact src i (V i).dur.term prev pt ents lci).entries.length)) then
          return false
        return entriesEqual (← subSeq (aeFact src i (V i).dur.term prev pt ents lci).entries
          (first - (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex)
          (aeFact src i (V i).dur.term prev pt ents lci).entries.length) (logOf (ents.drop j))
        : EvalM Bool) = .ok true := by
    have hq : first - (prev : Int) = (j : Int) + 1 := by simp [first]; omega
    have hlenE : (logOf ents).length = ents.length := List.length_map _
    simp only [aeFact, hq, hct, beq_self_eq_true, decide_true, Bool.true_and, Bool.and_true]
    rw [subSeq_drop_logOf ents j hj]
    simp only [show decide ((j : Int) + 1 ≤ ((logOf ents).length : Int)) = true by simp [hlenE]; omega,
      Bool.and_self, ev_ok_bind, entriesEqual_refl, ev_pure]
    split
    · rename_i h; exfalso; simp [first] at h; omega
    · rfl
  have hst0 : S1.storeEntries k (aeFact src i (V i).dur.term prev pt ents lci)
      (first - (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex) = .ok (some W) := by
    have hq : first - (prev : Int) = (j : Int) + 1 := by simp [first]; omega
    have hlenE : (logOf ents).length = ents.length := List.length_map _
    have h := storeEntries_some S1 k (aeFact src i (V i).dur.term prev pt ents lci) first (logOf (ents.drop j))
      (by simp [aeFact, first]; omega) (by simp only [aeFact]; rw [hq, hlenE]; omega)
      (by simp only [aeFact]; rw [hq]; exact subSeq_drop_logOf ents j hj) hfirst'
      ((ev_factsHas_iff _ _).2 hm1) rfl (by rw [hname]; rfl) (by rw [hct]; rfl)
      (prevOk_true hlog rfl rfl hpm)
      (by simp only [aeFact]; rw [hq, show (j : Int) + 1 - 1 = (j : Int) by omega]
          exact hasFirst_true hlog rfl rfl hmu)
    rw [h]
    simp only [aeFact, W, hct]
  have hb : S1.bind (atNode (nameOf i) (evLogStore (prev + j + 1) (ents.drop j))) =
      .ok (some (S1.remember W k (S1.pre k))) := by
    simp (config := { decide := true }) only [State.bind, State.logStore, hE, hn, hF, hEs, hidx, hready,
      str_beq, ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfirst, hrl]
    rw [witnesses_eq (w := W) (m0 := aeFact src i (V i).dur.term prev pt ents lci) ?_ hm1 ?_ ?_]
    · simp only [hrl, Bool.false_eq_true, ↓reduceIte, ev_ok_bind]
    · intro m hm; exact hall m hm
    · exact hok0
    · exact hst0
  have hnew : concat (S1.log[k]!) (logOf (ents.drop j)) = logOf ((V i).dur.log ++ ents.drop j) := by
    rw [hlog]; unfold concat logOf; rw [List.map_append]
  have hout : (keepTrack S1 (S1.remember W k (S1.pre k))).log[k]! = logOf ((V i).dur.log ++ ents.drop j) := by
    show (setLog S1.log k (concat (S1.log[k]!) (logOf (ents.drop j))))[k]! = _
    rw [get!_of (setLog_get?_self hN.2.2.2.2.2.1), hnew]
  obtain ⟨hM1, hM2⟩ := take_dur_append hS1 hP hi (ents.drop j)
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember W k (S1.pre k)) hE (Or.inr (Or.inl rfl)) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hidx, hready,
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true,
        ↓reduceIte, decide_false, ite_ok, andM_ok_ok]
      exact ⟨_, rfl⟩)
    (by rw [get!_of hN.2.2.2.2.2.2.2.2.1]; decide)
    (fun h => h.1 h.2)
    (lmBad_ok hS1 hP hN.1 (Or.inl hLM) hout _)
    (cepBad_ok hS1 hP hi hN.1 hM1 hM2 hout rfl rfl _)
    (Int.lt_irrefl _)
    (by rw [show (S1.remember W k (S1.pre k)).snap = S1.snap from rfl, get!_of hN.2.2.2.2.2.2.1]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember W k (S1.pre k)).snap = S1.snap from rfl,
          show (S1.remember W k (S1.pre k)).base = S1.base from rfl,
          get!_of hN.2.2.2.2.2.2.1, get!_of hN.2.2.2.2.2.2.2.1]; decide)
    (Int.lt_irrefl _)
  have hSim : Sim cfg (writeSucc S1 (S1.remember W k (S1.pre k))) σ
      (annV V i (.store (prev + j + 1) (ents.drop j))) := by
    apply sim_logWrite hS1 hN hann hrdy1 (fun _ => ⟨rfl, rfl, rfl⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      show setLog S1.log k (concat (S1.log[k]!) (logOf (ents.drop j))) = _
      rw [hnew, happ]
    · intro p hp; exact Or.inl hp
    · apply hS1.logs.annLog hann (Or.inl (by rw [happ]; exact hLM))
      · intro h; exact absurd h hrole
      · intro f es _ hl
        rw [← hterm] at hl
        exact (fstore_not_leader hP hi (by rw [hterm]; exact hae) (by rw [hσlog]; exact hlenj) hj hl).elim
      · intro p hp; exact Or.inl hp
      · exact hS1.logs.ledSorted
  exact ⟨_, _, hst, hSim.violated, hSim⟩

theorem deleteSuffix_some (s : State) (k : Nat) (m : Fact) (frm : Int) (hp : 0 ≤ m.prevLogIndex)
    (hq1 : frm > m.prevLogIndex) (hq2 : frm - m.prevLogIndex ≤ m.entries.length) (hsnap : s.snap[k]! = [])
    (hf : factsHas s.msgs m = true) (hty : m.type = go!"append") (hdst : m.dst = s.name k)
    (htm : m.term = s.currentTerm[k]!) (hpo : s.prevOk k m = .ok true)
    (hhf : s.hasFirst k m (frm - m.prevLogIndex - 1) = .ok true)
    (hl : frm ≤ ((s.log[k]!).length : Int))
    (hconf : HraftCheck.termAt (s.log[k]!) frm ≠ HraftCheck.termAt m.entries (frm - m.prevLogIndex)) :
    s.deleteSuffix k m (frm - m.prevLogIndex) = .ok (some { s with
      log := setLog s.log k ((s.log[k]!).take (frm - 1).toNat),
      confirmed := setConfirmed s.confirmed k { term := m.term, index := frm - 1 } }) := by
  have he : m.prevLogIndex + (frm - m.prevLogIndex) = frm := by omega
  obtain ⟨e1, he1, ht1⟩ := atE_ok' (s.log[k]!) frm (by omega) hl
  obtain ⟨e2, he2, ht2⟩ := atE_ok' m.entries (frm - m.prevLogIndex) (by omega) hq2
  have hsub : subSeq (s.log[k]!) 1 (frm - 1) = .ok ((s.log[k]!).take (frm - 1).toNat) := by
    by_cases h1 : 1 > frm - 1
    · unfold subSeq; rw [if_pos h1]
      rw [show (frm - 1).toNat = 0 by omega]; simp
    · exact subSeq_take _ _ (by omega) (by omega)
  have hne : (e1.term == e2.term) = false := by rw [ht1, ht2]; simpa using hconf
  have hd : decide (1 ≤ frm - m.prevLogIndex ∧ frm - m.prevLogIndex ≤ (m.entries.length : Int)) = true := by
    simp only [decide_eq_true_eq]; omega
  unfold State.deleteSuffix
  simp only [hf, hty, hdst, htm, hpo, hhf, he, hsnap, hd, he1, he2, hne, hsub, decide_eq_true hl,
    beq_self_eq_true, bne_self_eq_false, Bool.and_self, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, ev_ok_bind, ev_pure, List.length_nil]
  have h0 : frm > ((0 : Nat) : Int) := by omega
  simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- The log delete of a follower's truncation (`sim_logDelete`), for its report `ev` (with or without
the commit field). -/
theorem sim_logDelete_core {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} {i src : SID}
    {prev pt : Nat} {ents : RLog} {lci j : Nat} (ev : Event)
    (hE : ev.e_ = .ok go!"log.delete") (hn : ev.node_ = .ok (nameOf i))
    (hFr : ev.from_ = .ok ((prev + 1 + j : Nat) : Int)) (hTo : ev.to_ = .ok (((V i).dur.log.length : Nat) : Int))
    (hS : Sim cfg S σ V) (hP : PInv σ) (hi : i ∈ σ.srvs) (hrdy : nameOf i ∈ S.ready) (hann : (V i).ann = none)
    (hterm : σ.term i = (V i).dur.term)
    (hfl : (V i).flight = some (aeFact src i (V i).dur.term prev pt ents lci))
    (hmem : aeFact src i (V i).dur.term prev pt ents lci ∈ S.msgs)
    (hae : AEok σ (V i).dur.term prev pt ents lci) (hpm : prevMatch (V i).dur.log prev pt)
    (hmu : matchedUpTo (V i).dur.log prev ents j) (hj : j < ents.length)
    (hle : prev + 1 + j ≤ (V i).dur.log.length)
    (hconf : github_com.hashicorp.raft.proto.termAt (V i).dur.log (prev + 1 + j) ≠
      github_com.hashicorp.raft.proto.termAt ents (j + 1)) :
    ∃ S', Takes S ev S' ∧ Sim cfg S' σ (annV V i (.del (prev + 1 + j) (V i).dur.log.length)) := by
  refine takes_of_step (fun S2 => Sim cfg S2 σ (annV V i (.del (prev + 1 + j) (V i).dur.log.length))) hS hP ?_
  intro S1 hstar _
  obtain ⟨k0, hN0, hidx0, _, _⟩ := hS.node hi
  obtain ⟨hS1, -, ⟨l0, ms0, d0, hfr⟩, hpend⟩ := gc_reach hS hP hstar
  obtain ⟨k, hN, hidx, _, _⟩ := hS1.node hi
  have hm1 : aeFact src i (V i).dur.term prev pt ents lci ∈ S1.msgs :=
    hpend _ k0 hmem rfl hidx0 (by rw [get!_of hN0.2.2.2.2.2.2.2.2.2.2.2, hfl])
  have hrdy1 : nameOf i ∈ S1.ready := by rw [hfr]; exact hrdy
  have hready : S1.ready.has (nameOf i) = true := by simp [SSet.has, hrdy1]
  have hcur := NodeV.cur_none hann
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := by rw [get!_of hN.2.2.1, hcur]
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hlen : (logOf (V i).dur.log).length = (V i).dur.log.length := List.length_map _
  have hlenE : (logOf ents).length = ents.length := List.length_map _
  have hname : S1.name k = nameOf i := get!_of hN.1
  have hj0 : S1.junk[k]! = 0 := get!_of hN.2.2.2.2.2.2.2.2.1
  have hb0 : S1.base[k]! = 0 := get!_of hN.2.2.2.2.2.2.2.1
  have hsn : S1.snap[k]! = [] := get!_of hN.2.2.2.2.2.2.1
  have hσlog := hS1.log i hi
  have htp : truncatePre σ i prev pt ents lci j :=
    ⟨hi, by rw [hterm]; exact hae, by rw [hσlog]; exact hpm, by rw [hσlog]; exact hmu, hj,
      by rw [hσlog]; exact hle, by rw [hσlog]; exact hconf⟩
  have hge := tr_ge_two hP htp
  have hgt := tr_gt_dur hP htp
  let frm : Int := ((prev + 1 + j : Nat) : Int)
  let W : State := { S1 with
    log := setLog S1.log k ((S1.log[k]!).take (frm - 1).toNat),
    confirmed := setConfirmed S1.confirmed k { term := S1.currentTerm[k]!, index := frm - 1 } }
  have hall : ∀ m ∈ S1.msgs,
      (pure (decide (m.type = go!"append") && decide (m.dst = nameOf i) && m.term == S1.currentTerm[k]! &&
          decide (frm > m.prevLogIndex) && decide (frm - m.prevLogIndex ≤ m.entries.length)) : EvalM Bool) =
        .ok false ∨
      ((pure (decide (m.type = go!"append") && decide (m.dst = nameOf i) && m.term == S1.currentTerm[k]! &&
          decide (frm > m.prevLogIndex) && decide (frm - m.prevLogIndex ≤ m.entries.length)) : EvalM Bool) =
        .ok true ∧
        (S1.deleteSuffix k m (frm - m.prevLogIndex) = .ok none ∨
          S1.deleteSuffix k m (frm - m.prevLogIndex) = .ok (some W))) := by
    intro m hm
    have hp0 := hS1.prev_nonneg hm
    by_cases hg : (decide (m.type = go!"append") && decide (m.dst = nameOf i) && m.term == S1.currentTerm[k]! &&
        decide (frm > m.prevLogIndex) && decide (frm - m.prevLogIndex ≤ m.entries.length)) = true
    · have hg' := hg
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg'
      obtain ⟨⟨⟨⟨_, _⟩, htm⟩, hq1⟩, hq2⟩ := hg'
      right
      refine ⟨by rw [hg]; rfl, ?_⟩
      rcases deleteSuffix_cases S1 k m frm hp0 hq1 hq2 hsn with h | h
      · exact Or.inl h
      · right; rw [h, htm]
    · left
      simp only [Bool.not_eq_true] at hg
      rw [hg]; rfl
  have hq : frm - (prev : Int) = (j : Int) + 1 := by simp [frm]; omega
  have hok0 : (pure (decide ((aeFact src i (V i).dur.term prev pt ents lci).type = go!"append") &&
      decide ((aeFact src i (V i).dur.term prev pt ents lci).dst = nameOf i) &&
      (aeFact src i (V i).dur.term prev pt ents lci).term == S1.currentTerm[k]! &&
      decide (frm > (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex) &&
      decide (frm - (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex ≤
        (aeFact src i (V i).dur.term prev pt ents lci).entries.length)) : EvalM Bool) = .ok true := by
    have e : (decide ((aeFact src i (V i).dur.term prev pt ents lci).type = go!"append") &&
        decide ((aeFact src i (V i).dur.term prev pt ents lci).dst = nameOf i) &&
        (aeFact src i (V i).dur.term prev pt ents lci).term == S1.currentTerm[k]! &&
        decide (frm > (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex) &&
        decide (frm - (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex ≤
          (aeFact src i (V i).dur.term prev pt ents lci).entries.length)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨⟨⟨rfl, rfl⟩, ?_⟩, ?_⟩, ?_⟩
      · show ((V i).dur.term : Int) = _; rw [hct]
      · show frm > (prev : Int); simp [frm]; omega
      · show frm - (prev : Int) ≤ ((logOf ents).length : Int); rw [hq, hlenE]; omega
    rw [e]; rfl
  have hst0 : S1.deleteSuffix k (aeFact src i (V i).dur.term prev pt ents lci)
      (frm - (aeFact src i (V i).dur.term prev pt ents lci).prevLogIndex) = .ok (some W) := by
    have h := deleteSuffix_some S1 k (aeFact src i (V i).dur.term prev pt ents lci) frm (by simp [aeFact])
      (by simp [aeFact, frm]; omega) (by simp only [aeFact]; rw [hq, hlenE]; omega) hsn
      ((ev_factsHas_iff _ _).2 hm1) rfl (by rw [hname]; rfl) (by rw [hct]; rfl)
      (prevOk_true hlog rfl rfl hpm)
      (by simp only [aeFact]; rw [hq, show (j : Int) + 1 - 1 = (j : Int) by omega]
          exact hasFirst_true hlog rfl rfl hmu)
      (by rw [hlog, hlen]; simp [frm]; omega)
      (by
        simp only [aeFact]
        rw [hq, hlog, show frm = (((prev + 1 + j : Nat)) : Int) from rfl, termAt_logOf]
        have := termAt_logOf ents (j + 1)
        push_cast at this ⊢
        rw [this]
        exact_mod_cast hconf)
    rw [h]
    simp only [aeFact, W, hct]
  obtain ⟨suf, hsuf⟩ : ∃ suf, subSeq (S1.log[k]!) frm ((S1.log[k]!).length : Int) = .ok suf := by
    unfold subSeq
    rw [if_neg (by rw [hlog, hlen]; simp [frm]; omega), if_neg (by simp [frm]; omega)]
    exact ⟨_, rfl⟩
  have hFr' : ev.from_ = .ok frm := hFr
  have hTo' : ev.to_ = .ok ((S1.log[k]!).length : Int) := by rw [hTo, hlog, hlen]
  have hc1 : decide (S1.junk[k]! > 0) = false := by rw [hj0]; rfl
  have hc2 : decide (S1.junk[k]! ≤ 0) = true := by rw [hj0]; rfl
  have hc3 : decide (((S1.log[k]!).length : Int) ≤ S1.base[k]!) = false := by
    rw [hb0, hlog, hlen]; exact decide_eq_false (by omega)
  have hc4 : decide (frm ≤ S1.base[k]! + 1) = false := by rw [hb0]; simp [frm]; omega
  have hc5 : decide (frm > S1.base[k]!) = true := by rw [hb0]; simp [frm]; omega
  have hb : ∃ pre, S1.bind ev = .ok (some (S1.remember W k pre)) := by
    simp (config := { decide := true }) only [State.bind, State.logDelete, hE, hn, hFr', hTo', hidx, hready,
      str_beq, ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc1, hc2, hc3, hc4, hc5,
      andM_false, andM_true, beq_self_eq_true, hsuf]
    rw [witnesses_eq (w := W) (m0 := aeFact src i (V i).dur.term prev pt ents lci) ?_ hm1 ?_ ?_]
    · simp; exact ⟨_, rfl⟩
    · intro m hm; exact hall m hm
    · exact hok0
    · exact hst0
  obtain ⟨pre, hb⟩ := hb
  have hnew : (S1.log[k]!).take (frm - 1).toNat = logOf ((V i).dur.log.take (prev + j)) := by
    rw [hlog, show (frm - 1).toNat = prev + j by simp [frm]; omega]
    unfold logOf; rw [List.map_take]
  have happ : (Write.apply (.del (prev + 1 + j) (V i).dur.log.length) (V i).dur).log =
      (V i).dur.log.take (prev + j) := by
    unfold Write.apply; simp only [show prev + 1 + j - 1 = prev + j by omega]
  have hout : (keepTrack S1 (S1.remember W k pre)).log[k]! = logOf ((V i).dur.log.take (prev + j)) := by
    show (setLog S1.log k ((S1.log[k]!).take (frm - 1).toNat))[k]! = _
    rw [get!_of (setLog_get?_self hN.2.2.2.2.2.1), hnew]
  have hLM : LMok σ ((V i).dur.log.take (prev + j)) := by
    rw [← hσlog]; exact LMok_take (hP.2.2.1.1 i hi).1 _
  have hdl := dur_le_log hP hi
  have hM1 : (σ.srv i).dur.1 ≤ ((V i).dur.log.take (prev + j)).length := by
    simp only [List.length_take]; omega
  have hM2 : ((V i).dur.log.take (prev + j)).take (σ.srv i).dur.1 = (V i).dur.log.take (σ.srv i).dur.1 := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨notes, hst⟩ := step_write (ns := S1.remember W k pre) hE (Or.inr (Or.inr rfl)) hn hidx hb
    (by
      simp (config := { decide := true }) only [State.notes, State.electing, hE, hidx, hready, hFr', hTo',
        replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true,
        ↓reduceIte, decide_false, ite_ok, andM_ok_ok]
      exact ⟨_, rfl⟩)
    (by rw [hj0]; decide)
    (fun h => h.1 h.2)
    (lmBad_ok hS1 hP hN.1 (Or.inl hLM) hout _)
    (cepBad_ok hS1 hP hi hN.1 hM1 hM2 hout rfl rfl _)
    (Int.lt_irrefl _)
    (by rw [show (S1.remember W k pre).snap = S1.snap from rfl, hsn]
        exact ev_isPrefix_nil _)
    (entriesEqual_refl _)
    (by rw [show (S1.remember W k pre).snap = S1.snap from rfl,
          show (S1.remember W k pre).base = S1.base from rfl, hsn, hb0]; decide)
    (Int.lt_irrefl _)
  have hSim : Sim cfg (writeSucc S1 (S1.remember W k pre)) σ
      (annV V i (.del (prev + 1 + j) (V i).dur.log.length)) := by
    apply sim_logWrite hS1 hN hann hrdy1 (fun _ => ⟨rfl, rfl, rfl⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      show setLog S1.log k ((S1.log[k]!).take (frm - 1).toNat) = _
      rw [hnew, happ]
    · intro p hp; exact Or.inl hp
    · apply hS1.logs.annLog hann (Or.inl (by rw [happ]; exact hLM))
      · intro hrole
        exfalso
        obtain ⟨_, hl, hd⟩ := hS1.leaderOk i hi hrole
        rw [hcur] at hl hd
        have := ae_slice_term hae (x := j + 1) (by omega) (by omega)
        rw [← hd, show prev + (j + 1) = prev + 1 + j by omega] at this
        exact hconf this.symm
      · intro f es h; cases h
      · intro p hp; exact Or.inl hp
      · exact hS1.logs.ledSorted
  exact ⟨_, _, hst, hSim.violated, hSim⟩

/-- **`sim_logDelete.law` holds.** -/
theorem sim_logDelete : sim_logDelete.law := by
  intro cfg S σ V i src prev pt ents lci j commit hS hP hi hrdy hann hterm hfl hmem hae hpm hmu hj hle hconf
  cases commit with
  | none =>
    have hh : (atNode (nameOf i) (evLogDelete (prev + 1 + j) (V i).dur.log.length 1)).has =
        fE ||| fFrom ||| fTo ||| fFirst ||| fNode := rfl
    exact sim_logDelete_core _ (e_ok (by rw [hh]; decide) rfl) (node_ok (by rw [hh]; decide) rfl)
      (from_ok (by rw [hh]; decide) rfl) (to_ok (by rw [hh]; decide) rfl) hS hP hi hrdy hann hterm hfl hmem
      hae hpm hmu hj hle hconf
  | some c =>
    have hh : (atNode (nameOf i) { evLogDelete (prev + 1 + j) (V i).dur.log.length 1 with
        has := (evLogDelete (prev + 1 + j) (V i).dur.log.length 1).has ||| fCommit, commit := c }).has =
        fE ||| fFrom ||| fTo ||| fFirst ||| fCommit ||| fNode := rfl
    exact sim_logDelete_core _ (e_ok (by rw [hh]; decide) rfl) (node_ok (by rw [hh]; decide) rfl)
      (from_ok (by rw [hh]; decide) rfl) (to_ok (by rw [hh]; decide) rfl) hS hP hi hrdy hann hterm hfl hmem
      hae hpm hmu hj hle hconf

/-! ## The write made -/

/-- A fact true of the protocol stays true as its history grows. -/
theorem FactOk_grows {σ σ' : PState} (hG : Grows σ σ') {m : Fact} (h : FactOk σ m) : FactOk σ' m := by
  have hG' := hG
  obtain ⟨hsrv, -, hlead, -, -, hvote, hack, -⟩ := hG'
  rcases h with ⟨src, dst, T, prev, pt, ents, lci, rfl, hl, hd, hae⟩ | ⟨c, T, li, lt, rfl, hc⟩ |
    ⟨j, c, T, rfl, L, b, hv⟩ | ⟨j, ℓ, T, k, rfl, hl, ha⟩ | ⟨i, j, rfl, hj, T, hl⟩ | ⟨c, T, li, lt, rfl, hc⟩ |
    ⟨j, c, T, rfl, hj, hc⟩
  · exact Or.inl ⟨src, dst, T, prev, pt, ents, lci, rfl, hlead _ _ hl, hsrv ▸ hd,
      AEok_grows σ σ' T prev pt ents lci hG hae⟩
  · exact Or.inr (Or.inl ⟨c, T, li, lt, rfl, hsrv ▸ hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, c, T, rfl, L, b, hvote _ _ _ hv⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, ℓ, T, k, rfl, hlead _ _ hl, hack _ _ _ ha⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, hsrv ▸ hj, T, hlead _ _ hl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, T, li, lt, rfl, hsrv ▸ hc⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, c, T, rfl, hsrv ▸ hj, hsrv ▸ hc⟩)))))

/-- **A leader's announced append, made**: its term's leader log is its new log (raft's
`leaderAppend`; the step cannot have left the leader log as it was, `σ'`'s logs being log-matching). -/
theorem leadApp_made {σ σ' : PState} (hP' : PInv σ') {i : SID} (hi' : i ∈ σ'.srvs) {v : NodeV} {w : Write}
    (hLA : LeadApp σ i v) (hw : v.ann = some w) (hlog' : σ'.log i = (w.apply v.dur).log)
    (hllog : σ'.llog v.dur.term = σ.llog v.dur.term ∨
      ∃ f es, w = .store f es ∧ σ'.llog v.dur.term = σ.llog v.dur.term ++ es) :
    σ'.llog v.dur.term = (w.apply v.dur).log := by
  obtain ⟨es, ha, hes, _, hd, hest⟩ := hLA
  rw [ha] at hw
  cases hw
  have happ : (Write.apply (.store (v.dur.log.length + 1) es) v.dur).log = σ.llog v.dur.term ++ es := by
    unfold Write.apply; simp only [Nat.add_sub_cancel]; rw [List.take_of_length_le (Nat.le_refl _), hd]
  rw [happ]
  rcases hllog with h | ⟨f, es', he, h⟩
  · exfalso
    have hLM := (hP'.2.2.1.1 i hi').1
    rw [hlog', happ] at hLM
    have hlen : 0 < es.length := by
      cases es with
      | nil => exact absurd rfl hes
      | cons _ _ => simp
    have hp1 : 1 ≤ (σ.llog v.dur.term).length + 1 := by omega
    have hp2 : (σ.llog v.dur.term).length + 1 ≤ (σ.llog v.dur.term ++ es).length := by simp; omega
    have ht := (LMok_termAt hLM hp1 hp2).1
    rw [termAt_append_right _ _ _ (by omega), show (σ.llog v.dur.term).length + 1 - (σ.llog v.dur.term).length = 1 by omega,
      termAt_of_terms hest (Nat.le_refl 1) (by omega), h] at ht
    omega
  · simp only [Write.store.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact h

theorem madeV_self (V : SID → NodeV) (i : SID) : madeV V i i = { V i with dur := (V i).cur, ann := none } := by
  unfold madeV; exact upd_self _ _ _

theorem madeV_ne (V : SID → NodeV) {i j : SID} (h : j ≠ i) : madeV V i j = V j := by
  unfold madeV; exact upd_ne _ _ h

theorem madeV_cur (V : SID → NodeV) (i j : SID) : (madeV V i j).cur = (V j).cur := by
  by_cases h : j = i
  · subst h; rw [madeV_self]; rfl
  · rw [madeV_ne _ h]

theorem madeV_role (V : SID → NodeV) (i j : SID) : (madeV V i j).role = (V j).role := by
  by_cases h : j = i
  · subst h; rw [madeV_self]
  · rw [madeV_ne _ h]

/-- **`sim_made.law` holds.** -/
theorem sim_made : sim_made.law := by
  intro cfg S σ σ' V i w hS hP' hi hann hG hlog' hoth hterm' hvterm' hllog hvotes' hvt
  have hG' := hG
  obtain ⟨hsrv, -, hlead, hllg, -, hvote, -, hcom, hC, -, hdurg, -, -, -, -⟩ := hG'
  have hi' : i ∈ σ'.srvs := hsrv ▸ hi
  have hcurw : (V i).cur = w.apply (V i).dur := by unfold NodeV.cur Dur.after; rw [hann]
  have hll_other : ∀ T ℓ, σ.leader T = some ℓ → ℓ ≠ i → σ'.llog T = σ.llog T := by
    intro T ℓ hl hne
    rcases hllog T with h | ⟨h1, _⟩
    · exact h
    · rw [hl] at h1; exact absurd (Option.some.inj h1) hne
  have hLA : ∀ j, j ≠ i → LeadApp σ j (V j) → LeadApp σ' j (V j) := by
    intro j hj ⟨es, ha, hes, hl, hd, hest⟩
    exact ⟨es, ha, hes, hlead _ _ hl, by rw [hd, hll_other _ _ hl hj], hest⟩
  have hLAi : LeadApp σ i (V i) → σ'.llog (V i).dur.term = (w.apply (V i).dur).log := by
    intro hl
    apply leadApp_made hP' hi' hl hann hlog'
    rcases hllog (V i).dur.term with h | ⟨_, _, f, es, he, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨f, es, he, h⟩
  have hvsub : ∀ T, σ.llog T <+: σ'.llog T := fun T => (hllg T).1
  refine {
    cfg := by rw [hsrv]; exact hS.cfg
    nodes := ?_
    log := ?_
    term := ?_
    facts := fun m hm => FactOk_grows hG (hS.facts m hm)
    leaders := ?_
    votes := ?_
    ledLog := ?_
    chain := ?_
    termLen := ?_
    viol := hS.viol
    leaderOk := ?_
    srvLen := ?_
    voteRec := ?_
    tn := hS.tn
    logs := ?_ }
  · intro j hj
    rw [hsrv] at hj
    obtain ⟨k, hN⟩ := hS.nodes j hj
    refine ⟨k, ?_⟩
    by_cases hji : j = i
    · subst hji
      obtain ⟨a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN
      rw [madeV_self]
      exact ⟨a1, Or.inr rfl, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    · rw [madeV_ne _ hji]; exact hN
  · intro j hj
    rw [hsrv] at hj
    by_cases hji : j = i
    · subst hji; rw [madeV_self, hlog', hcurw]
    · rw [madeV_ne _ hji]
      show (σ'.srv j).log = _
      rw [hoth j hji]; exact hS.log j hj
  · intro j hj
    rw [hsrv] at hj
    by_cases hji : j = i
    · subst hji; rw [madeV_self, hcurw]; exact ⟨hterm', hvterm'⟩
    · rw [madeV_ne _ hji]
      show (σ'.srv j).term ≤ _ ∧ _
      rw [hoth j hji]; exact hS.term j hj
  · intro l hl
    obtain ⟨ℓ, T, h1, h2⟩ := hS.leaders l hl
    exact ⟨ℓ, T, h1, hlead _ _ h2⟩
  · intro v hv
    obtain ⟨j, c, T, h1, h2⟩ := hS.votes v hv
    refine ⟨j, c, T, h1, ?_⟩
    rcases h2 with ⟨L, b, h⟩ | ⟨ha, hc, hn⟩
    · exact Or.inl ⟨L, b, hvote _ _ _ h⟩
    · by_cases hji : j = i
      · subst hji
        rw [hann] at ha
        cases ha
        obtain ⟨L, b, h⟩ := hvt T rfl
        rw [hc] at h
        exact Or.inl ⟨L, b, h⟩
      · rw [madeV_ne _ hji]
        exact Or.inr ⟨ha, hc, hvotes' j T hji hn⟩
  · intro p hp
    obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp
    refine ⟨ℓ, T, h1, hlead _ _ h2, ?_⟩
    by_cases hli : ℓ = i
    · subst hli
      left
      rcases h3 with h3 | ⟨f, es, ha, hla, ht, he⟩
      · rcases hllog T with h | ⟨_, hT, f, es, hw, h⟩
        · rw [h]; exact h3
        · subst hT
          rw [hw] at hann
          have := hS.logs.ledAnn ℓ hi f es hann h2 p hp h1
          rw [h, this]
      · rw [← ht, hLAi hla, he, ← ht]
        obtain ⟨es', ha', _, _, hd, _⟩ := hla
        rw [ha] at ha'
        simp only [Option.some.injEq, Write.store.injEq] at ha'
        obtain ⟨rfl, rfl⟩ := ha'
        rw [hann] at ha
        simp only [Option.some.injEq] at ha
        subst ha
        simp only [Write.apply, Nat.add_sub_cancel, List.take_length, hd]
    · rw [madeV_ne _ hli, hll_other _ _ h2 hli]
      rcases h3 with h3 | ⟨f, es, ha, hla, ht, he⟩
      · exact Or.inl h3
      · exact Or.inr ⟨f, es, ha, hLA ℓ hli hla, ht, he⟩
  · obtain ⟨L, h1, h2⟩ := hS.chain
    exact ⟨L, h1, h2.trans hC⟩
  · intro x hx
    obtain ⟨h1, T0, k', p, h2, h3, h4⟩ := hS.termLen x hx
    exact ⟨h1, T0, k', p, h2, h3, hcom _ _ _ h4⟩
  · intro j hj hrole
    rw [hsrv] at hj
    rw [madeV_role] at hrole
    obtain ⟨h1, h2, h3⟩ := hS.leaderOk j hj hrole
    rw [madeV_cur]
    refine ⟨h1, hlead _ _ h2, ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [madeV_self]
      show (V j).cur.log = _
      rw [hcurw]
      rw [hcurw] at h2 h3
      obtain ⟨hdel, hst⟩ := hS.logs.annLead j hj hrole w hann
      cases w with
      | store f es => exact (hLAi (hst f es rfl)).symm
      | del mn mx => exact absurd rfl (hdel mn mx)
      | term t =>
        show (V j).dur.log = σ'.llog t
        rcases hllog t with h | ⟨_, _, f, es, hw, _⟩
        · rw [h]; exact h3
        · cases hw
      | vterm t =>
        show (V j).dur.log = σ'.llog (V j).dur.term
        rcases hllog (V j).dur.term with h | ⟨_, _, f, es, hw, _⟩
        · rw [h]; exact h3
        · cases hw
      | vcand c =>
        show (V j).dur.log = σ'.llog (V j).dur.term
        rcases hllog (V j).dur.term with h | ⟨_, _, f, es, hw, _⟩
        · rw [h]; exact h3
        · cases hw
    · rw [madeV_ne _ hji, hll_other _ _ h2 hji]; exact h3
  · intro j hj k hk
    rw [hsrv] at hj
    obtain ⟨n, h1, h2, h3⟩ := hS.srvLen j hj k hk
    exact ⟨n, h1, h2, Nat.le_trans h3 (hdurg j)⟩
  · intro j hj
    rw [hsrv] at hj
    rw [madeV_cur]; exact hS.voteRec j hj
  · exact {
      lm := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          left
          rw [madeV_cur, hcurw, ← hlog']
          exact (hP'.2.2.1.1 j hj).1
        · rw [hsrv] at hj
          rw [madeV_ne _ hji]
          rcases hS.logs.lm j hj with h | h
          · exact Or.inl (LMok_mono hvsub h)
          · exact Or.inr (hLA j hji h)
      annLead := by
        intro j hj hrole w' hw'
        rw [hsrv] at hj
        by_cases hji : j = i
        · subst hji; rw [madeV_self] at hw'; cases hw'
        · rw [madeV_ne _ hji] at hrole hw' ⊢
          obtain ⟨a, b⟩ := hS.logs.annLead j hj hrole w' hw'
          exact ⟨a, fun f es e => hLA j hji (b f es e)⟩
      ledAnn := by
        intro ℓ hℓ f es hw' hl p hp hp1
        rw [hsrv] at hℓ
        by_cases hli : ℓ = i
        · subst hli; rw [madeV_self] at hw'; cases hw'
        · rw [madeV_ne _ hli] at hw' hl hp1 ⊢
          obtain ⟨ℓ', T, e1, e2, _⟩ := hS.ledLog p hp
          rw [hp1] at e1
          have eT : (V ℓ).dur.term = T := by exact_mod_cast e1
          rw [eT] at hl ⊢
          rw [hlead _ _ e2] at hl
          have := Option.some.inj hl
          subst this
          rw [hll_other _ _ e2 hli]
          rw [← eT] at e2 ⊢
          exact hS.logs.ledAnn ℓ' hℓ f es hw' e2 p hp hp1
      ledSorted := hS.logs.ledSorted }

/-! ## The boot -/

theorem track_boot {S ns : State} {ev : Event} {n : Str} {k : Nat}
    (hrec : S.commitRecOf n ev = .ok {}) (hk : S.idx n = .ok k) (he : ev.e_ = .ok go!"boot")
    (hlog : ns.log[k]! = S.log[k]!) (hrole : ns.role[k]! = S.role[k]!) (hsnap : ns.snap[k]! = [])
    (hsnapS : S.snap[k]! = []) (hbase : ns.base[k]! = 0) :
    S.track ns n ev =
      .ok { ns with chain := S.chain, termLen := S.termLen, srvLen := S.srvLen, viol := S.viol } := by
  have hf : (go!"boot" == go!"fsm.apply") = false := by decide
  have hb : (go!"boot" == go!"boot") = true := by decide
  unfold State.track State.trackOut State.trackViol State.commitSafetyBad State.stateMachineSafetyBad
    State.leaderCompletenessBad State.logMatchingBad State.committedEntriesPreservedBad violAdd
  simp only [hrec, hk, he, hf, hb, hlog, hrole, hsnap, hsnapS, hbase, isPrefix_nil,
    entriesEqual_self, HraftCheck.andM, HraftCheck.notM, bind, Except.bind, pure, Except.pure,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, decide_false, gt_iff_lt, List.foldl,
    List.length_nil, Int.natCast_zero, bne, Bool.not_and_self, Int.lt_irrefl, decide_false]
  all_goals try rfl

theorem term_ok' {ev : Event} (h : ev.has &&& fTerm ≠ 0) (hb : ev.bad = 0) : ev.term_ = .ok ev.term := by
  simp [Event.term_, need_ok h hb]
theorem voteTerm_ok {ev : Event} (h : ev.has &&& fVoteTerm ≠ 0) (hb : ev.bad = 0) :
    ev.voteTerm_ = .ok ev.voteTerm := by
  simp [Event.voteTerm_, need_ok h hb]
theorem voteFor_ok {ev : Event} (h : ev.has &&& fVoteFor ≠ 0) (hb : ev.bad = 0) :
    ev.voteFor_ = .ok ev.voteFor := by
  simp [Event.voteFor_, need_ok h hb]
theorem lastIndex_ok {ev : Event} (h : ev.has &&& fLastIndex ≠ 0) (hb : ev.bad = 0) :
    ev.lastIndex_ = .ok ev.lastIndex := by
  simp [Event.lastIndex_, need_ok h hb]
theorem lastTerm_ok {ev : Event} (h : ev.has &&& fLastTerm ≠ 0) (hb : ev.bad = 0) :
    ev.lastTerm_ = .ok ev.lastTerm := by
  simp [Event.lastTerm_, need_ok h hb]
theorem snapIndex_ok {ev : Event} (h : ev.has &&& fSnapIndex ≠ 0) (hb : ev.bad = 0) :
    ev.snapIndex_ = .ok ev.snapIndex := by
  simp [Event.snapIndex_, need_ok h hb]
theorem snapTerm_ok {ev : Event} (h : ev.has &&& fSnapTerm ≠ 0) (hb : ev.bad = 0) :
    ev.snapTerm_ = .ok ev.snapTerm := by
  simp [Event.snapTerm_, need_ok h hb]
theorem firstIndex_ok {ev : Event} (h : ev.has &&& fFirstIndex ≠ 0) (hb : ev.bad = 0) :
    ev.firstIndex_ = .ok ev.firstIndex := by
  simp [Event.firstIndex_, need_ok h hb]

theorem mem_setRemove {s : SSet} {x y : Str} (h : y ∈ setRemove s x) : y ∈ s := by
  unfold setRemove at h
  split at h
  · exact h
  · exact (List.mem_filter.1 h).1

theorem setPending_get?_self {l : List (Option Fact)} {k : Nat} {v w : Option Fact} (h : l[k]? = some w) :
    (setPending l k v)[k]? = some v := by
  unfold setPending; rw [setAt_nat]; exact set_get?_self h

theorem setPending_get?_ne (l : List (Option Fact)) {k j : Nat} (v : Option Fact) (h : j ≠ k) :
    (setPending l k v)[j]? = l[j]? := by
  unfold setPending; rw [setAt_nat]; exact set_get?_ne _ _ h

/-- **`sim_boot.law` holds** (with the node's request in flight none: before its boot the node
received nothing, and `Replied` clears `pending` at a boot, B 596). -/
theorem sim_boot' (cfg : Config) (S : State) (σ : PState) (V : SID → NodeV) (i : SID)
    (hS : Sim cfg S σ V) (hP : PInv σ) (hi : i ∈ σ.srvs) (hnr : nameOf i ∉ S.ready)
    (hne : (V i).dur.log ≠ []) (hfl : (V i).flight = none) :
    ∃ S', Takes S (atNode (nameOf i) (evBoot (V i).dur.term (V i).dur.vterm (nameOf (V i).dur.vcand) 1
        (V i).dur.log.length (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log))) S' ∧
      Sim cfg S' σ V ∧ nameOf i ∈ S'.ready := by
  refine takes_of_step (fun S2 => Sim cfg S2 σ V ∧ nameOf i ∈ S2.ready) hS hP ?_
  intro S1 hstar _
  obtain ⟨hS1, -, ⟨l0, ms0, d0, hfr⟩, -⟩ := gc_reach hS hP hstar
  obtain ⟨k, hN, hidx, hpos, _⟩ := hS1.node hi
  have hnr1 : nameOf i ∉ S1.ready := by rw [hfr]; exact hnr
  have hann : (V i).ann = none := by
    rcases hN.2.1 with h | h
    · exact absurd h hnr1
    · exact h
  have hcur := NodeV.cur_none hann
  have hready : S1.ready.has (nameOf i) = false := by simpa [SSet.has] using hnr1
  have hct : S1.currentTerm[k]! = ((V i).dur.term : Int) := by rw [get!_of hN.2.2.1, hcur]
  have hvt : S1.voteTerm[k]! = ((V i).dur.vterm : Int) := by rw [get!_of hN.2.2.2.1, hcur]
  have hvf : S1.voteFor[k]! = nameOf (V i).dur.vcand := by rw [get!_of hN.2.2.2.2.1, hcur]
  have hlog : S1.log[k]! = logOf (V i).dur.log := by rw [get!_of hN.2.2.2.2.2.1, hcur]
  have hsn : S1.snap[k]! = [] := get!_of hN.2.2.2.2.2.2.1
  have hb0 : S1.base[k]! = 0 := get!_of hN.2.2.2.2.2.2.2.1
  have hj0 : S1.junk[k]! = 0 := get!_of hN.2.2.2.2.2.2.2.2.1
  have hlen : (logOf (V i).dur.log).length = (V i).dur.log.length := List.length_map _
  have hpos' : 0 < (V i).dur.log.length := by
    cases h : (V i).dur.log with
    | nil => exact absurd h hne
    | cons _ _ => simp
  -- the report's fields
  have hh : (atNode (nameOf i) (evBoot (V i).dur.term (V i).dur.vterm (nameOf (V i).dur.vcand) 1
      (V i).dur.log.length (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log))).has =
      fE ||| fTerm ||| fVoteTerm ||| fVoteFor ||| fFirstIndex ||| fLastIndex ||| fLastTerm |||
        fSnapIndex ||| fSnapTerm ||| fNode := rfl
  generalize hev : atNode (nameOf i) (evBoot (V i).dur.term (V i).dur.vterm (nameOf (V i).dur.vcand) 1
      (V i).dur.log.length (github_com.hashicorp.raft.proto.lastTerm (V i).dur.log)) = ev at hh
  have hbad : ev.bad = 0 := by rw [← hev]; rfl
  have hE : ev.e_ = .ok go!"boot" := by rw [e_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hn : ev.node_ = .ok (nameOf i) := by rw [node_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hT : ev.term_ = .ok ((V i).dur.term : Int) := by rw [term_ok' (by rw [hh]; decide) hbad, ← hev]; rfl
  have hVT : ev.voteTerm_ = .ok ((V i).dur.vterm : Int) := by
    rw [voteTerm_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hVF : ev.voteFor_ = .ok (nameOf (V i).dur.vcand) := by
    rw [voteFor_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hLI : ev.lastIndex_ = .ok ((V i).dur.log.length : Int) := by
    rw [lastIndex_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hLT : ev.lastTerm_ = .ok ((github_com.hashicorp.raft.proto.lastTerm (V i).dur.log : Nat) : Int) := by
    rw [lastTerm_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hSI : ev.snapIndex_ = .ok 0 := by rw [snapIndex_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hST : ev.snapTerm_ = .ok 0 := by rw [snapTerm_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hFI : ev.firstIndex_ = .ok 1 := by rw [firstIndex_ok (by rw [hh]; decide) hbad, ← hev]; rfl
  have hhSI : ev.has_ fSnapIndex = true := by unfold Event.has_; rw [hh]; decide
  have hhFI : ev.has_ fFirstIndex = true := by unfold Event.has_; rw [hh]; decide
  have hrecov : S1.recovered k ev (S1.currentTerm[k]!) (S1.voteTerm[k]!) (S1.voteFor[k]!) (S1.log[k]!)
      (S1.snap[k]!) (S1.base[k]!) = .ok true := by
    rw [hct, hvt, hvf, hlog, hsn, hb0]
    unfold State.recovered recoveredHead State.recoveredTail bootSnapIndex bootSnapTerm bootFirst effLog
    simp only [hT, hVT, hVF, hLI, hLT, hSI, hST, hFI, hhSI, hhFI, hj0, ev_ok_bind, ev_pure, ↓reduceIte,
      bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, List.length_nil, andM_false, andM_true]
    have e3 : HraftCheck.termAt (logOf (V i).dur.log) ((logOf (V i).dur.log).length) =
        ((github_com.hashicorp.raft.proto.lastTerm (V i).dur.log : Nat) : Int) := lastTerm_logOf _
    have hc : ¬ ((0 : Int) ≥ ((V i).dur.log.length : Int)) := by omega
    have e4 := termAt_logOf (V i).dur.log (V i).dur.log.length
    simp [hc, hlen, e3, e4, HraftCheck.andM, HraftCheck.orM, hne, github_com.hashicorp.raft.proto.lastTerm]
  let R : State := { S1 with ready := setAdd S1.ready (nameOf i) }
  have hb : S1.bind ev = .ok (some R) := by
    simp (config := { decide := true }) only [State.bind, State.boot, hE, hn, hready, hLI, hidx, str_beq,
      ev_ok_bind, ev_pure, Bool.not_false, ↓reduceIte, hrecov, Bool.not_true, Bool.false_eq_true]
    have e : (((V i).dur.log.length : Int) ≥ 1) = True := by simp; omega
    simp only [e, ↓reduceIte]
    rfl
  have hrep : S1.replied R ev = .ok { R with pending := setPending S1.pending k none } := by
    simp (config := { decide := true }) only [State.replied, State.repliedDone, State.repliedPending, hE, hn,
      hpos, str_beq, ev_ok_bind, ev_pure, andM_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hrc : S1.commitRecOf (nameOf i) ev = .ok {} :=
    commitRecOf_none hE (by decide) (by decide) (by decide) (by decide)
  have htr := track_boot (ns := { R with pending := setPending S1.pending k none }) hrc hidx hE rfl rfl hsn hsn hb0
  have htn : S1.stepTn (nameOf i) go!"boot" ev = .ok (setRemove S1.tn (nameOf i)) := by
    simp (config := { decide := true }) only [State.stepTn, str_beq, decide_false, andM_false, ev_ok_bind,
      ev_pure, Bool.false_eq_true, ↓reduceIte]
  have hj : S1.stepJunk (nameOf i) go!"boot" k ev = .ok (setInt S1.junk k 0) := by
    unfold State.stepJunk
    rw [replaces_false hE (by decide)]
    simp (config := { decide := true }) only [andM_false, ev_ok_bind, ev_pure, ↓reduceIte, hj0, str_beq,
      bne_self_eq_false, Bool.false_eq_true, decide_false]
  obtain ⟨notes, hno⟩ : ∃ notes, S1.notes (nameOf i) ev = .ok notes := by
    simp (config := { decide := true }) only [State.notes, State.electing, hE, hn, hidx, hready,
      replaces_false hE (by decide), str_beq, ev_ok_bind, ev_pure, andM_false, andM_true,
      ↓reduceIte, decide_false, ite_ok, andM_ok_ok]
    exact ⟨_, rfl⟩
  have hst := step_eq hE (by decide) hb hn hrep htr htn hidx hj hno
  have hrd : nameOf i ∈ setAdd S1.ready (nameOf i) := (ev_mem_setAdd _ _ _).2 (Or.inr rfl)
  let ns1 : State := { R with pending := setPending S1.pending k none }
  let ns2 : State := { ns1 with chain := S1.chain, termLen := S1.termLen, srvLen := S1.srvLen, viol := S1.viol }
  let X : State := { ns2 with tn := setRemove S1.tn (nameOf i), junk := setInt S1.junk k 0, i := S1.i + 1 }
  have hSim : Sim cfg X σ V := by
    apply Sim.frameG hS1
    · rfl
    · intro m hm; exact Or.inl hm
    · intro m hm; exact hm
    · intro l hl; exact Or.inl hl
    · intro v hv; exact Or.inl hv
    · intro p hp; exact Or.inl hp
    · rfl
    · rfl
    · rfl
    · intro n hn'; exact Or.inl (mem_setRemove hn')
    · intro j; rfl
    · intro j w h; exact h
    · intro j hj
      obtain ⟨k', hN'⟩ := hS1.nodes j hj
      refine ⟨k', ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hN'
      refine ⟨a1, ?_, a3, a4, a5, a6, a7, a8, ?_, a10, a11, ?_⟩
      · rcases a2 with h | h
        · exact Or.inl ((ev_mem_setAdd _ _ _).2 (Or.inl h))
        · exact Or.inr h
      · by_cases hkk : k' = k
        · subst hkk; exact setInt_get?_self a9
        · show (setInt S1.junk k 0)[k']? = _; rw [setInt_get?_ne _ _ hkk]; exact a9
      · by_cases hkk : k' = k
        · subst hkk
          have hji : j = i := by
            have := a1.symm.trans hN.1
            exact ev_nameOf_inj (Option.some.inj this)
          subst hji
          show (setPending S1.pending k' none)[k']? = _
          rw [hfl]; exact setPending_get?_self a12
        · show (setPending S1.pending k none)[k']? = _; rw [setPending_get?_ne _ _ hkk]; exact a12
    · exact hS1.leaderOk
    · exact hS1.srvLen
    · exact hS1.voteRec
    · exact hS1.logs.ledLog_sub (List.Sublist.refl _)
  exact ⟨_, _, hst, violated_keep hS1.violated rfl rfl rfl, hSim, hrd⟩

/-- **`sim_boot.law` holds.** -/
theorem sim_boot : sim_boot.law := by
  intro cfg S σ V i hS hP hi hnr hne hfl
  exact sim_boot' cfg S σ V i hS hP hi hnr hne hfl

/-! ## The start: `Sim` at the checker's `Init` and raft's bootstrapped state -/

/-- A node's view before its boot: its stores bootstrapped (term 1, no vote, the configuration entry
`g`), nothing announced, a follower, nothing applied, no request in flight. -/
def bootV (g : PEntry) : NodeV :=
  { dur := { term := 1, vterm := 0, vcand := [], log := [g] }, ann := none, role := follower, applied := 0,
    flight := none }

/-- **`Sim` at the start** (no node booted, `init0`'s `ready = []`): the checker's `Init` (B 715-727)
and raft's bootstrapped state (`proto.init`, every server a bootstrap voter: `BootConfiguration(n)`
lists them all) with every view `bootV`; the configuration entry `g` is reported as `Init`'s
(`entOf` drops a configuration entry's data). (2026-11-30, helper sc.) -/
theorem sim_init (cfg : Config) (srvs : List SID) (g : PEntry) (cv : List w8 → List SID)
    (hg1 : g.term = 1) (hgk : g.kind = kConfig) (hall : ∀ i ∈ srvs, i ∈ cv g.data)
    (hcfg : cfg.server = setOf (srvs.map nameOf)) (hnil : cfg.nil = []) :
    Sim cfg (init0 cfg) (init srvs g cv) (fun _ => bootV g) := by
  have hboot : logOf [g] = [{ term := 1, type := go!"config", value := cfg.nil }] := by
    rw [hnil]
    simp only [logOf, List.map_cons, List.map_nil, entOf, hg1, hgk, kindName, kCommand, kNoop, kBarrier,
      kConfig]
    simp
  have hsrv : ∀ i ∈ srvs, (init srvs g cv).srv i = SState.mk 1 [g] 0 [] (0, 0) 0 := by
    intro i hi
    show initSrv cv g i = _
    unfold initSrv; rw [if_pos (hall i hi)]
  refine {
    cfg := ⟨rfl, hcfg, hnil⟩
    nodes := ?_
    log := ?_
    term := ?_
    facts := by intro m hm; cases hm
    leaders := by intro l hl; cases hl
    votes := by intro v hv; cases hv
    ledLog := by intro p hp; cases hp
    chain := ⟨[], rfl, List.prefix_refl _⟩
    termLen := by intro x hx; cases hx
    viol := rfl
    leaderOk := by intro j _ h; exact absurd h (show ¬ (follower = leader) by decide)
    srvLen := ?_
    voteRec := by intro j _; exact ⟨show (0 : Nat) ≤ 1 by decide, fun h => absurd h (show ¬ ((0 : Nat) < 0) by decide)⟩
    tn := by intro n hn; cases hn
    logs := ?_ }
  · intro i hi
    have hm : nameOf i ∈ cfg.server := by rw [hcfg, mem_setOf]; exact List.mem_map_of_mem hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
    have hkl : k < cfg.server.length := getElem?_lt hk
    refine ⟨k, hk, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [init0, List.getElem?_replicate, hkl, ↓reduceIte, bootV, NodeV.cur, Dur.after] <;>
      first | rfl | (rw [hboot]) | (simp [nameOf, hnil])
  · intro i hi
    show ((init srvs g cv).srv i).log = _
    rw [hsrv i hi]; rfl
  · intro i hi
    show ((init srvs g cv).srv i).term ≤ _ ∧ _
    rw [hsrv i hi]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro j hj k hk
    have hkl : k < cfg.server.length := getElem?_lt hk
    refine ⟨0, ?_, Nat.zero_le _, Nat.zero_le _⟩
    simp [init0, List.getElem?_replicate, hkl]
  · refine ⟨?_, ?_, ?_, List.Pairwise.nil⟩
    · intro j hj
      left
      show LMok (init srvs g cv) [g]
      intro k h1 h2
      have hk : k = 1 := by simp at h2; omega
      subst hk
      have ht : github_com.hashicorp.raft.proto.termAt [g] 1 = 1 := by
        rw [termAt_of_ent (e := g) (by simp [ent])]; exact hg1
      rw [ht]
      show agree [g] (if (1 : Nat) = 1 then [g] else []) 1
      simp only [↓reduceIte]
      exact agree_refl _ _ (by simp)
    · intro j _ h; exact absurd h (show ¬ (follower = leader) by decide)
    · intro ℓ _ f es h; cases h

end HraftSim
end EtcdGrove
end Perennial

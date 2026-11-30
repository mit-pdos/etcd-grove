/-
Lean-first (no Rocq counterpart).

# H2's refinement (#68): evaluating the checker under `Sim` (generic lemmas)

The lemmas every `sim_<kind>` law's proof uses (`notes/hraft-antithesis-h2-refinement.md` §2-§4):
the checker's sets (`setOf` sorted, so the server names have one position each), the names of the
servers (`nameOf` injective, its position), the reports' fields (`Event.need` on a builder's bits),
`violated` empty under `Sim`, `gcLoop` taken under `Sim` (it ends, keeps `Sim` and every token), and
`Checker.next` taken apart into the step's parts (`ev_takes_of_step`).

Defs tier (pure lemmas).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Sim.Step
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

/-! ## The evaluation monad -/

@[simp] theorem ev_ok_bind {α β : Type} (x : α) (f : α → EvalM β) :
    ((Except.ok x : EvalM α) >>= f) = f x := rfl

@[simp] theorem ev_error_bind {α β : Type} (e : String) (f : α → EvalM β) :
    ((Except.error e : EvalM α) >>= f) = Except.error e := rfl

@[simp] theorem ev_pure {α : Type} (x : α) : (Pure.pure x : EvalM α) = .ok x := rfl

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (Except.ok a : EvalM α) else Except.ok b) = Except.ok (if c then a else b) := by
  split <;> rfl

/-- `==` on strings as `decide` (with `simp`'s `decide`, literals compare). -/
theorem str_beq (a b : Str) : (a == b) = decide (a = b) := by
  cases h : decide (a = b)
  · simp at h; simp [h]
  · simp at h; simp [h]

theorem ev_bind_ok {α β : Type} {m : EvalM α} {f : α → EvalM β} {r : β} (h : (m >>= f) = .ok r) :
    ∃ x, m = .ok x ∧ f x = .ok r := by
  cases hm : m with
  | error e => rw [hm] at h; cases h
  | ok x => rw [hm] at h; exact ⟨x, rfl, h⟩

@[simp] theorem andM_false (b : EvalM Bool) : HraftCheck.andM (Except.ok false) b = Except.ok false := rfl
@[simp] theorem andM_true (b : EvalM Bool) : HraftCheck.andM (Except.ok true) b = b := by
  unfold HraftCheck.andM; rfl
@[simp] theorem orM_true (b : EvalM Bool) : HraftCheck.orM (Except.ok true) b = Except.ok true := rfl
@[simp] theorem orM_false (b : EvalM Bool) : HraftCheck.orM (Except.ok false) b = b := by
  unfold HraftCheck.orM; rfl
theorem andM_ok_ok (a b : Bool) : HraftCheck.andM (Except.ok a) (Except.ok b) = Except.ok (a && b) := by
  cases a <;> rfl
theorem orM_ok_ok (a b : Bool) : HraftCheck.orM (Except.ok a) (Except.ok b) = Except.ok (a || b) := by
  cases a <;> rfl
@[simp] theorem notM_ok (b : Bool) : HraftCheck.notM (Except.ok b) = Except.ok (!b) := rfl

/-! ## Sets of servers -/

/-- A sorted set (`setAdd`'s invariant). -/
def SSorted (s : SSet) : Prop := s.Pairwise (fun a b => go.GoStringLt a b)

theorem setAdd_split (s : SSet) (x : Str) :
    let p := fun y => strLess y x
    s.take (s.takeWhile p).length = s.takeWhile p ∧ s.drop (s.takeWhile p).length = s.dropWhile p := by
  intro p
  have h := List.takeWhile_append_dropWhile (p := p) (l := s)
  have ht : s.takeWhile p = s.take (s.takeWhile p).length :=
    List.prefix_iff_eq_take.1 (List.takeWhile_prefix p)
  refine ⟨ht.symm, ?_⟩
  have e : s.drop (s.takeWhile p).length =
      (s.takeWhile p ++ s.dropWhile p).drop (s.takeWhile p).length := by rw [h]
  rw [e, List.drop_left]

theorem ev_mem_setAdd (s : SSet) (x y : Str) : y ∈ setAdd s x ↔ y ∈ s ∨ y = x := by
  unfold setAdd
  simp only
  split
  · rename_i h
    have hx : x ∈ s := List.mem_of_getElem? h
    constructor
    · exact Or.inl
    · rintro (h' | rfl)
      · exact h'
      · exact hx
  · constructor
    · intro hy
      rcases List.mem_append.1 hy with h1 | h1
      · exact Or.inl (List.mem_of_mem_take h1)
      · rcases List.mem_cons.1 h1 with h2 | h2
        · exact Or.inr h2
        · exact Or.inl (List.mem_of_mem_drop h2)
    · rintro (h1 | rfl)
      · rw [← List.take_append_drop (s.takeWhile fun y => strLess y x).length s] at h1
        rcases List.mem_append.1 h1 with h2 | h2
        · exact List.mem_append_left _ h2
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      · exact List.mem_append_right _ List.mem_cons_self

theorem ev_setAdd_sorted {s : SSet} (hs : SSorted s) (x : Str) : SSorted (setAdd s x) := by
  unfold setAdd
  simp only
  obtain ⟨ht, hd⟩ := setAdd_split s x
  split
  · exact hs
  · rename_i hne
    rw [ht, hd]
    have hs' : SSorted (s.takeWhile (fun y => strLess y x) ++ s.dropWhile (fun y => strLess y x)) := by
      rw [List.takeWhile_append_dropWhile]; exact hs
    unfold SSorted at hs' ⊢
    rw [List.pairwise_append] at hs'
    obtain ⟨h1, h2, h3⟩ := hs'
    -- every element of the prefix is below `x`
    have hlt : ∀ a ∈ s.takeWhile (fun y => strLess y x), go.GoStringLt a x := by
      intro a ha
      have := List.all_eq_true.1 (List.all_takeWhile (p := fun y => strLess y x) (l := s)) a ha
      simpa [strLess] using this
    -- every element of the rest is above `x`
    have hgt : ∀ b ∈ s.dropWhile (fun y => strLess y x), go.GoStringLt x b := by
      have hk : s[(s.takeWhile fun y => strLess y x).length]? = (s.dropWhile fun y => strLess y x).head? := by
        rw [← hd]; simp [List.head?_drop]
      cases hdw : s.dropWhile (fun y => strLess y x) with
      | nil => intro b hb; simp at hb
      | cons b0 rest =>
        have hb0 : ¬ strLess b0 x = true := by
          have := List.head_dropWhile_not (fun y => strLess y x) (l := s) (by rw [hdw]; simp)
          simpa [hdw] using this
        have hb0ne : b0 ≠ x := by
          intro e; apply hne; rw [hk, hdw]; simp [e]
        have hxb0 : go.GoStringLt x b0 := by
          by_cases hc : go.GoStringLt x b0
          · exact hc
          · exfalso
            apply hb0ne
            exact go.goStringLt_eq_of_not_lt (by simpa [strLess] using hb0) hc
        rw [hdw] at h2
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hxb0
        · exact go.goStringLt_trans hxb0 (List.rel_of_pairwise_cons h2 hb)
    rw [List.pairwise_append]
    refine ⟨h1, List.pairwise_cons.2 ⟨hgt, h2⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hlt a ha
    · exact h3 a ha b hb

theorem setOf_aux (xs : List Str) : ∀ (s : SSet), SSorted s →
    SSorted (xs.foldl setAdd s) ∧ ∀ y, y ∈ xs.foldl setAdd s ↔ y ∈ s ∨ y ∈ xs := by
  induction xs with
  | nil => intro s hs; simp [hs]
  | cons x xs ih =>
    intro s hs
    obtain ⟨h1, h2⟩ := ih (setAdd s x) (ev_setAdd_sorted hs x)
    refine ⟨h1, fun y => ?_⟩
    simp only [List.foldl_cons]
    rw [h2, ev_mem_setAdd]
    simp only [List.mem_cons, or_assoc]

theorem setOf_sorted (xs : List Str) : SSorted (setOf xs) :=
  (setOf_aux xs [] List.Pairwise.nil).1

theorem mem_setOf (xs : List Str) (y : Str) : y ∈ setOf xs ↔ y ∈ xs := by
  have := (setOf_aux xs [] List.Pairwise.nil).2 y
  unfold setOf
  rw [this]; simp

theorem SSorted.nodup {s : SSet} (h : SSorted s) : s.Nodup := by
  unfold List.Nodup
  exact h.imp (fun {a b} hab e => by subst e; exact go.goStringLt_irrefl _ hab)

theorem ev_setOf_nodup (xs : List Str) : (setOf xs).Nodup := (setOf_sorted xs).nodup

/-! ## Server names and positions -/

theorem ev_nameOf_inj {i j : SID} (h : nameOf i = nameOf j) : i = j := by
  unfold nameOf at h
  by_cases hi : i = [] <;> by_cases hj : j = [] <;> simp only [hi, hj, ↓reduceIte] at h
  · rw [hi, hj]
  · exfalso; have := congrArg List.length h; simp at this
  · exfalso; have := congrArg List.length h; simp at this
  · exact List.append_cancel_left h

theorem idxOf?_of_nodup {l : List Str} (hl : l.Nodup) {k : Nat} {x : Str} (h : l[k]? = some x) :
    l.idxOf? x = some k := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    have hn := List.nodup_cons.1 hl
    cases k with
    | zero =>
      simp at h; subst h; simp [List.idxOf?_cons]
    | succ k =>
      simp at h
      have hax : a ≠ x := fun e => hn.1 (e ▸ List.mem_of_getElem? h)
      have := ih hn.2 h
      simp [List.idxOf?_cons, hax, this]

theorem pos_of {S : State} (hnd : S.cfg.server.Nodup) {k : Nat} {x : Str} (h : S.cfg.server[k]? = some x) :
    S.pos x = k := by
  unfold State.pos; rw [idxOf?_of_nodup hnd h]

theorem idx_of {S : State} (hnd : S.cfg.server.Nodup) {k : Nat} {x : Str} (h : S.cfg.server[k]? = some x) :
    S.idx x = .ok k := by
  unfold State.idx; rw [pos_of hnd h]
  simp [show ¬ ((k : Int) < 0) by omega]

theorem posN_of {S : State} (hnd : S.cfg.server.Nodup) {k : Nat} {x : Str} (h : S.cfg.server[k]? = some x) :
    posN S x = k := by
  unfold posN; rw [pos_of hnd h]; simp

/-- The servers' names, under `Sim`, have one position each. -/
theorem Sim.nodup {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V) :
    S.cfg.server.Nodup := by
  rw [h.cfg.1, h.cfg.2.1]; exact ev_setOf_nodup _

theorem Sim.mem_server {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) : nameOf i ∈ S.cfg.server := by
  rw [h.cfg.1, h.cfg.2.1, mem_setOf]; exact List.mem_map_of_mem hi

/-- Node `i`'s position, with its fields. -/
theorem Sim.node {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) :
    ∃ k, SimNode S k i (V i) ∧ S.idx (nameOf i) = .ok k ∧ S.pos (nameOf i) = k ∧ posN S (nameOf i) = k := by
  obtain ⟨k, hk⟩ := h.nodes i hi
  exact ⟨k, hk, idx_of h.nodup hk.1, pos_of h.nodup hk.1, posN_of h.nodup hk.1⟩

/-- Two servers' positions differ. -/
theorem pos_ne {S : State} {k k' : Nat} {i j : SID} (h : S.cfg.server[k]? = some (nameOf i))
    (h' : S.cfg.server[k']? = some (nameOf j)) (hij : j ≠ i) : k' ≠ k := by
  intro e; subst e; rw [h] at h'; exact hij (ev_nameOf_inj (Option.some.inj h')).symm

/-- Every name of the servers is a server's. -/
theorem Sim.server_name {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    {x : Str} (hx : x ∈ S.cfg.server) : ∃ i ∈ σ.srvs, x = nameOf i := by
  rw [h.cfg.1, h.cfg.2.1, mem_setOf] at hx
  obtain ⟨i, hi, e⟩ := List.mem_map.1 hx
  exact ⟨i, hi, e.symm⟩


/-! ## The reports' fields -/

theorem need_ok {ev : Event} {f : Nat} (h : ev.has &&& f ≠ 0) (hb : ev.bad = 0) : ev.need f = .ok () := by
  unfold Event.need; simp [h, hb]

theorem e_ok {ev : Event} (h : ev.has &&& fE ≠ 0) (hb : ev.bad = 0) : ev.e_ = .ok ev.e := by
  simp [Event.e_, need_ok h hb]
theorem node_ok {ev : Event} (h : ev.has &&& fNode ≠ 0) (hb : ev.bad = 0) : ev.node_ = .ok ev.node := by
  simp [Event.node_, need_ok h hb]
theorem key_ok {ev : Event} (h : ev.has &&& fKey ≠ 0) (hb : ev.bad = 0) : ev.key_ = .ok ev.key := by
  simp [Event.key_, need_ok h hb]
theorem value_ok {ev : Event} (h : ev.has &&& fValue ≠ 0) (hb : ev.bad = 0) : ev.value_ = .ok ev.value := by
  simp [Event.value_, need_ok h hb]
theorem first_ok {ev : Event} (h : ev.has &&& fFirst ≠ 0) (hb : ev.bad = 0) : ev.first_ = .ok ev.first := by
  simp [Event.first_, need_ok h hb]
theorem entries_ok {ev : Event} (h : ev.has &&& fEntries ≠ 0) (hb : ev.bad = 0) :
    ev.entries_ = .ok ev.entries := by
  simp [Event.entries_, need_ok h hb]
theorem from_ok {ev : Event} (h : ev.has &&& fFrom ≠ 0) (hb : ev.bad = 0) : ev.from_ = .ok ev.frm := by
  simp [Event.from_, need_ok h hb]
theorem to_ok {ev : Event} (h : ev.has &&& fTo ≠ 0) (hb : ev.bad = 0) : ev.to_ = .ok ev.to := by
  simp [Event.to_, need_ok h hb]
theorem role_ok {ev : Event} (h : ev.has &&& fRole ≠ 0) (hb : ev.bad = 0) : ev.role_ = .ok ev.role := by
  simp [Event.role_, need_ok h hb]
theorem kind_ok {ev : Event} (h : ev.has &&& fKind ≠ 0) (hb : ev.bad = 0) : ev.kind_ = .ok ev.kind := by
  simp [Event.kind_, need_ok h hb]
theorem peer_ok {ev : Event} (h : ev.has &&& fPeer ≠ 0) (hb : ev.bad = 0) : ev.peer_ = .ok ev.peer := by
  simp [Event.peer_, need_ok h hb]
theorem src_ok {ev : Event} (h : ev.has &&& fSrc ≠ 0) (hb : ev.bad = 0) : ev.src_ = .ok ev.src := by
  simp [Event.src_, need_ok h hb]
theorem req_ok {ev : Event} (h : ev.has &&& fReq ≠ 0) (hb : ev.bad = 0) : ev.req_ = .ok ev.req := by
  simp [Event.req_, need_ok h hb]
theorem resp_ok {ev : Event} (h : ev.has &&& fResp ≠ 0) (hb : ev.bad = 0) : ev.resp_ = .ok ev.resp := by
  simp [Event.resp_, need_ok h hb]
theorem commit_ok {ev : Event} (h : ev.has &&& fCommit ≠ 0) (hb : ev.bad = 0) : ev.commit_ = .ok ev.commit := by
  simp [Event.commit_, need_ok h hb]
theorem index_ok {ev : Event} (h : ev.has &&& fIndex ≠ 0) (hb : ev.bad = 0) : ev.index_ = .ok ev.index := by
  simp [Event.index_, need_ok h hb]
theorem entry_ok {ev : Event} (h : ev.has &&& fEntry ≠ 0) (hb : ev.bad = 0) : ev.entry_ = .ok ev.entry := by
  simp [Event.entry_, need_ok h hb]

/-! ## Facts -/

theorem ev_entriesEqual_iff (a b : List HraftCheck.Entry) : entriesEqual a b = true ↔ a = b := by
  unfold entriesEqual
  by_cases h : a.length = b.length
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro e; exact h (e ▸ rfl)

theorem entriesEqual_refl (a : List HraftCheck.Entry) : entriesEqual a a = true := (ev_entriesEqual_iff a a).2 rfl

theorem Fact.ev_equal_iff (f g : Fact) : f.equal g = true ↔ f = g := by
  constructor
  · intro h
    unfold Fact.equal at h
    simp only [Bool.and_eq_true, beq_iff_eq, ev_entriesEqual_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    cases f; cases g; simp_all
  · rintro rfl
    unfold Fact.equal
    simp only [beq_self_eq_true, Bool.and_true, Bool.true_and]
    exact entriesEqual_refl _

theorem ev_factsHas_iff (l : List Fact) (m : Fact) : factsHas l m = true ↔ m ∈ l := by
  unfold factsHas
  rw [List.any_eq_true]
  constructor
  · rintro ⟨g, hg, he⟩; rw [(Fact.ev_equal_iff g m).1 he] at hg; exact hg
  · intro hm; exact ⟨m, hm, (Fact.ev_equal_iff m m).2 rfl⟩

theorem ev_mem_factsAdd (l : List Fact) (m x : Fact) : x ∈ factsAdd l m ↔ x ∈ l ∨ x = m := by
  unfold factsAdd
  split
  · rename_i h
    rw [ev_factsHas_iff] at h
    constructor
    · exact Or.inl
    · rintro (h' | rfl); exact h'; exact h
  · simp

theorem ev_mem_factsMinus (l t : List Fact) (x : Fact) : x ∈ factsMinus l t ↔ x ∈ l ∧ x ∉ t := by
  unfold factsMinus
  rw [List.mem_filter]
  have := ev_factsHas_iff t x
  cases hft : factsHas t x <;> simp_all

/-! ## `violated` under `Sim` -/

theorem Sim.electionSafety {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V) :
    S.electionSafety = true := by
  unfold State.electionSafety
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨ℓ, T, rfl, hT⟩ := h.leaders a ha
  obtain ⟨ℓ', T', rfl, hT'⟩ := h.leaders b hb
  by_cases e : (T : Int) = T'
  · have e' : T = T' := by exact_mod_cast e
    subst e'
    rw [hT] at hT'
    cases hT'
    simp
  · simp [e]

theorem Sim.oneVotePerTerm {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V) :
    S.oneVotePerTerm = true := by
  unfold State.oneVotePerTerm
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨j, c, T, rfl, hT⟩ := h.votes a ha
  obtain ⟨j', c', T', rfl, hT'⟩ := h.votes b hb
  by_cases e1 : nameOf j = nameOf j'
  · by_cases e2 : (T : Int) = T'
    · have e2' : T = T' := by exact_mod_cast e2
      subst e2'
      have e1' := ev_nameOf_inj e1
      subst e1'
      have hcc : c = c' := by
        rcases hT with ⟨L, bb, hT⟩ | ⟨_, hc, hn⟩ <;> rcases hT' with ⟨L', bb', hT'⟩ | ⟨_, hc', hn'⟩
        · rw [hT] at hT'; cases hT'; rfl
        · rw [hn'] at hT; cases hT
        · rw [hn] at hT'; cases hT'
        · rw [← hc, ← hc']
      subst hcc
      simp
    · simp [e2]
  · simp [e1]

theorem Sim.violated {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V) :
    violated S = [] := by
  unfold HraftCheck.violated
  simp [h.electionSafety, h.oneVotePerTerm, h.viol]

/-! ## `GC` under `Sim` -/

/-- The members of `filterM`'s result. -/
theorem ev_filterM_mem {α : Type} (f : α → EvalM Bool) (y : α) :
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
            exact Or.inr ⟨List.mem_cons_self, hfx⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      | false =>
        rcases ih _ _ h hy with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- `filterM` evaluates where its predicate does. -/
theorem ev_filterM_ok {α : Type} (f : α → EvalM Bool) :
    ∀ (xs acc : List α), (∀ x ∈ xs, ∃ b, f x = .ok b) →
      ∃ g, xs.foldlM (fun out x => do if (← f x) then pure (out ++ [x]) else pure out) acc = .ok g := by
  intro xs
  induction xs with
  | nil => intro acc _; exact ⟨acc, rfl⟩
  | cons x xs ih =>
    intro acc h
    rw [List.foldlM_cons]
    obtain ⟨b, hb⟩ := h x List.mem_cons_self
    rw [hb]
    cases b
    · exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))
    · exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A name of a server has a position. -/
theorem Sim.idx_srv {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    {i : SID} (hi : i ∈ σ.srvs) : ∃ k, S.idx (nameOf i) = .ok k := by
  obtain ⟨k, _, hk, _⟩ := h.node hi
  exact ⟨k, hk⟩

theorem ite_ok_exists {α : Type} (c : Prop) [Decidable c] (x y : α) :
    ∃ b, (if c then (Except.ok x : EvalM α) else Except.ok y) = .ok b := by
  split <;> exact ⟨_, rfl⟩

/-! `Garbage`'s predicate by the fact's type (B 599-617). -/

theorem isGarbage_append {S : State} {m : Fact} (h : m.type = go!"append") {k : Nat}
    (hk : S.idx m.dst = .ok k) : ∃ b, S.isGarbage m = .ok b := by
  unfold State.isGarbage
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, hk, ev_ok_bind]
  cases hp : S.pending[k]! with
  | none => simp
  | some p => cases hq : p.equal m <;> simp [hq]

theorem ev_isGarbage_vote {S : State} {m : Fact} (h : m.type = go!"vote") :
    S.isGarbage m = .ok (S.over m.term) := by
  unfold State.isGarbage
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte]
  rfl

theorem ev_isGarbage_grant {S : State} {m : Fact} (h : m.type = go!"grant") {k : Nat}
    (hk : S.idx m.dst = .ok k) : S.isGarbage m = .ok (decide (S.currentTerm[k]! > m.term)) := by
  unfold State.isGarbage
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, hk, ev_ok_bind]
  rfl

theorem isGarbage_prevote {S : State} {m : Fact} (h : m.type = go!"prevote") {k : Nat}
    (hk : S.idx m.src = .ok k) : S.isGarbage m = .ok (decide (S.currentTerm[k]! ≥ m.term)) := by
  unfold State.isGarbage
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, hk, ev_ok_bind]
  rfl

theorem ev_isGarbage_pregrant {S : State} {m : Fact} (h : m.type = go!"pregrant") {k : Nat}
    (hk : S.idx m.dst = .ok k) : S.isGarbage m = .ok (decide (S.currentTerm[k]! ≥ m.term)) := by
  unfold State.isGarbage
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, hk, ev_ok_bind]
  rfl

theorem isGarbage_timeoutnow' {S : State} {m : Fact} (h : m.type = go!"timeoutnow") :
    S.isGarbage m = .ok false := by
  unfold State.isGarbage
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte]
  rfl

theorem ev_isGarbage_ack {S : State} {m : Fact} (h : m.type = go!"ack") {k : Nat}
    (hk : S.idx m.dst = .ok k) :
    ∃ b, S.isGarbage m = .ok b ∧ (b = true →
      (S.commitIndex[k]! ≥ m.index ∧
        S.leaders.all (fun l => !(l.server == m.dst && decide (l.term ≥ m.term) && !S.over l.term)) = true) ∨
      S.msgs.any (fun a => a.type == go!"ack" && a.src == m.src && a.dst == m.dst &&
        a.term == m.term && decide (a.index > m.index)) = true) := by
  unfold State.isGarbage
  rw [h]
  simp (config := { decide := true }) only [↓reduceIte, hk, ev_ok_bind]
  split
  · split
    · exact ⟨true, rfl, fun _ => Or.inl ⟨by assumption, by assumption⟩⟩
    · exact ⟨_, rfl, fun hb => Or.inr hb⟩
  · exact ⟨_, rfl, fun hb => Or.inr hb⟩

/-- Every fact of `msgs` is evaluated by `Garbage` (its servers are servers: `FactOk` and `PInv`). -/
theorem Sim.isGarbage_ok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    (hP : PInv σ) {m : Fact} (hm : m ∈ S.msgs) : ∃ b, S.isGarbage m = .ok b := by
  obtain ⟨_, hLd, _, _, hVo, _⟩ := hP
  rcases h.facts m hm with
    ⟨src, dst, T, prev, pt, ents, lci, rfl, _, hdst, _⟩ |
    ⟨c, T, li, lt, rfl, _⟩ |
    ⟨j, c, T, rfl, L, b, hv⟩ |
    ⟨j, ℓ, T, k, rfl, hl, _⟩ |
    ⟨i, j, rfl, _, _⟩ |
    ⟨c, T, li, lt, rfl, hc⟩ |
    ⟨j, c, T, rfl, _, hc⟩
  · obtain ⟨k, hk⟩ := h.idx_srv hdst
    exact isGarbage_append (m := aeFact src dst T prev pt ents lci) rfl hk
  · rw [ev_isGarbage_vote (m := voteFactOf c T li lt) rfl]; exact ⟨_, rfl⟩
  · have hc : c ∈ σ.srvs := by
      obtain ⟨li, lt, hcand, _⟩ := (hVo.1 j T c L b hv).2.2.2.1
      exact (hVo.2.2 c T _ hcand).1
    obtain ⟨k, hk⟩ := h.idx_srv hc
    rw [ev_isGarbage_grant (m := grantFactOf j c T) rfl hk]; exact ⟨_, rfl⟩
  · have hℓ : ℓ ∈ σ.srvs := (hLd.1 T ℓ hl).1
    obtain ⟨k', hk⟩ := h.idx_srv hℓ
    obtain ⟨b, hb, _⟩ := ev_isGarbage_ack (S := S) (m := ackFactOf j ℓ T k) rfl hk
    exact ⟨b, hb⟩
  · rw [isGarbage_timeoutnow' (m := { type := go!"timeoutnow", src := nameOf i, dst := nameOf j }) rfl]
    exact ⟨_, rfl⟩
  · obtain ⟨k, hk⟩ := h.idx_srv hc
    rw [isGarbage_prevote (m := { voteFactOf c T li lt with type := go!"prevote" }) rfl hk]; exact ⟨_, rfl⟩
  · obtain ⟨k, hk⟩ := h.idx_srv hc
    rw [ev_isGarbage_pregrant (m := preGrantFactOf j c T) rfl hk]; exact ⟨_, rfl⟩

theorem Sim.garbage_ok {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    (hP : PInv σ) : ∃ g, S.garbage = .ok g := by
  unfold State.garbage filterM
  exact ev_filterM_ok _ _ _ (fun x hx => h.isGarbage_ok hP hx)


/-- A fact removed by `GC` was garbage. -/
theorem gc_removed {S S' : State} (h : S.gc = .ok S') {m : Fact} (hm : m ∈ S.msgs) (hm' : m ∉ S'.msgs) :
    S.isGarbage m = .ok true := by
  unfold State.gc at h
  cases hg : S.garbage with
  | error e => rw [hg] at h; cases h
  | ok g =>
    rw [hg] at h
    simp only [ev_ok_bind, ev_pure] at h
    cases h
    have hmg : m ∈ g := by
      rw [ev_mem_factsMinus] at hm'
      by_cases hx : m ∈ g
      · exact hx
      · exact absurd ⟨hm, hx⟩ hm'
    unfold State.garbage filterM at hg
    rcases ev_filterM_mem S.isGarbage m S.msgs [] g hg hmg with h1 | ⟨_, h2⟩
    · simp at h1
    · exact h2

/-- The destination of a grant, pre-grant or ack fact (and the source of a pre-vote) is a server. -/
theorem Sim.fact_dst {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    (hP : PInv σ) {m : Fact} (hm : m ∈ S.msgs)
    (hty : m.type = go!"grant" ∨ m.type = go!"pregrant" ∨ m.type = go!"ack") :
    ∃ c ∈ σ.srvs, m.dst = nameOf c := by
  obtain ⟨_, hLd, _, _, hVo, _⟩ := hP
  rcases h.facts m hm with
    ⟨src, dst, T, prev, pt, ents, lci, rfl, _, hdst, _⟩ |
    ⟨c, T, li, lt, rfl, _⟩ |
    ⟨j, c, T, rfl, L, b, hv⟩ |
    ⟨j, ℓ, T, k, rfl, hl, _⟩ |
    ⟨i, j, rfl, _, _⟩ |
    ⟨c, T, li, lt, rfl, hc⟩ |
    ⟨j, c, T, rfl, _, hc⟩
  · simp (config := { decide := true }) [aeFact] at hty
  · simp (config := { decide := true }) [voteFactOf] at hty
  · obtain ⟨li, lt, hcand, _⟩ := (hVo.1 j T c L b hv).2.2.2.1
    exact ⟨c, (hVo.2.2 c T _ hcand).1, rfl⟩
  · exact ⟨ℓ, (hLd.1 T ℓ hl).1, rfl⟩
  · simp (config := { decide := true }) at hty
  · simp (config := { decide := true }) [voteFactOf] at hty
  · exact ⟨c, hc, rfl⟩

theorem filter_length_lt {α : Type} (A : List α) (q q' : α → Bool) (hq : ∀ x, q' x = true → q x = true)
    (x : α) (hx : x ∈ A) (hqx : q x = true) (hq'x : q' x = false) :
    (A.filter q').length < (A.filter q).length := by
  have e : A.filter q' = (A.filter q).filter q' := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    cases h1 : q' y
    · simp
    · simp [hq y h1]
  rw [e]
  apply List.length_filter_lt_length_iff_exists.2
  exact ⟨x, List.mem_filter.2 ⟨hx, hqx⟩, by simp [hq'x]⟩

/-- **`GC` keeps every token** (design note §3: a fact is removed only under the condition its token
also allows, which stays). -/
theorem ev_tokOk_gc {cfg : Config} {S S' : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) (h : S.gc = .ok S') (tok : Tok) (ht : TokOk S tok) : TokOk S' tok := by
  have hfr := gc_frame S S' h
  obtain ⟨_, _, hCT, _, _, _, hCI, _, _, _, hCfg⟩ := gc_keeps S S' h
  have hpos : ∀ n, posN S' n = posN S n := by
    intro n; unfold posN State.pos; rw [hCfg]
  have hover : ∀ t, S'.over t = S.over t := by
    intro t; unfold State.over; rw [hCT]
  cases tok with
  | term n t =>
    show S'.currentTerm[posN S' n]! ≥ t
    have ht' : S.currentTerm[posN S n]! ≥ t := ht
    rw [hpos, hCT]; exact ht'
  | leader n T =>
    show _ ∈ S'.leaders
    rw [(gc_keeps S S' h).1]; exact ht
  | vote j T c =>
    show _ ∈ S'.votes
    rw [(gc_keeps S S' h).2.1]; exact ht
  | ready n =>
    show n ∈ S'.ready
    rw [congrArg State.ready (gc_frame S S' h)]; exact ht
  | fact m =>
    unfold TokOk at ht ⊢
    by_cases h1 : m.type = go!"vote"
    · simp only [h1, ↓reduceIte] at ht ⊢
      rw [hover]
      rcases ht with hm | ho
      · by_cases hm' : m ∈ S'.msgs
        · exact Or.inl hm'
        · have := gc_removed h hm hm'
          rw [ev_isGarbage_vote h1] at this
          exact Or.inr (Except.ok.inj this)
      · exact Or.inr ho
    by_cases h2 : m.type = go!"timeoutnow"
    · simp (config := { decide := true }) only [h2, ↓reduceIte] at ht ⊢
      by_cases hm' : m ∈ S'.msgs
      · exact hm'
      · have := gc_removed h ht hm'
        rw [isGarbage_timeoutnow' h2] at this
        cases this
    by_cases h3 : m.type = go!"grant"
    · simp (config := { decide := true }) only [h1, h2, h3, ↓reduceIte] at ht ⊢
      rw [hpos, hCT]
      rcases ht with hm | ho
      · by_cases hm' : m ∈ S'.msgs
        · exact Or.inl hm'
        · obtain ⟨c, hc, hd⟩ := hS.fact_dst hP hm (Or.inl h3)
          obtain ⟨k, _, hk, _, hpk⟩ := hS.node hc
          rw [← hd] at hk hpk
          have := gc_removed h hm hm'
          rw [ev_isGarbage_grant h3 hk] at this
          have := Except.ok.inj this
          rw [hpk]
          exact Or.inr (of_decide_eq_true this)
      · exact Or.inr ho
    by_cases h4 : m.type = go!"pregrant"
    · simp (config := { decide := true }) only [h1, h2, h3, h4, ↓reduceIte] at ht ⊢
      rw [hpos, hCT]
      rcases ht with hm | ho
      · by_cases hm' : m ∈ S'.msgs
        · exact Or.inl hm'
        · obtain ⟨c, hc, hd⟩ := hS.fact_dst hP hm (Or.inr (Or.inl h4))
          obtain ⟨k, _, hk, _, hpk⟩ := hS.node hc
          rw [← hd] at hk hpk
          have := gc_removed h hm hm'
          rw [ev_isGarbage_pregrant h4 hk] at this
          have := Except.ok.inj this
          rw [hpk]
          exact Or.inr (of_decide_eq_true this)
      · exact Or.inr ho
    by_cases h5 : m.type = go!"ack"
    · simp (config := { decide := true }) only [h1, h2, h3, h4, h5, ↓reduceIte] at ht ⊢
      rw [hpos, hCI]
      have hLs : S'.leaders = S.leaders := (gc_keeps S S' h).1
      rw [hLs]
      simp only [hover]
      rcases ht with ⟨a0, ha0, hty0, hsrc0, hdst0, hterm0, hidx0⟩ | ho
      · -- the largest ack of the pair and term
        let same : Fact → Fact → Bool := fun a a' =>
          a'.type == go!"ack" && a'.src == m.src && a'.dst == m.dst && a'.term == m.term &&
            decide (a'.index > a.index)
        have key : ∀ (n : Nat) (a : Fact), a ∈ S.msgs → a.type = go!"ack" → a.src = m.src →
            a.dst = m.dst → a.term = m.term → a.index ≥ m.index →
            (S.msgs.filter (same a)).length < n →
            (∃ a ∈ S'.msgs, a.type = go!"ack" ∧ a.src = m.src ∧ a.dst = m.dst ∧ a.term = m.term ∧
              a.index ≥ m.index) ∨
            (S.commitIndex[posN S m.dst]! ≥ m.index ∧
              ∀ l ∈ S.leaders, l.server = m.dst → l.term ≥ m.term → S.over l.term = true) := by
          intro n
          induction n with
          | zero => intro a _ _ _ _ _ _ hn; omega
          | succ n ih =>
            intro a ha hty hsrc hdst hterm hidx hn
            by_cases ha' : a ∈ S'.msgs
            · exact Or.inl ⟨a, ha', hty, hsrc, hdst, hterm, hidx⟩
            · have hg := gc_removed h ha ha'
              obtain ⟨c, hc, hd⟩ := hS.fact_dst hP ha (Or.inr (Or.inr hty))
              obtain ⟨k, _, hk, _, hpk⟩ := hS.node hc
              rw [← hd] at hk hpk
              obtain ⟨b, hb, himp⟩ := ev_isGarbage_ack hty hk
              rw [hg] at hb
              cases hb
              rcases himp rfl with ⟨hci, hall⟩ | hany
              · right
                rw [← hdst, hpk]
                refine ⟨by omega, ?_⟩
                intro l hl hls hlt
                have := List.all_eq_true.1 hall l hl
                have hsrv : (l.server == a.dst) = true := by rw [hls, hdst]; simp
                have hterm2 : decide (l.term ≥ a.term) = true := by rw [hterm]; simp [hlt]
                rw [hsrv, hterm2] at this
                simpa using this
              · obtain ⟨a', ha'm, ha'q⟩ := List.any_eq_true.1 hany
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha'q
                obtain ⟨⟨⟨⟨hty', hsrc'⟩, hdst'⟩, hterm'⟩, hidx'⟩ := ha'q
                apply ih a' ha'm hty' (hsrc'.trans hsrc) (hdst'.trans hdst) (hterm'.trans hterm)
                  (by omega)
                have hlt := filter_length_lt S.msgs (same a) (same a') ?_ a' ha'm ?_ ?_
                · omega
                · intro x hx
                  simp only [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx ⊢
                  exact ⟨hx.1, by omega⟩
                · simp only [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                  exact ⟨⟨⟨⟨hty', hsrc'.trans hsrc⟩, hdst'.trans hdst⟩, hterm'.trans hterm⟩, hidx'⟩
                · simp [same]
        exact key _ a0 ha0 hty0 hsrc0 hdst0 hterm0 hidx0 (Nat.lt_succ_self _)
      · exact Or.inr ho
    · simp (config := { decide := true }) only [h1, h2, h3, h4, h5, ↓reduceIte] at ht

/-! ## `gcLoop` under `Sim` -/

/-- What the `GC` steps before a report keep: everything but `ledLog`, `msgs`, `done`, which only
shrink, and every token. -/
def GCFrame (S S' : State) : Prop :=
  S' = { S with ledLog := S'.ledLog, msgs := S'.msgs, done := S'.done } ∧
  S'.msgs ⊆ S.msgs ∧ S'.ledLog ⊆ S.ledLog ∧ ∀ tok, TokOk S tok → TokOk S' tok

theorem GCFrame.refl (S : State) : GCFrame S S := by
  refine ⟨rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem GCFrame.trans {S S1 S2 : State} (h1 : GCFrame S S1) (h2 : GCFrame S1 S2) : GCFrame S S2 := by
  obtain ⟨e1, m1, l1, t1⟩ := h1
  obtain ⟨e2, m2, l2, t2⟩ := h2
  refine ⟨?_, fun x hx => m1 (m2 hx), fun x hx => l1 (l2 hx), fun tok ht => t2 tok (t1 tok ht)⟩
  rw [e2]; conv => lhs; rw [e1]

/-- `GC`'s successor for the garbage `g` (B 622-629). -/
def ev_gcState (S : State) (g : List Fact) : State :=
  let ll := S.ledLog.filter (fun p => !intsHas S.staleLed p.1)
  let msgs := factsMinus S.msgs g
  { S with ledLog := ll, msgs, done := S.done.map (fun d => d.filter (fun p => factsHas msgs p.m)) }

/-- One `GC` step under `Sim`: a frame, and something removed. -/
theorem Sim.gc_step {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (hS : Sim cfg S σ V)
    (hP : PInv σ) (hdue : S.gcDue = .ok true) :
    ∃ S', S.gc = .ok S' ∧ GCFrame S S' ∧
      S'.msgs.length + S'.ledLog.length < S.msgs.length + S.ledLog.length := by
  obtain ⟨g, hg⟩ := hS.garbage_ok hP
  have hgc : S.gc = .ok (ev_gcState S g) := by
    unfold State.gc ev_gcState; rw [hg]; rfl
  refine ⟨_, hgc, ⟨rfl, ?_, ?_, fun tok ht => ev_tokOk_gc hS hP hgc tok ht⟩, ?_⟩
  · intro x hx; exact (List.mem_filter.1 hx).1
  · intro x hx; exact (List.mem_filter.1 hx).1
  · have hm : (factsMinus S.msgs g).length ≤ S.msgs.length := List.length_filter_le _ _
    have hl : (S.ledLog.filter (fun p => !intsHas S.staleLed p.1)).length ≤ S.ledLog.length :=
      List.length_filter_le _ _
    unfold State.gcDue at hdue
    rw [hg] at hdue
    simp only [ev_ok_bind, ev_pure] at hdue
    by_cases h32 : g.length ≥ gcBatch
    · -- something garbage is removed
      have hne : g ≠ [] := by
        intro e; rw [e] at h32; simp [gcBatch] at h32
      obtain ⟨g0, hg0⟩ := List.exists_mem_of_ne_nil g hne
      unfold State.garbage filterM at hg
      rcases ev_filterM_mem S.isGarbage g0 S.msgs [] g hg hg0 with h1 | ⟨h1, _⟩
      · simp at h1
      have hlt : (factsMinus S.msgs g).length < S.msgs.length := by
        unfold factsMinus
        apply List.length_filter_lt_length_iff_exists.2
        refine ⟨g0, h1, ?_⟩
        simp [(ev_factsHas_iff g g0).2 hg0]
      simp only [ev_gcState]
      omega
    · simp only [h32, decide_false, orM_false] at hdue
      have hs : S.staleLed.length ≠ 0 := by
        have := Except.ok.inj hdue
        simpa using this
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S.staleLed (by intro e; rw [e] at hs; simp at hs)
      unfold State.staleLed at ht
      obtain ⟨p, hp, hpt⟩ := List.mem_filterMap.1 ht
      have hpt' : p.1 = t := by
        by_cases ho : S.over p.1 = true
        · simp [ho] at hpt; exact hpt
        · simp [ho] at hpt
      have hlt : (S.ledLog.filter (fun p => !intsHas S.staleLed p.1)).length < S.ledLog.length := by
        apply List.length_filter_lt_length_iff_exists.2
        refine ⟨p, hp, ?_⟩
        have hin : intsHas S.staleLed p.1 = true := by
          unfold intsHas; rw [List.any_eq_true]; exact ⟨t, ht, by simp [hpt']⟩
        simp [hin]
      simp only [ev_gcState]
      omega

/-- **`gcLoop` under `Sim`**: it ends without a verdict, at a state related by `Sim`, a `GC` frame of
the first. -/
theorem Sim.gcLoop {cfg : Config} {σ : PState} {V : SID → NodeV} (hP : PInv σ) :
    ∀ (fuel : Nat) (S : State), Sim cfg S σ V → S.msgs.length + S.ledLog.length < fuel →
      ∃ S1, gcLoop fuel S = .ok (S1, none) ∧ Sim cfg S1 σ V ∧ GCFrame S S1 := by
  intro fuel
  induction fuel with
  | zero => intro S _ h; omega
  | succ fuel ih =>
    intro S hS hlt
    have hdue_ok : ∃ d, S.gcDue = .ok d := by
      obtain ⟨g, hg⟩ := hS.garbage_ok hP
      unfold State.gcDue; rw [hg]; simp only [ev_ok_bind, ev_pure]
      cases decide (g.length ≥ gcBatch) <;> simp
    obtain ⟨d, hd⟩ := hdue_ok
    cases d with
    | false =>
      refine ⟨S, ?_, hS, GCFrame.refl S⟩
      unfold HraftCheck.gcLoop; rw [hd]; rfl
    | true =>
      obtain ⟨S', hgc, hfr, hdec⟩ := hS.gc_step hP hd
      obtain ⟨hS', hviol⟩ := sim_gc cfg S S' σ V hS hgc
      obtain ⟨S1, hl, hS1, hfr1⟩ := ih S' hS' (by omega)
      refine ⟨S1, ?_, hS1, hfr.trans hfr1⟩
      unfold HraftCheck.gcLoop
      rw [hd]
      simp only [ev_ok_bind, ev_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgc,
        hS'.violated, bne_self_eq_false]
      exact hl

/-! ## Taking a report -/

/-- **`Checker.next` taken apart**: under `Sim` (and raft's invariant), the collector takes `ev` if,
from every state the `GC` steps can reach (`Sim`, a `GC` frame), the step takes it to a state where
nothing is violated. -/
theorem ev_takes_of_step {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} {ev : Event}
    (P : State → Prop) (hS : Sim cfg S σ V) (hP : PInv σ)
    (hstep : ∀ S1, Sim cfg S1 σ V → GCFrame S S1 →
      ∃ S2 notes, S1.step ev = .ok (some (S2, notes)) ∧ violated S2 = [] ∧ P S2) :
    ∃ S2, Takes S ev S2 ∧ P S2 := by
  obtain ⟨S1, hl, hS1, hfr⟩ := Sim.gcLoop hP (gcFuel S) S hS (by unfold gcFuel; omega)
  obtain ⟨S2, notes, hst, hv, hP2⟩ := hstep S1 hS1 hfr
  refine ⟨S2, ⟨{ state := S2 }, ?_, rfl, rfl⟩, hP2⟩
  unfold Checker.next
  simp only [Bool.false_eq_true, ↓reduceIte, hl, ev_ok_bind, hst, hv, bne_self_eq_false]
  rfl


/-! ## The step taken apart (B 765-790) -/

theorem beq_false_of_ne {a b : Str} (h : a ≠ b) : (a == b) = false := by simp [h]

theorem step_ok {s : State} {ev : Event} {e n : Str} {ns ns1 ns2 : State} {tn : SSet} {k : Nat}
    {junk : List Int} {notes : SSet}
    (hE : ev.e_ = .ok e) (hEnd : e ≠ go!"End") (hb : s.bind ev = .ok (some ns)) (hn : ev.node_ = .ok n)
    (hr : s.replied ns ev = .ok ns1) (ht : s.track ns1 n ev = .ok ns2) (htn : s.stepTn n e ev = .ok tn)
    (hk : s.idx n = .ok k) (hj : s.stepJunk n e k ev = .ok junk) (hno : s.notes n ev = .ok notes) :
    s.step ev = .ok (some ({ ns2 with tn, junk, i := s.i + 1 }, notes.union (ns2.viol.minus s.viol))) := by
  unfold State.step
  simp only [hE, ev_ok_bind, beq_iff_eq, hEnd, ↓reduceIte, hb, hn, hr, ht, htn, hk, hj, hno, ev_pure]

/-- `Replied` for a report that is no RPC's and no boot: nothing. -/
theorem replied_local {s ns : State} {ev : Event} {e : Str} (hE : ev.e_ = .ok e)
    (h1 : e ≠ go!"rpc.reply") (h2 : e ≠ go!"rpc.send") (h3 : e ≠ go!"rpc.recv") (h4 : e ≠ go!"boot") :
    s.replied ns ev = .ok ns := by
  unfold State.replied State.repliedDone State.repliedPending
  simp only [hE, ev_ok_bind, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h4, andM_false, Bool.false_eq_true, ↓reduceIte, ev_pure]

/-- `tn'` unchanged. -/
theorem stepTn_same {s : State} {n e : Str} {ev : Event} (h1 : e ≠ go!"rpc.recv") (h2 : e ≠ go!"role")
    (h3 : e ≠ go!"rpc.reply") (h4 : e ≠ go!"boot") : s.stepTn n e ev = .ok s.tn := by
  unfold State.stepTn
  simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, andM_false,
    Bool.false_eq_true, ↓reduceIte, ev_ok_bind, ev_pure]

/-- `Replaces` off a snapshot install. -/
theorem replaces_false {s : State} {n : Str} {ev : Event} {e : Str} (hE : ev.e_ = .ok e)
    (h : e ≠ go!"snap.store") : s.replaces n ev = .ok false := by
  unfold State.replaces
  simp only [hE, ev_ok_bind, beq_false_of_ne h, andM_false, ev_pure, Bool.not_false,
    ↓reduceIte]

/-- `junk'` unchanged (no snapshot store, no boot, and no `log.delete` of a junk log). -/
theorem stepJunk_same {s : State} {n e : Str} {k : Nat} {ev : Event} (hE : ev.e_ = .ok e)
    (h1 : e ≠ go!"snap.store") (h2 : e ≠ go!"boot") (h3 : e = go!"log.delete" → s.junk[k]! ≤ 0) :
    s.stepJunk n e k ev = .ok s.junk := by
  unfold State.stepJunk
  rw [replaces_false hE h1]
  simp only [andM_false, ev_ok_bind, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h2]
  by_cases hd : e = go!"log.delete"
  · have := h3 hd
    simp only [hd, beq_self_eq_true, ↓reduceIte, decide_eq_false (show ¬ (s.junk[k]! > 0) by omega),
      andM_false, andM_true, ev_ok_bind, Bool.false_eq_true, ev_pure]
  · simp only [beq_false_of_ne hd, andM_false, ev_ok_bind, Bool.false_eq_true, ↓reduceIte, ev_pure]

/-- `CommitRec` of a report that commits nothing. -/
theorem commitRecOf_none {s : State} {n : Str} {ev : Event} {e : Str} (hE : ev.e_ = .ok e)
    (h1 : e ≠ go!"rpc.send") (h2 : e ≠ go!"rpc.reply") (h3 : e ≠ go!"fsm.apply") (h4 : e ≠ go!"snap.store") :
    s.commitRecOf n ev = .ok {} := by
  unfold State.commitRecOf
  simp only [hE, ev_ok_bind, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
    andM_false, Bool.false_eq_true, ↓reduceIte, Bool.or_self, ev_pure]

theorem ev_isPrefix_nil (l : List HraftCheck.Entry) : isPrefix [] l = .ok true := by
  unfold isPrefix subSeq
  simp [entriesEqual]

/-- `LeaderCompleteness` with no commit and no election won. -/
theorem lcBad_noWin {s out : State} {k : Nat} {t : Int}
    (h : ¬ (s.role[k]! ≠ leader ∧ out.role[k]! = leader)) :
    s.leaderCompletenessBad out k false t [] = .ok false := by
  unfold State.leaderCompletenessBad
  by_cases h1 : s.role[k]! = leader
  · simp only [Bool.false_eq_true, ↓reduceIte, ev_ok_bind, ev_pure, h1, bne_self_eq_false, Bool.not_false,
      Bool.true_and, Bool.false_and]
  · have h2 : out.role[k]! ≠ leader := fun e => h ⟨h1, e⟩
    simp only [Bool.false_eq_true, ↓reduceIte, ev_ok_bind, ev_pure, beq_false_of_ne h2, Bool.and_false]

/-- `Track`'s successor without a commit: `chain`, `termLen`, `srvLen` kept. -/
def keepTrack (s ns : State) : State := { ns with chain := s.chain, termLen := s.termLen, srvLen := s.srvLen }

/-- **`Track` for a report that commits nothing**: `chain`, `termLen`, `srvLen` kept, and no
violation, given each property's condition. -/
theorem track_noCommit' {s ns : State} {n : Str} {ev : Event} {e : Str} {k : Nat}
    (hE : ev.e_ = .ok e) (hrec : s.commitRecOf n ev = .ok {}) (hk : s.idx n = .ok k)
    (hfsm : e ≠ go!"fsm.apply") (hboot : e ≠ go!"boot")
    (hb3 : s.leaderCompletenessBad (keepTrack s ns) k false 0 [] = .ok false)
    (hb4 : s.logMatchingBad (keepTrack s ns) k (!entriesEqual (ns.log[k]!) (s.log[k]!)) = false)
    (hb5 : (keepTrack s ns).committedEntriesPreservedBad k false (!entriesEqual (ns.log[k]!) (s.log[k]!)) =
      .ok false)
    (hb6 : ¬ ns.currentTerm[k]! < s.currentTerm[k]!)
    (hb8 : isPrefix (ns.snap[k]!) (ns.log[k]!) = .ok true)
    (hb9 : entriesEqual (ns.snap[k]!) (s.snap[k]!) = true)
    (hb10 : ¬ ns.base[k]! > (ns.snap[k]!).length)
    (hb11 : ¬ ns.lastApplied[k]! < s.lastApplied[k]!) :
    s.track ns n ev = .ok { keepTrack s ns with viol := s.viol } := by
  unfold State.track
  simp only [hrec, ev_ok_bind, hk, hE, beq_false_of_ne hboot]
  have hout : s.trackOut ns {} k [] = .ok (keepTrack s ns) := by
    unfold State.trackOut keepTrack
    simp
  simp only [show decide ((({} : CommitRec)).c > 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    ev_pure, ev_ok_bind]
  rw [hout]
  simp only [ev_ok_bind]
  unfold State.trackViol
  have hb2 : State.stateMachineSafetyBad (keepTrack s ns) ev = .ok false := by
    unfold State.stateMachineSafetyBad
    simp [hE, beq_false_of_ne hfsm]
  have e1 : (keepTrack s ns).log = ns.log := rfl
  have e2 : (keepTrack s ns).snap = ns.snap := rfl
  have e3 : (keepTrack s ns).currentTerm = ns.currentTerm := rfl
  have e4 : (keepTrack s ns).base = ns.base := rfl
  have e5 : (keepTrack s ns).lastApplied = ns.lastApplied := rfl
  have e6 : (keepTrack s ns).role = ns.role := rfl
  simp only [show decide ((({} : CommitRec)).c > 0) = false by decide, State.commitSafetyBad, andM_false,
    ev_ok_bind, hb2, e1, e2, e3, e4, e5, e6, hb3, hb4, hb5, hb8, hb9, Bool.not_true,
    Bool.false_and, Bool.true_and, Bool.and_false, Bool.not_false, decide_eq_false hb6, decide_eq_false hb10,
    decide_eq_false hb11, Bool.and_self, notM_ok, ev_pure]
  simp only [violAdd, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte]

theorem track_noCommit {s ns : State} {n : Str} {ev : Event} {e : Str} {k : Nat}
    (hE : ev.e_ = .ok e) (hrec : s.commitRecOf n ev = .ok {}) (hk : s.idx n = .ok k)
    (hfsm : e ≠ go!"fsm.apply") (hboot : e ≠ go!"boot")
    (hb3 : ¬ (s.role[k]! ≠ leader ∧ ns.role[k]! = leader))
    (hb4 : s.logMatchingBad (keepTrack s ns) k (!entriesEqual (ns.log[k]!) (s.log[k]!)) = false)
    (hb5 : (keepTrack s ns).committedEntriesPreservedBad k false (!entriesEqual (ns.log[k]!) (s.log[k]!)) =
      .ok false)
    (hb6 : ¬ ns.currentTerm[k]! < s.currentTerm[k]!)
    (hb8 : isPrefix (ns.snap[k]!) (ns.log[k]!) = .ok true)
    (hb9 : entriesEqual (ns.snap[k]!) (s.snap[k]!) = true)
    (hb10 : ¬ ns.base[k]! > (ns.snap[k]!).length)
    (hb11 : ¬ ns.lastApplied[k]! < s.lastApplied[k]!) :
    s.track ns n ev = .ok { keepTrack s ns with viol := s.viol } :=
  track_noCommit' hE hrec hk hfsm hboot (lcBad_noWin (out := keepTrack s ns) (t := 0) hb3) hb4 hb5 hb6 hb8 hb9
    hb10 hb11

/-- `LogMatching` and `CommittedEntriesPreserved` when the log is unchanged. -/
theorem logMatchingBad_same {s out : State} {k : Nat} : s.logMatchingBad out k false = false := rfl

theorem cepBad_same {out : State} {k : Nat} : out.committedEntriesPreservedBad k false false = .ok false := rfl

theorem entriesEqual_ne_false {a b : List HraftCheck.Entry} (h : a = b) : (!entriesEqual a b) = false := by
  rw [h, entriesEqual_refl]; rfl


/-! ## Per-node updates -/

theorem setAt_nat {α : Type} (a : List α) (k : Nat) (v : α) : setAt a (k : Int) v = a.set k v := by
  unfold setAt; simp [show ¬ ((k : Int) < 0) by omega]

theorem get!_of {α : Type} [Inhabited α] {l : List α} {k : Nat} {v : α} (h : l[k]? = some v) : l[k]! = v := by
  rw [List.getElem!_eq_getElem?_getD, h]; rfl

theorem set_get?_self {α : Type} {l : List α} {k : Nat} {v w : α} (h : l[k]? = some w) :
    (l.set k v)[k]? = some v := by
  have hk : k < l.length := by
    rcases Nat.lt_or_ge k l.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  simp [List.getElem?_set_self hk]

theorem set_get?_ne {α : Type} (l : List α) {k j : Nat} (v : α) (h : j ≠ k) : (l.set k v)[j]? = l[j]? := by
  rw [List.getElem?_set_ne (Ne.symm h)]

/-- **`Sim` kept by a step** (general form): every new fact, leader, vote and leader log is an old one or
justified by itself; the commit summaries and `viol` kept; the views' stores and announced writes kept. -/
theorem Sim.frameG {cfg : Config} {S S' : State} {σ : PState} {V V' : SID → NodeV} (hS : Sim cfg S σ V)
    (hcfg : S'.cfg = S.cfg)
    (hmsgs : ∀ m ∈ S'.msgs, m ∈ S.msgs ∨ FactOk σ m) (hmsup : ∀ m ∈ S.msgs, m ∈ S'.msgs)
    (hlead : ∀ l ∈ S'.leaders, l ∈ S.leaders ∨ ∃ (ℓ : SID) (T : Nat), l = ⟨nameOf ℓ, T⟩ ∧ σ.leader T = some ℓ)
    (hvotes : ∀ v ∈ S'.votes, v ∈ S.votes ∨ ∃ (j c : SID) (T : Nat), v = ⟨nameOf j, T, nameOf c⟩ ∧
      ((∃ L b, σ.votes j T = some (c, L, b)) ∨
        ((V' j).ann = some (.vterm T) ∧ (V' j).dur.vcand = c ∧ σ.votes j T = none)))
    (hll : ∀ p ∈ S'.ledLog, p ∈ S.ledLog ∨ ∃ (ℓ : SID) (T : Nat), p.1 = T ∧ σ.leader T = some ℓ ∧
      (p.2 = logOf (σ.llog T) ∨ ∃ first es, (V' ℓ).ann = some (.store first es) ∧ LeadApp σ ℓ (V' ℓ) ∧
        (V' ℓ).dur.term = T ∧ p.2 = logOf (σ.llog T ++ es)))
    (hchain : S'.chain = S.chain) (htl : S'.termLen = S.termLen) (hviol : S'.viol = S.viol)
    (htn : ∀ n ∈ S'.tn, n ∈ S.tn ∨ ∃ m ∈ S.msgs, m.type = go!"timeoutnow" ∧ m.dst = n)
    (hdur : ∀ j, (V' j).dur = (V j).dur) (hann : ∀ j w, (V j).ann = some w → (V' j).ann = some w)
    (hnodes : ∀ j ∈ σ.srvs, ∃ k, SimNode S' k j (V' j))
    (hI3 : ∀ j ∈ σ.srvs, (V' j).role = leader →
      ⟨nameOf j, ((V' j).cur.term : Int)⟩ ∈ S'.leaders ∧ σ.leader (V' j).cur.term = some j ∧
        (V' j).dur.log = σ.llog (V' j).cur.term)
    (hI4 : ∀ j ∈ σ.srvs, ∀ k : Nat, S'.cfg.server[k]? = some (nameOf j) →
      ∃ n : Nat, S'.srvLen[k]? = some (n : Int) ∧ n ≤ S'.chain.length ∧ n ≤ (σ.srv j).dur.1)
    (hI6 : ∀ j ∈ σ.srvs, (V' j).cur.vterm ≤ (V' j).cur.term ∧ (0 < (V' j).cur.vterm →
      ∃ c : SID, ⟨nameOf j, ((V' j).cur.vterm : Int), nameOf c⟩ ∈ S'.votes ∧
        ((V' j).cur.vterm = (V' j).cur.term → c = (V' j).cur.vcand)))
    (hLI : LogInv S' σ V') (hcom : SimC S' σ V')
    : Sim cfg S' σ V' where
  cfg := by rw [hcfg]; exact hS.cfg
  nodes := hnodes
  logs := hLI
  com := hcom
  log := by intro j hj; rw [hdur]; exact hS.log j hj
  term := by intro j hj; rw [hdur]; exact hS.term j hj
  leaderOk := hI3
  srvLen := hI4
  voteRec := hI6
  facts := by
    intro m hm
    rcases hmsgs m hm with h | h
    · exact hS.facts m h
    · exact h
  leaders := by
    intro l hl
    rcases hlead l hl with h | h
    · exact hS.leaders l h
    · exact h
  votes := by
    intro v hv
    rcases hvotes v hv with hv' | h
    · obtain ⟨j, c, T, h1, h2⟩ := hS.votes v hv'
      refine ⟨j, c, T, h1, ?_⟩
      rcases h2 with h2 | ⟨a, b, c'⟩
      · exact Or.inl h2
      · exact Or.inr ⟨hann j _ a, by rw [hdur]; exact b, c'⟩
    · exact h
  ledLog := by
    intro p hp
    rcases hll p hp with hp' | h
    · obtain ⟨ℓ, T, h1, h2, h3⟩ := hS.ledLog p hp'
      refine ⟨ℓ, T, h1, h2, ?_⟩
      rcases h3 with h3 | ⟨first, es, ha, hla, ht, he⟩
      · exact Or.inl h3
      · refine Or.inr ⟨first, es, hann ℓ _ ha, ?_, by rw [hdur]; exact ht, he⟩
        obtain ⟨es', h1, h2, h3, h4, h5⟩ := hla
        refine ⟨es', ?_, h2, ?_, ?_, ?_⟩
        · rw [hdur]; exact hann ℓ _ h1
        · rw [hdur]; exact h3
        · rw [hdur]; exact h4
        · rw [hdur]; exact h5
    · exact h
  chain := by rw [hchain]; exact hS.chain
  termLen := by rw [htl, hchain]; exact hS.termLen
  viol := by rw [hviol]; exact hS.viol
  tn := by
    intro n hn
    rcases htn n hn with hn' | ⟨m, hm, h1, h2⟩
    · obtain ⟨m, hm, h1, h2⟩ := hS.tn n hn'
      exact ⟨m, hmsup m hm, h1, h2⟩
    · exact ⟨m, hmsup m hm, h1, h2⟩

/-- **`Sim` kept by a step that changes only per-node fields** (and maybe removes from `tn`): the views'
stores are kept, an announced write is kept, and every node's fields are its new view's. -/
theorem Sim.frame {cfg : Config} {S S' : State} {σ : PState} {V V' : SID → NodeV} (hS : Sim cfg S σ V)
    (hcfg : S'.cfg = S.cfg) (hmsgs : S'.msgs = S.msgs) (hlead : S'.leaders = S.leaders)
    (hvotes : S'.votes = S.votes) (hll : S'.ledLog = S.ledLog) (hchain : S'.chain = S.chain)
    (htl : S'.termLen = S.termLen) (hviol : S'.viol = S.viol)
    (htn : ∀ n ∈ S'.tn, n ∈ S.tn ∨ ∃ m ∈ S.msgs, m.type = go!"timeoutnow" ∧ m.dst = n)
    (hdur : ∀ j, (V' j).dur = (V j).dur) (hann : ∀ j w, (V j).ann = some w → (V' j).ann = some w)
    (hnodes : ∀ j ∈ σ.srvs, ∃ k, SimNode S' k j (V' j))
    (hI3 : ∀ j ∈ σ.srvs, (V' j).role = leader →
      ⟨nameOf j, ((V' j).cur.term : Int)⟩ ∈ S'.leaders ∧ σ.leader (V' j).cur.term = some j ∧
        (V' j).dur.log = σ.llog (V' j).cur.term)
    (hI4 : ∀ j ∈ σ.srvs, ∀ k : Nat, S'.cfg.server[k]? = some (nameOf j) →
      ∃ n : Nat, S'.srvLen[k]? = some (n : Int) ∧ n ≤ S'.chain.length ∧ n ≤ (σ.srv j).dur.1)
    (hI6 : ∀ j ∈ σ.srvs, (V' j).cur.vterm ≤ (V' j).cur.term ∧ (0 < (V' j).cur.vterm →
      ∃ c : SID, ⟨nameOf j, ((V' j).cur.vterm : Int), nameOf c⟩ ∈ S'.votes ∧
        ((V' j).cur.vterm = (V' j).cur.term → c = (V' j).cur.vcand)))
    (hLI : LogInv S' σ V') (hcom : SimC S' σ V')
    : Sim cfg S' σ V' :=
  hS.frameG hcfg (fun m hm => Or.inl (hmsgs ▸ hm)) (fun m hm => hmsgs ▸ hm) (fun l hl => Or.inl (hlead ▸ hl))
    (fun v hv => Or.inl (hvotes ▸ hv)) (fun p hp => Or.inl (hll ▸ hp)) hchain htl hviol htn hdur hann hnodes
    hI3 hI4 hI6 hLI hcom

/-- Another node's fields, kept. -/
theorem SimNode.frame {S S' : State} {k : Nat} {j : SID} {v : NodeV} (h : SimNode S k j v)
    (hcfg : S'.cfg = S.cfg) (hready : S'.ready = S.ready)
    (h1 : S'.currentTerm[k]? = S.currentTerm[k]?) (h2 : S'.voteTerm[k]? = S.voteTerm[k]?)
    (h3 : S'.voteFor[k]? = S.voteFor[k]?) (h4 : S'.log[k]? = S.log[k]?) (h5 : S'.snap[k]? = S.snap[k]?)
    (h6 : S'.base[k]? = S.base[k]?) (h7 : S'.junk[k]? = S.junk[k]?) (h8 : S'.role[k]? = S.role[k]?)
    (h9 : S'.lastApplied[k]? = S.lastApplied[k]?) (h10 : S'.pending[k]? = S.pending[k]?) :
    SimNode S' k j v := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact ⟨hcfg ▸ a1, hready ▸ a2, h1 ▸ a3, h2 ▸ a4, h3 ▸ a5, h4 ▸ a6, h5 ▸ a7, h6 ▸ a8, h7 ▸ a9, h8 ▸ a10,
    h9 ▸ a11, h10 ▸ a12⟩

theorem upd_self {α : Type} (f : SID → α) (i : SID) (a : α) : upd f i a i = a := by
  unfold upd; simp

theorem upd_ne {α : Type} (f : SID → α) {i j : SID} (a : α) (h : j ≠ i) : upd f i a j = f j := by
  unfold upd; simp [h]

/-- Under `Sim`, another server's position differs. -/
theorem Sim.pos_ne' {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (_hS : Sim cfg S σ V)
    {i j : SID} {k k' : Nat} (hk : SimNode S k i (V i)) (hk' : SimNode S k' j (V j)) (hij : j ≠ i) : k' ≠ k :=
  pos_ne hk.1 hk'.1 hij


/-! ## Bits -/

theorem lor_land_ne_left {a b f : Nat} (h : a &&& f ≠ 0) : (a ||| b) &&& f ≠ 0 := by
  intro h0; apply h
  apply Nat.eq_of_testBit_eq; intro j
  have := congrArg (fun x => Nat.testBit x j) h0
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this ⊢
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> cases hf : f.testBit j <;> simp_all

theorem lor_land_ne_right {a b f : Nat} (h : b &&& f ≠ 0) : (a ||| b) &&& f ≠ 0 := by
  intro h0; apply h
  apply Nat.eq_of_testBit_eq; intro j
  have := congrArg (fun x => Nat.testBit x j) h0
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this ⊢
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> cases hf : f.testBit j <;> simp_all

theorem atNode_need {ev : Event} {n : Str} {f : Nat} (h : ev.has &&& f ≠ 0) : (atNode n ev).has &&& f ≠ 0 :=
  lor_land_ne_left h

theorem atNode_node (ev : Event) (n : Str) : (atNode n ev).has &&& fNode ≠ 0 :=
  lor_land_ne_right (by decide)


/-! ## A node's own write report (stable.set, log.store, log.delete) -/

/-- The state after a node's own write report: the binding's successor with `Track`'s frame. -/
def writeSucc (S1 ns : State) : State :=
  { { keepTrack S1 ns with viol := S1.viol } with tn := S1.tn, junk := S1.junk, i := S1.i + 1 }

/-- **The step of a write report** that commits nothing: the binding's successor `ns`, `Track`'s frame
(given each property), `tn` and `junk` kept. -/
theorem step_write {S1 : State} {ev : Event} {e n : Str} {k : Nat} {ns : State}
    (hE : ev.e_ = .ok e) (he : e = go!"stable.set" ∨ e = go!"log.store" ∨ e = go!"log.delete")
    (hn : ev.node_ = .ok n) (hidx : S1.idx n = .ok k) (hb : S1.bind ev = .ok (some ns))
    (hno : ∃ notes, S1.notes n ev = .ok notes) (hjunk : S1.junk[k]! ≤ 0)
    (hb3 : ¬ (S1.role[k]! ≠ leader ∧ ns.role[k]! = leader))
    (hb4 : S1.logMatchingBad (keepTrack S1 ns) k (!entriesEqual (ns.log[k]!) (S1.log[k]!)) = false)
    (hb5 : (keepTrack S1 ns).committedEntriesPreservedBad k false (!entriesEqual (ns.log[k]!) (S1.log[k]!)) =
      .ok false)
    (hb6 : ¬ ns.currentTerm[k]! < S1.currentTerm[k]!)
    (hb8 : isPrefix (ns.snap[k]!) (ns.log[k]!) = .ok true)
    (hb9 : entriesEqual (ns.snap[k]!) (S1.snap[k]!) = true)
    (hb10 : ¬ ns.base[k]! > (ns.snap[k]!).length)
    (hb11 : ¬ ns.lastApplied[k]! < S1.lastApplied[k]!) :
    ∃ notes, S1.step ev = .ok (some (writeSucc S1 ns, notes)) := by
  obtain ⟨notes, hno⟩ := hno
  have hne : ∀ x, x ∈ [go!"End", go!"boot", go!"rpc.send", go!"rpc.reply", go!"rpc.recv", go!"role",
      go!"fsm.apply", go!"snap.store"] → e ≠ x := by
    intro x hx h
    rcases he with h' | h' | h' <;> rw [h'] at h <;> subst h <;> revert hx <;> decide
  have htrack := track_noCommit (ns := ns) (n := n) hE
    (commitRecOf_none hE (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))) hidx
    (hne _ (by simp)) (hne _ (by simp)) hb3 hb4 hb5 hb6 hb8 hb9 hb10 hb11
  have hst := step_ok hE (hne _ (by simp)) hb hn
    (replied_local hE (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)))
    htrack (stepTn_same (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp)) (hne _ (by simp))) hidx
    (stepJunk_same hE (hne _ (by simp)) (hne _ (by simp)) (fun _ => hjunk)) hno
  exact ⟨_, hst⟩

/-- `violated` after a step that keeps the leaders, the votes and `viol`. -/
theorem violated_keep {S1 S2 : State} (hS : violated S1 = []) (hl : S2.leaders = S1.leaders)
    (hv : S2.votes = S1.votes) (hvi : S2.viol = S1.viol) : violated S2 = [] := by
  unfold HraftCheck.violated State.electionSafety State.oneVotePerTerm at hS ⊢
  rw [hl, hv, hvi]; exact hS

/-- A node's durable state is its stores' when nothing is announced. -/
theorem NodeV.cur_none {v : NodeV} (h : v.ann = none) : v.cur = v.dur := by
  unfold NodeV.cur Dur.after; rw [h]

theorem annV_dur (V : SID → NodeV) (i : SID) (w : Write) (j : SID) : (annV V i w j).dur = (V j).dur := by
  unfold annV upd; split
  · rename_i e; subst e; rfl
  · rfl

theorem annV_ann {V : SID → NodeV} {i : SID} (w : Write) (hi : (V i).ann = none) (j : SID) (w' : Write)
    (h : (V j).ann = some w') : (annV V i w j).ann = some w' := by
  unfold annV upd
  split
  · rename_i e; subst e; rw [hi] at h; cases h
  · exact h

theorem annV_self (V : SID → NodeV) (i : SID) (w : Write) : annV V i w i = { V i with ann := some w } := by
  unfold annV; exact upd_self _ _ _

theorem annV_ne (V : SID → NodeV) {i j : SID} (w : Write) (h : j ≠ i) : annV V i w j = V j := by
  unfold annV; exact upd_ne _ _ h

/-! ### `SimC` after a report that commits nothing (helper se) -/

/-- Terms unchanged: none lowered. -/
theorem terms_same {S S' : State} (h : S'.currentTerm = S.currentTerm) :
    ∀ (k : Nat) (a b : Int), S.currentTerm[k]? = some a → S'.currentTerm[k]? = some b → a ≤ b := by
  intro k a b ha hb
  rw [h, ha] at hb
  cases hb
  exact Int.le_refl _

/-- One term raised: none lowered. -/
theorem setInt_raise {l : List Int} {k : Nat} {v w : Int} (hk : l[k]? = some w) (hv : w ≤ v) :
    (setInt l k v).length = l.length ∧
      ∀ (j : Nat) (a b : Int), l[j]? = some a → (setInt l k v)[j]? = some b → a ≤ b := by
  refine ⟨by unfold setInt; rw [setAt_nat]; exact List.length_set .., ?_⟩
  intro j a b ha hb
  by_cases hj : j = k
  · subst hj
    unfold setInt at hb; rw [setAt_nat, set_get?_self hk] at hb
    rw [hk] at ha; cases ha; cases hb; exact hv
  · unfold setInt at hb; rw [setAt_nat, set_get?_ne _ _ hj, ha] at hb
    cases hb; exact Int.le_refl _

/-- **`SimC` after node `i`'s write `w` announced** (no commit index, `chain`, leader or leader log
moved; terms only raised), given the write's cut. -/
theorem SimC.ann {S S' : State} {σ : PState} {V : SID → NodeV} {i : SID} {w : Write} (h : SimC S σ V)
    (hcfg : S'.cfg = S.cfg) (hci : S'.commitIndex = S.commitIndex)
    (hcf : S'.confirmed.length = S.confirmed.length) (hch : S'.chain = S.chain)
    (hl : S'.leaders = S.leaders) (hll : S'.ledLog = S.ledLog)
    (hlen : S'.currentTerm.length = S.currentTerm.length)
    (hle : ∀ (k : Nat) (a b : Int), S.currentTerm[k]? = some a → S'.currentTerm[k]? = some b → a ≤ b)
    (hcut : i ∈ σ.srvs → AnnCut σ i { V i with ann := some w })
    (hmsg : ∀ m ∈ S.msgs, m ∈ S'.msgs) (hnone : (V i).ann = none)
    (hterm : (V i).dur.term ≤ (w.apply (V i).dur).term) : SimC S' σ (annV V i w) :=
  h.terms hcfg hci hcf hch hl hll hlen hle (fun j hj => by
    by_cases e : j = i
    · subst e; rw [annV_self]; exact hcut hj
    · rw [annV_ne _ _ e]; exact h.annCut j hj) hmsg
    (fun j => by
      by_cases e : j = i
      · subst e; rw [annV_self]
      · rw [annV_ne _ _ e])
    (fun j _ => by
      by_cases e : j = i
      · subst e; rw [annV_self, NodeV.cur_none hnone]
        show (V j).dur.term ≤ (w.apply (V j).dur).term
        exact hterm
      · rw [annV_ne _ _ e]; exact Nat.le_refl _)

/-- A stable-store write's cut (it moves no log). -/
theorem annCut_stable {σ : PState} {i : SID} {v : NodeV} {w : Write} (hw : ∀ f es, w ≠ .store f es)
    (hw2 : ∀ mn mx, w ≠ .del mn mx) (hw3 : ∀ T, w ≠ .vterm T) : AnnCut σ i { v with ann := some w } :=
  AnnCut.stable rfl hw hw2 hw3


theorem ne_false_of_log {ns S1 : State} {k : Nat} (h : ns.log = S1.log) :
    (!entriesEqual (ns.log[k]!) (S1.log[k]!)) = false := by
  rw [h]; exact entriesEqual_ne_false rfl


/-! ## Sets built by a conditional fold (`Granted`, `PreGranted`), quorums -/

theorem foldl_cond_setAdd (p : Str → Bool) (xs : List Str) : ∀ (init : SSet), SSorted init →
    SSorted (xs.foldl (fun out j => if p j then setAdd out j else out) init) ∧
    ∀ y, y ∈ xs.foldl (fun out j => if p j then setAdd out j else out) init ↔ y ∈ init ∨ (y ∈ xs ∧ p y = true) := by
  induction xs with
  | nil => intro init h; simp [h]
  | cons x xs ih =>
    intro init hi
    simp only [List.foldl_cons]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (setAdd init x) (ev_setAdd_sorted hi x)
      refine ⟨h1, fun y => ?_⟩
      rw [h2, ev_mem_setAdd]
      constructor
      · rintro ((h | rfl) | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_self, hp⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ h, h'⟩
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨h, h'⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih init hi
      refine ⟨h1, fun y => ?_⟩
      rw [h2]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem _ h, h'⟩
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact absurd h' hp
          · exact Or.inr ⟨h, h'⟩

/-- Under `Sim` and `PInv`, the checker has as many servers as raft. -/
theorem Sim.server_length {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    (hP : PInv σ) : S.cfg.server.length = σ.srvs.length := by
  have hnd : σ.srvs.Nodup := hP.1.2.2.1
  have hmapnd : (σ.srvs.map nameOf).Nodup := List.Pairwise.map nameOf (fun _ _ h e => h (ev_nameOf_inj e)) hnd
  rw [h.cfg.1, h.cfg.2.1]
  apply Nat.le_antisymm
  · have := List.Nodup.length_le_of_subset (ev_setOf_nodup (σ.srvs.map nameOf))
      (fun y hy => (mem_setOf _ y).1 hy)
    simpa using this
  · have := List.Nodup.length_le_of_subset hmapnd (fun y hy => (mem_setOf _ y).2 hy)
    simpa using this

/-- A quorum of distinct other servers, with the node itself, in a set of names: the set is a quorum. -/
theorem quorum_of {cfg : Config} {S : State} {σ : PState} {V : SID → NodeV} (h : Sim cfg S σ V)
    (hP : PInv σ) {i : SID} (Q : List SID) (hQ : Q.Nodup) (hQi : ∀ j ∈ Q, j ≠ i)
    (hlen : σ.srvs.length < 2 * (Q.length + 1)) (X : SSet) (hX : X.Nodup) (hiX : nameOf i ∈ X)
    (hQX : ∀ j ∈ Q, nameOf j ∈ X) : S.isQuorum X = true := by
  unfold State.isQuorum
  have hnd : (nameOf i :: Q.map nameOf).Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.Pairwise.map nameOf (fun _ _ h e => h (ev_nameOf_inj e)) hQ⟩
    intro hm
    obtain ⟨j, hj, e⟩ := List.mem_map.1 hm
    exact hQi j hj (ev_nameOf_inj e)
  have hsub : (nameOf i :: Q.map nameOf) ⊆ X := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hiX
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact hQX j hj
  have hle := List.Nodup.length_le_of_subset hnd hsub
  simp only [List.length_cons, List.length_map] at hle
  rw [h.server_length hP]
  simp; omega

/-! ## Updates of the model's sets -/

theorem mem_votesAdd (l : List VoteRec) (x v : VoteRec) : v ∈ votesAdd l x ↔ v ∈ l ∨ v = x := by
  unfold votesAdd votesHas
  split
  · rename_i h
    rw [List.any_eq_true] at h
    obtain ⟨w, hw, he⟩ := h
    have : w = x := by simpa using he
    subst this
    constructor
    · exact Or.inl
    · rintro (h | rfl); exact h; exact hw
  · simp

theorem mem_leadersAdd (l : List LeaderRec) (x v : LeaderRec) : v ∈ leadersAdd l x ↔ v ∈ l ∨ v = x := by
  unfold leadersAdd leadersHas
  split
  · rename_i h
    rw [List.any_eq_true] at h
    obtain ⟨w, hw, he⟩ := h
    have : w = x := by simpa using he
    subst this
    constructor
    · exact Or.inl
    · rintro (h | rfl); exact h; exact hw
  · simp

theorem mem_termFn_with {α : Type} : ∀ (f : TermFn α) (t : Int) (v : α) (p : Int × α),
    p ∈ f.with t v → p = (t, v) ∨ p ∈ f := by
  intro f
  induction f with
  | nil => intro t v p h; simp [TermFn.with] at h; exact Or.inl h
  | cons q qs ih =>
    intro t v p h
    unfold TermFn.with at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · split at h
        · exact Or.inr (List.mem_cons_of_mem _ h)
        · exact Or.inr h
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inr (h ▸ List.mem_cons_self)
      · rcases ih t v p h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')

theorem anyM_false {α : Type} (f : α → EvalM Bool) : ∀ (l : List α), (∀ x ∈ l, f x = .ok false) →
    anyM l f = .ok false := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    unfold anyM
    rw [h x List.mem_cons_self]
    simp only [ev_ok_bind, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

end HraftSim
end EtcdGrove
end Perennial

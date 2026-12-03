/-
**Causality under reordered delivery** (h150's design, /shared/tmp/zeldovich-proving-3/i76/h150/design.md):
an Accept or Commit `(x, b)` from `l` reaches `p` only once `p` has answered `l`'s Validate `(x, b)`,
if `l` sent one (`causeKey_reachable`). The streams are bags (`Sys.lean`: a delivery takes any message
in flight), so this is causality, not order: `l` sends an Accept or Commit at `b` only after the
ValidateOKs of its whole quorum (l. 61-68), a member answers only from `handleValidate`, which consumes
the Validate, and at most one Validate `(x, b)` goes from `l` to each member (the quorum's acceptors
are distinct).

Per replica (`VSt`), every bookkeeping is `VP`: its RecoverOKs are from distinct acceptors; a
`preparing` one has `rmax = 0` (`rmax > 0` marks a validation started at its ballot, l. 58), no
flag but `preparing`; one with `rmax > 0` is at a recovery ballot, holds `qSize` replies, its
`validateOKs` are distinct members of its quorum; and one that is waiting or decided (`Ready`) has
every member of its quorum among its `validateOKs` (`Comp`). Per block, `CBR nw vk τ (σ, os)`: `σ`'s
bookkeepings come from `τ`'s (`VR`: same ballot, quorum and counted acceptors kept once validating,
new counted acceptors `τ`'s own or `nw`'s), and every Accept/Commit among the outputs is at a
bookkeeping of `σ` at its ballot that is not `preparing` and `Comp`, every Validate at one with
`rmax > 0` to a member of its quorum other than the replica (`OutOK`). The system invariant is
`CauseInv`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Prep

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

open scoped List

theorem ownB_inj {i j : Nat} {b : Int} (hi : ownB i b) (hj : ownB j b) : i = j := by
  unfold ownB at hi hj; rw [hi] at hj; exact_mod_cast hj

section
variable {S : Sys C} {i : Nat} {σ : RState C} {os : List (Out C)}

theorem mem_apply_sent {fr to : Nat} {m : Msg C} :
    (fr, to, m) ∈ (S.apply i σ os).sent ↔ (fr, to, m) ∈ S.sent ∨ (fr = i ∧ Out.send to m ∈ os) := by
  simp only [Sys.apply_sent, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨o, ho, h⟩)
    · exact Or.inl h
    · cases o <;> simp [Out.sendOf] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, ho⟩
  · rintro (h | ⟨rfl, ho⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ho, rfl⟩

theorem mem_apply_evs {p : Nat} {e : Ev C} :
    (p, e) ∈ (S.apply i σ os).evs ↔ (p, e) ∈ S.evs ∨ (p = i ∧ Out.ev e ∈ os) := by
  simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨o, ho, h⟩)
    · exact Or.inl h
    · cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, ho⟩
  · rintro (h | ⟨rfl, ho⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ho, rfl⟩

theorem mem_apply_net {fr to : Nat} {m : Msg C} :
    m ∈ (S.apply i σ os).net fr to → m ∈ S.net fr to ∨ (fr = i ∧ Out.send to m ∈ os) := by
  simp only [Sys.apply_net, List.mem_append]
  rintro (h | h)
  · exact Or.inl h
  · split at h
    · exact Or.inr ⟨by assumption, mem_filterMap_sendTo h⟩
    · cases h

theorem apply_rs_eq (j : Nat) : (S.apply i σ os).rs j = if j = i then σ else S.rs j := by
  simp [upd_apply]

end

namespace Cause

/-! ## Definitions -/

/-- The acceptors of a list of RecoverOKs. -/
def ids (Q : List (PrepareReply C)) : List Nat := Q.map (·.acceptorId)

/-- The recovery quorum of a bookkeeping: its first `qSize` RecoverOKs. -/
def qOf (lb : LbRec C) : List (PrepareReply C) := lb.prepareReplies.take lb.qSize

/-- Waiting, or decided (status ACCEPTED or above). -/
def Ready (lb : LbRec C) : Prop := lb.waiting = true ∨ stACCEPTED ≤ lb.status

/-- A validation started (`rmax > 0`) counted every member of the quorum. -/
def Comp (lb : LbRec C) : Prop := 0 < lb.rmax → ∀ q ∈ ids (qOf lb), q ∈ lb.validateOKs

/-- The per-bookkeeping invariant. -/
structure VP (x : InstId) (lb : LbRec C) : Prop where
  nd : (ids lb.prepareReplies).Nodup
  prep : lb.preparing = true → lb.rmax = 0 ∧ lb.waiting = false ∧ lb.validating = false
  val : 0 < lb.rmax → isInitialBallot lb.lastTriedBallot x = false ∧
    lb.qSize ≤ lb.prepareReplies.length ∧ lb.validateOKs.Nodup ∧
    ∀ a ∈ lb.validateOKs, a ∈ ids (qOf lb)
  comp : Ready lb → Comp lb

def VSt (σ : RState C) : Prop := ∀ x r lb, σ.inst x = some r → r.lb = some lb → VP x lb

/-- A bookkeeping `lb'` that `lb` became. -/
structure St (lb lb' : LbRec C) : Prop where
  ltb : lb'.lastTriedBallot = lb.lastTriedBallot
  prep : lb'.preparing = true → lb.preparing = true
  pos : 0 < lb.rmax → 0 < lb'.rmax ∧ qOf lb' = qOf lb ∧ ∀ a ∈ lb.validateOKs, a ∈ lb'.validateOKs
  zero : lb.rmax = 0 → lb'.rmax = 0 ∨ lb.preparing = true

/-- `σ` is a later state of the replica `τ` within a step; `nw x b a`: `a` may be counted anew at
the bookkeeping of `x` at ballot `b`. -/
structure VR (nw : InstId → Int → Nat → Prop) (τ σ : RState C) : Prop where
  id : σ.id = τ.id
  st : VSt σ
  back : ∀ x r' lb', σ.inst x = some r' → r'.lb = some lb' → ∃ r lb, τ.inst x = some r ∧
    r.lb = some lb ∧ St lb lb' ∧
    ∀ a ∈ lb'.validateOKs, a ∈ lb.validateOKs ∨ a = τ.id ∨ nw x lb.lastTriedBallot a
  fwd : ∀ x r lb, τ.inst x = some r → r.lb = some lb →
    ∃ r' lb', σ.inst x = some r' ∧ r'.lb = some lb'

/-- An Accept or Commit `(x, b)`: `σ`'s bookkeeping of `x` is at `b`, not `preparing`, `Comp`. -/
def AccAt (σ : RState C) (x : InstId) (b : Int) : Prop :=
  ∃ r lb, σ.inst x = some r ∧ r.lb = some lb ∧ lb.lastTriedBallot = b ∧ lb.preparing = false ∧
    Comp lb

/-- A Validate `(x, b)` to `q`: `σ`'s bookkeeping of `x` is at `b`, validating (`rmax > 0`), `q` a
member of its quorum other than the replica. -/
def ValAt (σ : RState C) (q : Nat) (x : InstId) (b : Int) : Prop :=
  ∃ r lb, σ.inst x = some r ∧ r.lb = some lb ∧ lb.lastTriedBallot = b ∧ 0 < lb.rmax ∧
    q ∈ ids (qOf lb) ∧ q ≠ σ.id

/-- An output, judged at the block's final state; ValidateOKs by `vk`. -/
def OutOK (vk : Nat → ValidateOK → Prop) (σ : RState C) : Out C → Prop
  | .send _ (.accept a) => AccAt σ a.x a.ballot
  | .send _ (.commit a) => AccAt σ a.x a.ballot
  | .send q (.validate a) => ValAt σ q a.x a.ballot
  | .send q (.validateOK v) => vk q v
  | _ => True

/-- A block from `τ`. -/
def CBR (nw : InstId → Int → Nat → Prop) (vk : Nat → ValidateOK → Prop) (τ : RState C)
    (p : RState C × List (Out C)) : Prop :=
  VR nw τ p.1 ∧ ∀ o ∈ p.2, OutOK vk p.1 o

/-! ## Lists -/

/-- A duplicate-free list of `|A|` members of `A` is all of `A`. -/
theorem all_of_nodup {A V : List Nat} (hV : V.Nodup) (hsub : ∀ a ∈ V, a ∈ A)
    (hlen : A.length ≤ V.length) : ∀ a ∈ A, a ∈ V := by
  intro a ha
  refine Classical.byContradiction (fun hn => ?_)
  have hs : V ⊆ A.erase a := fun v hv => by
    have hva : v ≠ a := fun h => hn (h ▸ hv)
    exact (List.mem_erase_of_ne hva).mpr (hsub v hv)
  have := hV.length_le_of_subset hs
  rw [List.length_erase_of_mem ha] at this
  have : 0 < A.length := List.length_pos_of_mem ha
  omega

theorem comp_zero {lb : LbRec C} (h : lb.rmax = 0) : Comp lb := fun hp => absurd hp (by omega)

/-- `qSize` distinct counted members of the quorum: all of it. -/
theorem comp_of {x : InstId} {lb : LbRec C} (hv : VP x lb)
    (hlen : lb.qSize ≤ lb.validateOKs.length) : Comp lb := by
  intro hpos
  obtain ⟨-, h1, h2, h3⟩ := hv.val hpos
  refine all_of_nodup h2 h3 ?_
  simp only [ids, qOf, List.length_map, List.length_take]
  omega

theorem inQuorum_ids {lb : LbRec C} {q : Nat} (h : inQuorum lb q = true) : q ∈ ids (qOf lb) := by
  unfold inQuorum at h
  obtain ⟨e, he, hq⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩

/-! ## `St`, `VP` -/

theorem St.refl (lb : LbRec C) : St lb lb :=
  ⟨rfl, id, fun h => ⟨h, rfl, fun _ h => h⟩, fun h => Or.inl h⟩

theorem St.trans {l0 l1 l2 : LbRec C} (h1 : St l0 l1) (h2 : St l1 l2) : St l0 l2 := by
  refine ⟨h2.ltb.trans h1.ltb, fun h => h1.prep (h2.prep h), fun hp => ?_, fun hz => ?_⟩
  · obtain ⟨p1, q1, v1⟩ := h1.pos hp
    obtain ⟨p2, q2, v2⟩ := h2.pos p1
    exact ⟨p2, q2.trans q1, fun a ha => v2 a (v1 a ha)⟩
  · rcases h1.zero hz with h | h
    · rcases h2.zero h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h1.prep h')
    · exact Or.inr h

/-- A bookkeeping rewritten with the fields that matter here unchanged. -/
theorem St.same {lb lb' : LbRec C} (h1 : lb'.lastTriedBallot = lb.lastTriedBallot)
    (h2 : lb'.prepareReplies = lb.prepareReplies) (h3 : lb'.qSize = lb.qSize)
    (h4 : lb'.rmax = lb.rmax) (h5 : lb'.validateOKs = lb.validateOKs)
    (h6 : lb'.preparing = true → lb.preparing = true) : St lb lb' := by
  refine ⟨h1, h6, fun hp => ⟨by rw [h4]; exact hp, by simp only [qOf, h2, h3], fun a ha => by
    rw [h5]; exact ha⟩, fun hz => Or.inl (by rw [h4]; exact hz)⟩

theorem VP.same {x : InstId} {lb lb' : LbRec C} (hv : VP x lb)
    (h1 : lb'.lastTriedBallot = lb.lastTriedBallot) (h2 : lb'.prepareReplies = lb.prepareReplies)
    (h3 : lb'.qSize = lb.qSize) (h4 : lb'.rmax = lb.rmax) (h5 : lb'.validateOKs = lb.validateOKs)
    (h6 : lb'.preparing = true → lb.preparing = true ∧ lb'.waiting = lb.waiting ∧
      lb'.validating = lb.validating)
    (h7 : Ready lb' → Ready lb ∨ Comp lb) : VP x lb' := by
  have hq : qOf lb' = qOf lb := by simp only [qOf, h2, h3]
  refine ⟨by rw [h2]; exact hv.nd, fun hp => ?_, fun hp => ?_, fun hr => ?_⟩
  · obtain ⟨hp0, hw, hvl⟩ := h6 hp
    obtain ⟨a, b, c⟩ := hv.prep hp0
    exact ⟨by rw [h4]; exact a, by rw [hw]; exact b, by rw [hvl]; exact c⟩
  · rw [h4] at hp
    obtain ⟨a, b, c, d⟩ := hv.val hp
    refine ⟨by rw [h1]; exact a, by rw [h2, h3]; exact b, by rw [h5]; exact c, ?_⟩
    rw [h5, hq]; exact d
  · have hc : Comp lb := (h7 hr).elim hv.comp id
    intro hp q hq'
    rw [h4] at hp; rw [hq] at hq'; rw [h5]; exact hc hp q hq'

/-- Only flags and fields outside `VP` change, no flag raised but by a cleared `preparing`. -/
theorem VP.flags {x : InstId} {lb lb' : LbRec C} (hv : VP x lb)
    (h1 : lb'.lastTriedBallot = lb.lastTriedBallot) (h2 : lb'.prepareReplies = lb.prepareReplies)
    (h3 : lb'.qSize = lb.qSize) (h4 : lb'.rmax = lb.rmax) (h5 : lb'.validateOKs = lb.validateOKs)
    (h6 : lb'.preparing = false) (h7 : Ready lb' → Ready lb ∨ Comp lb) : VP x lb' :=
  hv.same h1 h2 h3 h4 h5 (fun h => by rw [h6] at h; cases h) h7

theorem VSt.of_inst {σ σ' : RState C} (h : VSt σ) (he : σ'.inst = σ.inst) : VSt σ' :=
  fun x r lb hr hl => h x r lb (by rw [← he]; exact hr) hl

/-! ## `VR` -/

namespace VR

variable {nw : InstId → Int → Nat → Prop} {τ σ υ : RState C}

theorem refl (h : VSt σ) : VR nw σ σ :=
  ⟨rfl, h, fun _ r lb hr hl => ⟨r, lb, hr, hl, St.refl lb, fun _ ha => Or.inl ha⟩,
   fun _ r lb hr hl => ⟨r, lb, hr, hl⟩⟩

theorem trans (h1 : VR nw τ σ) (h2 : VR nw σ υ) : VR nw τ υ := by
  refine ⟨h2.id.trans h1.id, h2.st, fun x r2 lb2 hr2 hl2 => ?_, fun x r lb hr hl => ?_⟩
  · obtain ⟨r1, lb1, hr1, hl1, hs2, ho2⟩ := h2.back x r2 lb2 hr2 hl2
    obtain ⟨r0, lb0, hr0, hl0, hs1, ho1⟩ := h1.back x r1 lb1 hr1 hl1
    refine ⟨r0, lb0, hr0, hl0, hs1.trans hs2, fun a ha => ?_⟩
    rcases ho2 a ha with h | h | h
    · exact ho1 a h
    · exact Or.inr (Or.inl (h.trans h1.id))
    · exact Or.inr (Or.inr (by rw [← hs1.ltb]; exact h))
  · obtain ⟨r1, lb1, hr1, hl1⟩ := h1.fwd x r lb hr hl
    exact h2.fwd x r1 lb1 hr1 hl1

theorem mono_nw {nw' : InstId → Int → Nat → Prop} (h : VR nw τ σ)
    (hw : ∀ x b a, nw x b a → nw' x b a ∨ a = τ.id) : VR nw' τ σ := by
  refine ⟨h.id, h.st, fun x r' lb' hr hl => ?_, h.fwd⟩
  obtain ⟨r, lb, h1, h2, h3, h4⟩ := h.back x r' lb' hr hl
  refine ⟨r, lb, h1, h2, h3, fun a ha => ?_⟩
  rcases h4 a ha with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · rcases hw _ _ _ h' with h'' | h''
    · exact Or.inr (Or.inr h'')
    · exact Or.inr (Or.inl h'')

theorem of_inst (h : VR nw τ σ) {σ' : RState C} (he : σ'.inst = σ.inst) (hid : σ'.id = σ.id) :
    VR nw τ σ' := by
  refine ⟨hid.trans h.id, h.st.of_inst he, fun x r lb hr hl => h.back x r lb (by rw [← he]; exact hr) hl,
    fun x r lb hr hl => ?_⟩
  obtain ⟨r', lb', h1, h2⟩ := h.fwd x r lb hr hl
  exact ⟨r', lb', by rw [he]; exact h1, h2⟩

theorem bumpRecv (h : VR nw τ σ) (b : Int) : VR nw τ (σ.bumpRecv b) := h.of_inst (by simp) (by simp)
theorem bumpCrt (h : VR nw τ σ) (q : Nat) (n : Int) : VR nw τ (σ.bumpCrt q n) :=
  h.of_inst (by simp) (by simp)
theorem updateConflicts (h : VR nw τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    VR nw τ (model.updateConflicts σ cmds x seq) := h.of_inst (by simp) (by simp)
theorem waitingRecoveries (h : VR nw τ σ) (l : List InstId) :
    VR nw τ { σ with waitingRecoveries := l } := h.of_inst rfl rfl

theorem setInst (h : VR nw τ σ) (x : InstId) (r : InstRec C)
    (hr : ∀ lb', r.lb = some lb' → ∃ r0 lb0, σ.inst x = some r0 ∧ r0.lb = some lb0 ∧ St lb0 lb' ∧
      VP x lb' ∧ ∀ a ∈ lb'.validateOKs, a ∈ lb0.validateOKs ∨ a = σ.id ∨ nw x lb0.lastTriedBallot a)
    (hf : ∀ r0 lb0, σ.inst x = some r0 → r0.lb = some lb0 → ∃ lb', r.lb = some lb') :
    VR nw τ (σ.setInst x r) := by
  refine ⟨by simp [h.id], fun y r' lb' hy hl => ?_, fun y r' lb' hy hl => ?_,
    fun y r0 lb0 hy hl => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; simp only [setInst_inst, upd_same, Option.some.injEq] at hy; subst hy
      obtain ⟨_, _, _, _, _, hv, _⟩ := hr lb' hl
      exact hv
    · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy; exact h.st y r' lb' hy hl
  · by_cases hyx : y = x
    · subst hyx; simp only [setInst_inst, upd_same, Option.some.injEq] at hy; subst hy
      obtain ⟨r0, lb0, h0, hl0, hs, -, hok⟩ := hr lb' hl
      obtain ⟨r1, lb1, h1, hl1, hs1, hok1⟩ := h.back y r0 lb0 h0 hl0
      refine ⟨r1, lb1, h1, hl1, hs1.trans hs, fun a ha => ?_⟩
      rcases hok a ha with h' | h' | h'
      · exact hok1 a h'
      · exact Or.inr (Or.inl (h'.trans h.id))
      · exact Or.inr (Or.inr (by rw [← hs1.ltb]; exact h'))
    · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy; exact h.back y r' lb' hy hl
  · obtain ⟨r1, lb1, h1, hl1⟩ := h.fwd y r0 lb0 hy hl
    by_cases hyx : y = x
    · subst hyx; obtain ⟨lb', hl'⟩ := hf r1 lb1 h1 hl1
      exact ⟨r, lb', by simp, hl'⟩
    · exact ⟨r1, lb1, by simp [upd_other _ _ _ _ hyx, h1], hl1⟩

theorem setInst_keep (h : VR nw τ σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hl : r.lb = r0.lb) : VR nw τ (σ.setInst x r) :=
  h.setInst x r (fun lb' h' => ⟨r0, lb', hx, by rw [← hl]; exact h', St.refl _,
      h.st x r0 lb' hx (by rw [← hl]; exact h'), fun a ha => Or.inl ha⟩)
    (fun r1 lb1 h1 hl1 => by rw [hx] at h1; cases h1; exact ⟨lb1, by rw [hl]; exact hl1⟩)

theorem setInst_lb (h : VR nw τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (hs : St lb0 lb) (hv : VP x lb)
    (hok : ∀ a ∈ lb.validateOKs, a ∈ lb0.validateOKs ∨ a = σ.id ∨ nw x lb0.lastTriedBallot a) :
    VR nw τ (σ.setInst x r) :=
  h.setInst x r (fun lb' h' => by rw [hl] at h'; cases h'; exact ⟨r0, lb0, hx, hl0, hs, hv, hok⟩)
    (fun _ _ _ _ => ⟨lb, hl⟩)

/-- A bookkeeping rewritten keeping what `VP`/`St` read but flags it may clear. -/
theorem setInst_same (h : VR nw τ σ) {x : InstId} {r0 : InstRec C} {lb0 : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r : InstRec C) (lb : LbRec C)
    (hl : r.lb = some lb) (h1 : lb.lastTriedBallot = lb0.lastTriedBallot)
    (h2 : lb.prepareReplies = lb0.prepareReplies) (h3 : lb.qSize = lb0.qSize)
    (h4 : lb.rmax = lb0.rmax) (h5 : lb.validateOKs = lb0.validateOKs)
    (h6 : lb.preparing = true → lb0.preparing = true ∧ lb.waiting = lb0.waiting ∧
      lb.validating = lb0.validating)
    (h7 : Ready lb → Ready lb0 ∨ Comp lb0) : VR nw τ (σ.setInst x r) :=
  h.setInst_lb hx hl0 r lb hl (St.same h1 h2 h3 h4 h5 (fun hp => (h6 hp).1))
    ((h.st x r0 lb0 hx hl0).same h1 h2 h3 h4 h5 h6 h7) (fun a ha => Or.inl (by rw [← h5]; exact ha))

theorem getOrDefault (h : VR nw τ σ) (x : InstId) : VR nw τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · rename_i hx
    exact h.setInst x _ (fun lb' h' => by simp [newInstanceDefault] at h')
      (fun r0 _ h0 _ => by rw [hx] at h0; cases h0)

theorem modLb (h : VR nw τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ r lb, σ.inst x = some r → r.lb = some lb → St lb (f lb) ∧ VP x (f lb) ∧
      ∀ a ∈ (f lb).validateOKs, a ∈ lb.validateOKs ∨ a = σ.id ∨ nw x lb.lastTriedBallot a) :
    VR nw τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨h1, h2, h3⟩ := hf r lb hr hlb
      exact h.setInst_lb hr hlb _ _ rfl h1 h2 h3
    · exact h
  · exact h

/-- `modLb` with a function that keeps what `VP`/`St` read but flags it may clear. -/
theorem modLb_same (h : VR nw τ σ) (x : InstId) (f : LbRec C → LbRec C)
    (h1 : ∀ lb, (f lb).lastTriedBallot = lb.lastTriedBallot)
    (h2 : ∀ lb, (f lb).prepareReplies = lb.prepareReplies) (h3 : ∀ lb, (f lb).qSize = lb.qSize)
    (h4 : ∀ lb, (f lb).rmax = lb.rmax) (h5 : ∀ lb, (f lb).validateOKs = lb.validateOKs)
    (h6 : ∀ r lb, σ.inst x = some r → r.lb = some lb → (f lb).preparing = true →
      lb.preparing = true ∧ (f lb).waiting = lb.waiting ∧ (f lb).validating = lb.validating)
    (h7 : ∀ r lb, σ.inst x = some r → r.lb = some lb → Ready (f lb) → Ready lb ∨ Comp lb) :
    VR nw τ (model.modLb σ x f) :=
  h.modLb x f (fun r lb hr hl => ⟨St.same (h1 lb) (h2 lb) (h3 lb) (h4 lb) (h5 lb)
    (fun hp => (h6 r lb hr hl hp).1), (h.st x r lb hr hl).same (h1 lb) (h2 lb) (h3 lb) (h4 lb)
    (h5 lb) (h6 r lb hr hl) (h7 r lb hr hl), fun a ha => Or.inl (by rw [← h5 lb]; exact ha)⟩)

end VR

/-! ## Outputs -/

theorem accAt_lift {nw : InstId → Int → Nat → Prop} {σ1 σ2 : RState C} (h : VR nw σ1 σ2)
    {x : InstId} {b : Int} (ha : AccAt σ1 x b) : AccAt σ2 x b := by
  obtain ⟨r1, lb1, hr1, hl1, hb, hp, hc⟩ := ha
  obtain ⟨r2, lb2, hr2, hl2⟩ := h.fwd x r1 lb1 hr1 hl1
  obtain ⟨r0, lb0, hr0, hl0, hs, -⟩ := h.back x r2 lb2 hr2 hl2
  rw [hr1] at hr0; cases hr0; rw [hl1] at hl0; cases hl0
  refine ⟨r2, lb2, hr2, hl2, hs.ltb.trans hb, ?_, ?_⟩
  · cases hq : lb2.preparing
    · rfl
    · have := hs.prep hq; rw [hp] at this; cases this
  · intro hpos q hq
    rcases Nat.eq_zero_or_pos lb1.rmax with hz | hz
    · rcases hs.zero hz with h' | h'
      · omega
      · rw [hp] at h'; cases h'
    · obtain ⟨-, hqo, hv⟩ := hs.pos hz
      rw [hqo] at hq; exact hv q (hc hz q hq)

theorem valAt_lift {nw : InstId → Int → Nat → Prop} {σ1 σ2 : RState C} (h : VR nw σ1 σ2)
    {q : Nat} {x : InstId} {b : Int} (ha : ValAt σ1 q x b) : ValAt σ2 q x b := by
  obtain ⟨r1, lb1, hr1, hl1, hb, hz, hq, hne⟩ := ha
  obtain ⟨r2, lb2, hr2, hl2⟩ := h.fwd x r1 lb1 hr1 hl1
  obtain ⟨r0, lb0, hr0, hl0, hs, -⟩ := h.back x r2 lb2 hr2 hl2
  rw [hr1] at hr0; cases hr0; rw [hl1] at hl0; cases hl0
  obtain ⟨hz', hqo, -⟩ := hs.pos hz
  exact ⟨r2, lb2, hr2, hl2, hs.ltb.trans hb, hz', by rw [hqo]; exact hq, by rw [h.id]; exact hne⟩

theorem outOK_lift {nw : InstId → Int → Nat → Prop} {vk : Nat → ValidateOK → Prop}
    {σ1 σ2 : RState C} (h : VR nw σ1 σ2) {o : Out C} (ho : OutOK vk σ1 o) : OutOK vk σ2 o := by
  cases o with
  | send q m =>
    cases m <;> first | exact accAt_lift h ho | exact valAt_lift h ho | exact ho
  | _ => trivial

namespace CBR

variable {nw : InstId → Int → Nat → Prop} {vk : Nat → ValidateOK → Prop} {τ σ σ1 σ2 : RState C}

theorem nil (h : VR nw τ σ) : CBR nw vk τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem seq {o1 o2 : List (Out C)} (h1 : CBR nw vk τ (σ1, o1)) (h2 : CBR nw vk σ1 (σ2, o2)) :
    CBR nw vk τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim
    (fun h => outOK_lift h2.1 (h1.2 o h)) (h2.2 o)⟩

theorem of (h : VR nw τ σ) {p : RState C × List (Out C)} (hk : CBR nw vk σ p) : CBR nw vk τ p :=
  ⟨h.trans hk.1, hk.2⟩

theorem mono_nw {nw' : InstId → Int → Nat → Prop} {p : RState C × List (Out C)}
    (h : CBR nw vk τ p) (hw : ∀ x b a, nw x b a → nw' x b a ∨ a = τ.id) : CBR nw' vk τ p :=
  ⟨h.1.mono_nw hw, h.2⟩

end CBR

theorem out_sendAll {vk : Nat → ValidateOK → Prop} {σ : RState C} {to : List Nat} {m : Msg C}
    (hm : ∀ q, OutOK vk σ (.send q m)) : ∀ o ∈ sendAll to m, OutOK vk σ o := by
  intro o ho
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
  exact hm q

theorem out_bcastAcceptOf {vk : Nat → ValidateOK → Prop} {σ τ : RState C} {alive : Nat → Bool}
    {x : InstId} {lb : LbRec C} (h : AccAt σ x lb.lastTriedBallot) :
    ∀ o ∈ bcastAcceptOf τ alive x lb, OutOK vk σ o := by
  unfold bcastAcceptOf; exact out_sendAll (fun _ => h)

theorem out_bcastCommitOf {vk : Nat → ValidateOK → Prop} {σ τ : RState C} {alive : Nat → Bool}
    {x : InstId} {lb : LbRec C} (h : AccAt σ x lb.ballot) :
    ∀ o ∈ bcastCommitOf τ alive x lb, OutOK vk σ o := by
  unfold bcastCommitOf; exact out_sendAll (fun _ => h)

/-- Close `σ.inst x = some ?r` (or `?r.lb = some ?lb`) for a state built by `setInst` and friends. -/
macro "at_tac" : tactic => `(tactic| first
  | rfl
  | (simp only [updateConflicts_inst, bumpCrt_inst, bumpRecv_inst, setInst_inst, upd_same]; done)
  | (simp only [updateConflicts_inst, bumpCrt_inst, bumpRecv_inst, setInst_inst, upd_same]; rfl)
  | simp)

/-! ## The building blocks -/

section blocks

variable {nw : InstId → Int → Nat → Prop} {vk : Nat → ValidateOK → Prop}

theorem committedHere_c {τ : RState C} (hS : VSt τ) (x : InstId) :
    CBR nw vk τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact CBR.nil (VR.refl hS)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(VR.refl hS).setInst_same hr hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    (fun h => ⟨h, rfl, rfl⟩) (fun h => Or.inl h), fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  trivial

theorem recoveryAccept_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool)
    (hc : ∀ r lb, τ.inst x = some r → r.lb = some lb → Comp lb) :
    CBR nw vk τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      have hcl := hc r lb hr hlb
      refine ⟨(((VR.refl hS).setInst_same hr hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          (fun h => by cases h) (fun _ => Or.inr hcl)).bumpCrt _ _).updateConflicts _ _ _,
        fun o ho => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; trivial
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; trivial
        · cases ho
      · refine out_bcastAcceptOf ⟨?_, ?_, ?w1, ?w2, ?w3, ?w4, ?w5⟩ o ho
        case w1 => at_tac
        case w2 => at_tac
        case w3 => rfl
        case w4 => rfl
        case w5 => exact hcl
    · exact CBR.nil (VR.refl hS)
  · exact CBR.nil (VR.refl hS)

/-- `recoveryCommit`'s tail, from the state `σ1` after its write. -/
theorem rc_tail_c {τ σ1 : RState C} (hS : VR nw τ σ1) (x : InstId) (alive : Nat → Bool)
    (e : Ev C) (lb : LbRec C) (ha : AccAt σ1 x lb.ballot) :
    CBR nw vk τ ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) := by
  have hc := committedHere_c (nw := nw) (vk := vk) hS.st x
  refine ⟨hS.trans hc.1, fun o ho => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with (ho | ho) | ho
  · subst ho; trivial
  · exact hc.2 o ho
  · exact out_bcastCommitOf (accAt_lift hc.1 ha) o ho

theorem recoveryCommit_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int)
    (hc : ∀ r lb, τ.inst x = some r → r.lb = some lb → Comp lb) :
    CBR nw vk τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      have hcl := hc r lb hr hlb
      refine rc_tail_c ((((VR.refl hS).setInst_same hr hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
          (fun h => by cases h) (fun _ => Or.inr hcl)).bumpCrt _ _).updateConflicts _ _ _)
        x alive _ _ ⟨?_, ?_, ?w1, ?w2, ?w3, ?w4, ?w5⟩
      case w1 => at_tac
      case w2 => at_tac
      case w3 => rfl
      case w4 => rfl
      case w5 => exact hcl
    · exact CBR.nil (VR.refl hS)
  · exact CBR.nil (VR.refl hS)

/-- A waiting or decided bookkeeping is `Comp`. -/
theorem comp_ready {τ : RState C} (hS : VSt τ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : τ.inst x = some r) (hl : r.lb = some lb) (h : Ready lb) : Comp lb :=
  (hS x r lb hr hl).comp h

theorem endWait_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (x : InstId)
    (hc : ∀ r lb, τ.inst x = some r → r.lb = some lb → Comp lb)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : CBR nw vk τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_c hS alive x _ _ _ hc | exact recoveryAccept_c hS alive x _ _ _ _ hc)

theorem recoveryLB_c {τ : RState C} (hS : VSt τ) (x : InstId) (b : Int) :
    VR nw τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact VR.refl hS
    · rw [h]
      exact (VR.refl hS).setInst_same hr hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (fun h => by cases h) (fun h => Or.inl (by
          rcases h with h | h
          · cases h
          · exact Or.inr h))
  · rw [(recoveryLB_some hh).1]; exact VR.refl hS

theorem recoveryLB_c_of {τ τ' : RState C} (hS : VSt τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : VR nw τ τ' := by
  have := recoveryLB_c (nw := nw) hS x b; rw [hh] at this; exact this

theorem modLb_waitOff {τ σ : RState C} (h : VR nw τ σ) (x : InstId) :
    VR nw τ (model.modLb σ x (fun lb => { lb with waiting := false })) :=
  h.modLb_same x _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r lb hr hl hp => by
      obtain ⟨_, hw, -⟩ := (h.st x r lb hr hl).prep hp
      exact ⟨hp, by rw [hw], rfl⟩)
    (fun _ _ _ _ h => Or.inl (h.elim (fun h' => by simp at h') Or.inr))

theorem checkWaitingPass_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) :
    CBR nw vk τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => CBR nw vk τ (acc.1, acc.2.1))
    (fun (acc : RState C × List (Out C) × List InstId × Bool) (iid : InstId) =>
      match acc with
      | (σ, outs, still, pr) =>
        match (σ.inst iid).bind (·.lb) with
        | none => (σ, outs, still, true)
        | some lb =>
          if !lb.waiting then (σ, outs, still, true) else
          match recoveryLB σ iid lb.lastTriedBallot with
          | (σ, none) => (σ, outs, still, true)
          | (σ, some _) => match endWait σ alive iid with
            | some (σ, o) => (modLb σ iid (fun lb => { lb with waiting := false }), outs ++ o,
                              still, true)
            | none => (σ, outs, still ++ [iid], pr))
    τ.waitingRecoveries (τ, [], [], false) (CBR.nil (VR.refl hS)) ?_
  · exact ⟨key.1.waitingRecoveries _, fun o ho => outOK_lift
      ((VR.refl (nw := nw) key.1.st).waitingRecoveries _) (key.2 o ho)⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · rename_i lb hbl
      split
      · exact hacc
      · rename_i hw
        rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb'⟩
        · dsimp only
          have hk := recoveryLB_c_of (nw := nw) hacc.1.st hr
          exact ⟨hacc.1.trans hk, fun o ho => outOK_lift hk (hacc.2 o ho)⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            obtain ⟨r, hr1, hrl⟩ := bind_lb_some hbl
            have hwt : lb.waiting = true := by simpa using hw
            have hk := CBR.seq hacc (endWait_c hacc.1.st alive iid (fun r' lb' h1 h2 => by
              rw [hr1] at h1; cases h1; rw [hrl] at h2; cases h2
              exact comp_ready hacc.1.st hr1 hrl (Or.inl hwt)) he)
            have hm := modLb_waitOff (nw := nw) (VR.refl hk.1.st) iid
            exact ⟨hk.1.trans hm, fun o ho => outOK_lift hm (hk.2 o ho)⟩

theorem checkWaitingN_c (alive : Nat → Bool) (k : Nat) {τ : RState C} (hS : VSt τ) :
    CBR nw vk τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact CBR.nil (VR.refl hS)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · have h1 := checkWaitingPass_c (nw := nw) (vk := vk) hS alive
      exact CBR.seq h1 (ih h1.1.st)
    · have := checkWaitingPass_c (nw := nw) (vk := vk) hS alive
      simpa using this

theorem checkWaiting_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) :
    CBR nw vk τ (checkWaiting τ alive) :=
  checkWaitingN_c alive _ hS

theorem validateHere_c {τ : RState C} (hS : VSt τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) :
    VR nw τ (validateHere τ x b cmds seq deps).1 ∧
      (∀ o ∈ (validateHere τ x b cmds seq deps).2.2, OutOK vk (validateHere τ x b cmds seq deps).1 o) ∧
      (validateHere τ x b cmds seq deps).2.1.acceptorId = τ.id ∧
      (validateHere τ x b cmds seq deps).2.1.x = x ∧ (validateHere τ x b cmds seq deps).2.1.ballot = b := by
  unfold validateHere
  dsimp only
  have h1 := (VR.refl (nw := nw) hS).getOrDefault x
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_keep h2 _ (by rfl)).bumpCrt _ _).updateConflicts _ _ _, ?_, ?_, rfl, rfl⟩
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; trivial
  · simp [getOrDefault_id]

theorem validateHere_id (σ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : (validateHere σ x b cmds seq deps).1.id = σ.id := by
  simp [validateHere, getOrDefault_id]

theorem waitingK_c {τ σ : RState C} (h : VR nw τ σ) (x : InstId) (k : Int) :
    VR nw τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ rfl
    · exact h
  · exact h

end blocks

theorem modLb_at' {σ : RState C} {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f : LbRec C → LbRec C) :
    (model.modLb σ x f).inst x = some { r with lb := some (f lb) } := by
  simp [model.modLb, hr, hl]

theorem CBR.mono_vk {nw : InstId → Int → Nat → Prop} {vk vk' : Nat → ValidateOK → Prop}
    {τ : RState C} {p : RState C × List (Out C)} (h : CBR nw vk τ p) (hw : ∀ q v, vk q v → vk' q v) :
    CBR nw vk' τ p := by
  refine ⟨h.1, fun o ho => ?_⟩
  have := h.2 o ho
  cases o with
  | send q m => cases m <;> first | exact hw _ _ this | exact this
  | _ => trivial

section handlers

variable {nw : InstId → Int → Nat → Prop} {vk : Nat → ValidateOK → Prop}

/-- `committedHere` then `checkWaiting` from `σ1`, with the earlier outputs `os`. -/
theorem commit_chain_c {τ σ1 : RState C} (hS : VR nw τ σ1) (x : InstId) (alive : Nat → Bool)
    {os : List (Out C)}
    (hos : ∀ o ∈ os, OutOK vk σ1 o ∨ o ∈ (committedHere σ1 x).2 ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    CBR nw vk τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hc := committedHere_c (nw := nw) (vk := vk) hS.st x
  have hw := checkWaiting_c (nw := nw) (vk := vk) hc.1.st alive
  have hcw := CBR.seq hc hw
  refine ⟨hS.trans hcw.1, fun o ho => ?_⟩
  rcases hos o ho with h | h | h
  · exact outOK_lift hcw.1 h
  · exact hcw.2 o (List.mem_append_left _ h)
  · exact hcw.2 o (List.mem_append_right _ h)

theorem hPrepare_c {τ : RState C} (hS : VSt τ) (m : Prepare) : CBR nw vk τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := ((VR.refl (nw := nw) hS).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact CBR.nil h0
  · refine ⟨h0.setInst_keep h2 _ (by rfl), fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; trivial

theorem hValidate_c {τ : RState C} (hS : VSt τ) (m : Accept C) :
    CBR nw (fun q v => q = m.leaderId ∧ v.acceptorId = τ.id ∧ v.x = m.x ∧ v.ballot = m.ballot) τ
      (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((VR.refl (nw := nw) hS).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact CBR.nil h0
  · have hv := validateHere_c (nw := nw)
      (vk := fun q v => q = m.leaderId ∧ v.acceptorId = τ.id ∧ v.x = m.x ∧ v.ballot = m.ballot)
      h0.st m.x m.ballot m.command m.seq m.deps
    refine ⟨h0.trans hv.1, fun o ho => ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2.1 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      refine ⟨rfl, ?_, hv.2.2.2.1, hv.2.2.2.2⟩
      rw [hv.2.2.1]; simp [getOrDefault_id]

theorem hWaiting_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (m : Waiting) :
    CBR nw vk τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact CBR.nil (VR.refl hS)
  · have h1 := (VR.refl (nw := nw) hS).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : VR nw τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl
      · exact h1
    exact CBR.of h3 (checkWaiting_c h3.st alive)

theorem hCommit_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (m : Accept C) :
    CBR nw vk τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((VR.refl (nw := nw) hS).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact CBR.nil h0
  · split
    · exact CBR.nil h0
    · refine commit_chain_c ((h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _) m.x alive
        (fun o ho => ?_)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl trivial
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)

theorem hAccept_c {τ : RState C} (hS : VSt τ) (m : Accept C) : CBR nw vk τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((VR.refl (nw := nw) hS).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact CBR.nil h0
  · split
    · refine ⟨h0, fun o ho => ?_⟩
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; trivial
    · refine ⟨(h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _, fun o ho => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl <;> trivial

theorem hAcceptReply_c {τ : RState C} (hS : VSt τ) (hP : PSt τ) (hB : BalSt τ)
    (alive : Nat → Bool) (m : AcceptReply) : CBR nw vk τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact CBR.nil (VR.refl hS)
  · rename_i r hr
    split
    · exact CBR.nil (VR.refl hS)
    · rename_i lb hlb
      have h0 := (VR.refl (nw := nw) hS).bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact CBR.nil h0
      rename_i hc1
      split
      · exact CBR.nil h0
      split
      · exact CBR.nil h0
      split
      · simp only [not_or, ne_eq, Decidable.not_not] at hc1
        have hnp := not_prep hP hr hlb (by rw [hc1.1]; decide)
        have hacc : stACCEPTED ≤ lb.status := Nat.le_of_eq hc1.1.symm
        have hcl : Comp lb := comp_ready hS hr hlb (Or.inr hacc)
        have hbal : lb.ballot = lb.lastTriedBallot := ((hB m.x r hr).2.1 lb hlb).2.2 hacc
        refine commit_chain_c (h0.setInst_same hr' hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
            (fun h => by rw [hnp] at h; cases h) (fun _ => Or.inr hcl)) m.x alive (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl trivial
        · exact Or.inr (Or.inl ho)
        · refine Or.inl (out_bcastCommitOf ⟨?_, ?_, ?w1, ?w2, ?w3, ?w4, ?w5⟩ o ho)
          case w1 => at_tac
          case w2 => at_tac
          case w3 => exact hbal.symm
          case w4 => exact hnp
          case w5 => exact hcl
        · exact Or.inr (Or.inr ho)
      · exact ⟨h0.setInst_same hr' hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (fun h => ⟨h, rfl, rfl⟩)
          (fun h => Or.inl h), fun _ h => by cases h⟩

theorem hPreAcceptReply_c {τ : RState C} (hS : VSt τ) (hP : PSt τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : CBR nw vk τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact CBR.nil (VR.refl hS)
  · rename_i r hr
    split
    · exact CBR.nil (VR.refl hS)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (VR.refl (nw := nw) hS).bumpRecv m.ballot
      dsimp only
      split
      · exact CBR.nil h0
      split
      · exact CBR.nil h0
      rename_i hinit
      have hz : lb.rmax = 0 := by
        rcases Nat.eq_zero_or_pos lb.rmax with h | h
        · exact h
        · exact absurd ((hS m.x r lb hr hlb).val h).1 hinit
      split
      · exact CBR.nil h0
      split
      · exact CBR.nil h0
      split
      · exact CBR.nil h0
      rename_i hst
      have hnp : lb.preparing = false := not_prep hP hr hlb (fun he => hst (by
        rw [he]; exact ⟨by decide, by decide⟩))
      split
      · refine commit_chain_c (h0.setInst_same hr' hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
            (fun h => by rw [hnp] at h; cases h) (fun _ => Or.inr (comp_zero hz))) m.x alive
          (fun o ho => ?_)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl trivial
        · subst ho; exact Or.inl trivial
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        · refine Or.inl (out_bcastCommitOf ⟨?_, ?_, ?w1, ?w2, ?w3, ?w4, ?w5⟩ o ho)
          case w1 => at_tac
          case w2 => at_tac
          case w3 => rfl
          case w4 => exact hnp
          case w5 => exact comp_zero hz
      split
      · refine ⟨h0.setInst_same hr' hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
            (fun h => by rw [hnp] at h; cases h) (fun _ => Or.inr (comp_zero hz)), fun o ho => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho; trivial
        · refine out_bcastAcceptOf ⟨?_, ?_, ?w1, ?w2, ?w3, ?w4, ?w5⟩ o ho
          case w1 => at_tac
          case w2 => at_tac
          case w3 => rfl
          case w4 => exact hnp
          case w5 => exact comp_zero hz
      · exact ⟨h0.setInst_same hr' hlb _ _ rfl (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (fun h => ⟨h, rfl, rfl⟩)
          (fun h => Or.inl h), fun _ h => by cases h⟩

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_c {τ σ : RState C} (hS : VR nw τ σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) :
    CBR nw vk τ ((checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).1,
      [.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  have h1 := (waitingK_c hS x k).waitingRecoveries ((wK σ x k).waitingRecoveries ++ [x])
  have hw := checkWaiting_c (nw := nw) (vk := vk) h1.st alive
  refine ⟨h1.trans hw.1, fun o ho => ?_⟩
  rw [List.append_assoc] at ho
  rcases List.mem_append.mp ho with ho | ho
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; trivial
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; trivial
    · exact hw.2 o ho

theorem hValidateOK_c {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (m : ValidateOK) :
    CBR (fun x b a => a = m.acceptorId ∧ x = m.x ∧ b = m.ballot) vk τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (VR.refl (nw := fun x b a => a = m.acceptorId ∧ x = m.x ∧ b = m.ballot) hS).bumpRecv
    m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact CBR.nil (h0.trans (recoveryLB_c_of h0.st hr))
  · obtain ⟨he, r, hrr, hlb, hltb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hv := h0.st m.x r lb hrr hlb
    split
    · exact CBR.nil h0
    rename_i hval
    split
    · exact CBR.nil h0
    rename_i hq
    have hq1 : inQuorum lb m.acceptorId = true := by
      cases h : inQuorum lb m.acceptorId
      · simp [h] at hq
      · rfl
    have hnot : m.acceptorId ∉ lb.validateOKs := by
      intro h; apply hq; simp [h]
    have hvl : lb.validating = true := by simpa using hval
    have hnp : lb.preparing = false := by
      cases hp : lb.preparing
      · rfl
      · have := (hv.prep hp).2.2; rw [hvl] at this; cases this
    have hvp1 : VP m.x { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv } := by
      refine ⟨hv.nd, hv.prep, fun hp => ?_, fun hrd => ?_⟩
      · obtain ⟨a, b, c, d⟩ := hv.val hp
        refine ⟨a, b, (List.perm_append_singleton _ _).nodup_iff.mpr
          (List.nodup_cons.mpr ⟨hnot, c⟩), fun a' ha' => ?_⟩
        rcases List.mem_append.mp ha' with h | h
        · exact d a' h
        · rw [List.mem_singleton] at h; subst h; exact inQuorum_ids hq1
      · intro hp q hq'
        exact List.mem_append_left _ (hv.comp hrd hp q hq')
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2
        refine ⟨⟨rfl, id, fun hp => ⟨hp, rfl, fun a ha => List.mem_append_left _ ha⟩,
          fun hz => Or.inl hz⟩, hvp1, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h; exact Or.inr (Or.inr ⟨h, rfl, hltb⟩))
    split
    · exact CBR.nil hm
    rename_i hlen
    have hcomp : Comp { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv } := comp_of hvp1 (by
      simp only [List.length_append, List.length_singleton] at hlen ⊢; omega)
    have hm2 := hm.modLb_same m.x (fun lb => { lb with validating := false }) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun r' lb' h1 h2 hp => ⟨hp, rfl, ((hm.st _ r' lb' h1 h2).prep hp).2.2.symm⟩)
      (fun _ _ _ _ h => Or.inl h)
    have hx1 := modLb_at' hrr hlb (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    have hx2 := modLb_at' hx1 rfl (fun lb => { lb with validating := false })
    have hc2 : ∀ r' lb', (model.modLb (model.modLb (τ.bumpRecv m.ballot) m.x
        (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })) m.x
        (fun lb => { lb with validating := false })).inst m.x = some r' → r'.lb = some lb' →
        Comp lb' ∧ lb'.preparing = false := by
      intro r' lb' h1 h2
      rw [hx2] at h1; cases h1; cases h2
      exact ⟨hcomp, hnp⟩
    split
    · exact CBR.of hm2 (recoveryAccept_c hm2.st alive m.x _ _ _ _
        (fun r' lb' h1 h2 => (hc2 r' lb' h1 h2).1))
    split
    · exact CBR.of hm2 (recoveryAccept_c hm2.st alive m.x _ _ _ _
        (fun r' lb' h1 h2 => (hc2 r' lb' h1 h2).1))
    have hm3 := hm2.modLb_same m.x (fun lb => { lb with waiting := true }) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun r' lb' h1 h2 hp => by rw [(hc2 r' lb' h1 h2).2] at hp; cases hp)
      (fun r' lb' h1 h2 _ => Or.inr (hc2 r' lb' h1 h2).1)
    exact wait_tail_c hm3 m.x _ alive _

theorem hPreAccept_c {τ : RState C} (hS : VSt τ) (m : PreAccept C) :
    CBR nw vk τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := (((VR.refl (nw := nw) hS).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact CBR.nil h0
  · refine ⟨(h0.setInst_keep h2 _ (by rfl)).updateConflicts _ _ _, fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> trivial

/-- The Validate phase's bookkeeping, written over one that was `preparing` in `τ`. -/
theorem VR.modLb_prep {τ σ : RState C} (h : VR nw τ σ) {x : InstId} {r0 : InstRec C}
    {lb0 : LbRec C} (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0)
    (h0 : ∀ r lb, τ.inst x = some r → r.lb = some lb → lb.preparing = true ∧ lb.rmax = 0)
    (lb : LbRec C) (hltb : lb.lastTriedBallot = lb0.lastTriedBallot) (hp : lb.preparing = false)
    (hv : VP x lb) (hok : lb.validateOKs = []) : VR nw τ (model.modLb σ x (fun _ => lb)) := by
  have he : model.modLb σ x (fun _ => lb) = σ.setInst x { r0 with lb := some lb } := by
    unfold model.modLb; rw [hx]; simp only [hl0]
  rw [he]
  refine ⟨by simp [h.id], fun y r' lb' hy hl => ?_, fun y r' lb' hy hl => ?_,
    fun y r1 lb1 hy hl => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; simp only [setInst_inst, upd_same, Option.some.injEq] at hy; subst hy
      cases hl; exact hv
    · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy; exact h.st y r' lb' hy hl
  · by_cases hyx : y = x
    · subst hyx; simp only [setInst_inst, upd_same, Option.some.injEq] at hy; subst hy
      cases hl
      obtain ⟨rτ, lbτ, hτ, hlτ, hs, -⟩ := h.back y r0 lb0 hx hl0
      obtain ⟨hpτ, hzτ⟩ := h0 rτ lbτ hτ hlτ
      refine ⟨rτ, lbτ, hτ, hlτ, ⟨hltb.trans hs.ltb, (fun h' => by rw [hp] at h'; cases h'),
        (fun hpos => absurd hzτ (by omega)), (fun _ => Or.inr hpτ)⟩, fun a ha => ?_⟩
      rw [hok] at ha; cases ha
    · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy; exact h.back y r' lb' hy hl
  · obtain ⟨r2, lb2, h2, hl2⟩ := h.fwd y r1 lb1 hy hl
    by_cases hyx : y = x
    · subst hyx; exact ⟨{ r0 with lb := some lb }, lb, by simp, rfl⟩
    · exact ⟨r2, lb2, by simp [upd_other _ _ _ _ hyx, h2], hl2⟩

/-- The Validate phase's core (l. 58): the coordinator's own validation, the Validates to the
quorum, then its own ValidateOK. -/
theorem rfq_val_c {τ σb : RState C} (hb : VR nw τ σb) (alive : Nat → Bool) (x : InstId)
    (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : ∀ o ∈ sends, OutOK vk σb o) :
    CBR nw vk τ ((hValidateOK (validateHere σb x b cmd seq deps).1 alive
        (validateHere σb x b cmd seq deps).2.1).1,
      (validateHere σb x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σb x b cmd seq deps).1 alive
          (validateHere σb x b cmd seq deps).2.1).2) := by
  have hv := validateHere_c (nw := nw) (vk := vk) hb.st x b cmd seq deps
  have hw := (hValidateOK_c (vk := vk) hv.1.st alive (validateHere σb x b cmd seq deps).2.1).mono_nw
    (nw' := nw) (fun _ _ a ha => Or.inr (by rw [ha.1, hv.2.2.1, hv.1.id]))
  refine ⟨(hb.trans hv.1).trans hw.1, fun o ho => ?_⟩
  rcases List.mem_append.mp ho with ho | ho
  · rcases List.mem_append.mp ho with ho | ho
    · exact outOK_lift hw.1 (hv.2.1 o ho)
    · exact outOK_lift hw.1 (outOK_lift hv.1 (hs o ho))
  · exact hw.2 o ho

/-- `recoverFromQuorum` from a bookkeeping that was `preparing` in `τ` (just cleared, at `rmax = 0`,
not waiting, below ACCEPTED, with `qSize` its replies). -/
theorem rfq_c {τ σa : RState C} (hS : VR nw τ σa) (alive : Nat → Bool) (x : InstId)
    {ra : InstRec C} {la : LbRec C} (hra : σa.inst x = some ra) (hla : ra.lb = some la)
    (hp : la.preparing = false) (hz : la.rmax = 0) (hw : la.waiting = false)
    (hst : la.status < stACCEPTED) (hq : la.qSize = la.prepareReplies.length)
    (hinit : isInitialBallot la.lastTriedBallot x = false)
    (h0 : ∀ r lb, τ.inst x = some r → r.lb = some lb → lb.preparing = true ∧ lb.rmax = 0) :
    CBR nw vk τ (recoverFromQuorum σa alive x) := by
  have hca : ∀ r lb, σa.inst x = some r → r.lb = some lb → Comp lb := fun r lb h1 h2 => by
    rw [hra] at h1; cases h1; rw [hla] at h2; cases h2; exact comp_zero hz
  have hva := hS.st x ra la hra hla
  unfold recoverFromQuorum
  rw [show (σa.inst x).bind (·.lb) = some la by simp [hra, hla]]
  dsimp only
  split
  · exact CBR.of hS (recoveryCommit_c hS.st alive x _ _ _ hca)
  split
  · exact CBR.of hS (recoveryAccept_c hS.st alive x _ _ _ _ hca)
  split
  · exact CBR.of hS (recoveryAccept_c hS.st alive x _ _ _ _ hca)
  split
  · exact CBR.of hS (recoveryAccept_c hS.st alive x _ _ _ _ hca)
  rename_i chosen hch
  split
  · exact CBR.of hS (recoveryAccept_c hS.st alive x _ _ _ _ hca)
  -- l. 58: the Validate phase
  have hk := List.length_pos_of_mem (List.mem_of_mem_head? hch)
  refine rfq_val_c (hS.modLb_prep hra hla h0 _ (by rfl) (by exact hp) ?_ (by rfl)) alive x _ _ _ _ _
    (fun o ho => ?_)
  · refine ⟨hva.nd, fun h => ?_, fun _ => ⟨hinit, Nat.le_of_eq hq, List.nodup_nil, fun a ha => by
      cases ha⟩, fun hr => ?_⟩
    · simp only at h; rw [hp] at h; cases h
    · rcases hr with h | h
      · simp only at h; rw [hw] at h; cases h
      · simp only at h; omega
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ho
    obtain ⟨e, ⟨he, hne⟩, rfl⟩ := ho
    refine ⟨_, _, modLb_at' hra hla _, rfl, rfl, hk, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [validateHere_id] at hne; exact hne

end handlers
/-! ## At most one Validate per member -/

/-- A Validate `(y, b)`. -/
def isValAt (y : InstId) (b : Int) : Msg C → Bool
  | .validate a => decide (a.x = y ∧ a.ballot = b)
  | _ => false

/-- No two Validates `(y, b)` to the same replica among the outputs. -/
def VOne (os : List (Out C)) : Prop :=
  ∀ q y b, (os.filterMap (Out.sendTo q)).countP (isValAt y b) ≤ 1

theorem vone_nv {os : List (Out C)} (h : ∀ o ∈ os, NoVal o) (q : Nat) (y : InstId) (b : Int) :
    (os.filterMap (Out.sendTo q)).countP (isValAt y b) = 0 := by
  rw [List.countP_eq_zero]
  intro m hm
  have hv := h _ (mem_filterMap_sendTo hm) q m rfl
  cases m <;> simp_all [isValAt, Msg.valX]

theorem VOne.of_nv {os : List (Out C)} (h : ∀ o ∈ os, NoVal o) : VOne os :=
  fun q y b => by rw [vone_nv h q y b]; exact Nat.zero_le 1

theorem sends_one (L : List (PrepareReply C)) (hL : (ids L).Nodup) (M : Msg C) (q : Nat) :
    ((L.map (fun e => Out.send e.acceptorId M)).filterMap (Out.sendTo q)).length ≤ 1 := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [ids, List.map_cons, List.nodup_cons, List.mem_map] at hL
    simp only [List.map_cons, List.filterMap_cons, Out.sendTo]
    by_cases he : e.acceptorId = q
    · simp only [he, ↓reduceIte, List.length_cons]
      have : (L.map (fun e => Out.send e.acceptorId M)).filterMap (Out.sendTo q) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro o ho
        simp only [List.mem_map] at ho
        obtain ⟨e', he', rfl⟩ := ho
        simp only [Out.sendTo]
        split
        · rename_i h'; exact absurd ⟨e', he', h'.trans he.symm⟩ hL.1
        · rfl
      rw [this]; simp
    · simp only [he, ↓reduceIte]; exact ih hL.2

theorem sends_vone (Q : List (PrepareReply C)) (hQ : (ids Q).Nodup) (P : PrepareReply C → Bool)
    (M : Msg C) (q : Nat) (f : Msg C → Bool) :
    (((Q.filter P).map (fun e => Out.send e.acceptorId M)).filterMap (Out.sendTo q)).countP f ≤ 1 :=
  Nat.le_trans List.countP_le_length
    (sends_one _ ((List.Sublist.map (fun e : PrepareReply C => e.acceptorId)
      (List.filter_sublist (p := P) (l := Q))).nodup hQ) M q)

theorem rfq_vone {σa : RState C} (hS : VSt σa) (alive : Nat → Bool) (x : InstId) :
    VOne (recoverFromQuorum σa alive x).2 := by
  intro q y b
  unfold recoverFromQuorum
  rcases hl : (σa.inst x).bind (·.lb) with _ | la
  · simp
  · obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
    have hQ : (ids (la.prepareReplies.take la.qSize)).Nodup :=
      (List.Sublist.map (fun e : PrepareReply C => e.acceptorId) (List.take_sublist _ _)).nodup
        (hS x r la hr hrl).nd
    dsimp only
    split
    · exact VOne.of_nv (fun o ho => ((recoveryCommit_pk σa alive x _ _ _).2 o ho).2) q y b
    split
    · exact VOne.of_nv (fun o ho => ((recoveryAccept_pk σa alive x _ _ _ _).2 o ho).2) q y b
    split
    · exact VOne.of_nv (fun o ho => ((recoveryAccept_pk σa alive x _ _ _ _).2 o ho).2) q y b
    split
    · exact VOne.of_nv (fun o ho => ((recoveryAccept_pk σa alive x _ _ _ _).2 o ho).2) q y b
    split
    · exact VOne.of_nv (fun o ho => ((recoveryAccept_pk σa alive x _ _ _ _).2 o ho).2) q y b
    simp only [List.filterMap_append, List.countP_append]
    rw [vone_nv (fun o ho => ((validateHere_pk _ _ _ _ _ _).2 o ho).2),
      vone_nv (fun o ho => ((hValidateOK_pk _ alive _).2 o ho).2), Nat.zero_add, Nat.add_zero]
    exact sends_vone _ hQ _ _ _ _

section prepareReply

variable {nw : InstId → Int → Nat → Prop} {vk : Nat → ValidateOK → Prop}

theorem qOf_app {lb : LbRec C} (h : lb.qSize ≤ lb.prepareReplies.length) (m : PrepareReply C) :
    qOf { lb with prepareReplies := lb.prepareReplies ++ [m] } = qOf lb := by
  simp [qOf, List.take_append_of_le_length h]

theorem hPrepareReply_c {τ : RState C} (hS : VSt τ) (hP : PSt τ) (alive : Nat → Bool)
    (m : PrepareReply C) :
    CBR nw vk τ (hPrepareReply τ alive m) ∧ VOne (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  have h0 := (VR.refl (nw := nw) hS).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact ⟨CBR.nil (h0.trans (recoveryLB_c_of h0.st hr)), VOne.of_nv (fun _ h => by cases h)⟩
  · obtain ⟨he, r, hrr, hlb, hltb, hinit, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hv := h0.st m.x r lb hrr hlb
    split
    · exact ⟨CBR.nil h0, VOne.of_nv (fun _ h => by cases h)⟩
    split
    · exact ⟨CBR.nil h0, VOne.of_nv (fun _ h => by cases h)⟩
    rename_i hdup
    have hnd1 : (ids (lb.prepareReplies ++ [m])).Nodup := by
      simp only [ids, List.map_append, List.map_cons, List.map_nil]
      refine (List.perm_append_singleton _ _).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨fun hm => hdup ?_, hv.nd⟩)
      obtain ⟨e, he, hea⟩ := List.mem_map.mp hm
      exact List.any_eq_true.mpr ⟨e, he, by rw [hea]; exact beq_self_eq_true _⟩
    have hvp1 : VP m.x { lb with prepareReplies := lb.prepareReplies ++ [m] } := by
      refine ⟨hnd1, hv.prep, fun hp => ?_, fun hrd hp q hq => ?_⟩
      · obtain ⟨a, b, c, d⟩ := hv.val hp
        refine ⟨a, Nat.le_trans b (by simp), c, fun a' ha' => ?_⟩
        rw [qOf_app b]; exact d a' ha'
      · rw [qOf_app (hv.val hp).2.1] at hq
        exact hv.comp hrd hp q hq
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2
        exact ⟨⟨rfl, id, fun hp => ⟨hp, qOf_app (hv.val hp).2.1 m, fun a ha => ha⟩,
          fun hz => Or.inl hz⟩, hvp1, fun a ha => Or.inl ha⟩)
    split
    · exact ⟨CBR.of hm (checkWaiting_c hm.st alive),
        VOne.of_nv (fun o ho => ((checkWaiting_pk _ alive).2 o ho).2)⟩
    split
    · exact ⟨CBR.nil hm, VOne.of_nv (fun _ h => by cases h)⟩
    rename_i hprep
    have hpr : lb.preparing = true := by
      cases hp : lb.preparing
      · simp [hp] at hprep
      · rfl
    obtain ⟨hz, hw0, -⟩ := hv.prep hpr
    have hτx : τ.inst m.x = some r := by simpa using hrr
    have hs0 : lb.status = stNONE := hP m.x _ _ ⟨r, lb, hτx, hlb, hpr, rfl, rfl⟩
    have hx1 := modLb_at' hrr hlb (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    have hm2 := hm.modLb m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun r0 lb0 h1 h2 => by
        rw [hx1] at h1; cases h1; cases h2
        refine ⟨⟨rfl, fun h => by simp at h, fun hp => by simp only at hp; omega,
          fun _ => Or.inl hz⟩, ⟨hnd1, fun h => by simp at h, fun hp => by simp only at hp; omega,
          fun _ => comp_zero hz⟩, fun a ha => Or.inl ha⟩)
    have hx2 := modLb_at' hx1 rfl
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    have h1 := rfq_c (vk := vk) hm2 alive m.x hx2 rfl rfl hz hw0
      (by show lb.status < stACCEPTED; rw [hs0]; decide) rfl
      (by show isInitialBallot lb.lastTriedBallot m.x = false; rw [hltb]; exact hinit)
      (fun r' lb' h1 h2 => by
        rw [hτx] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨hpr, hz⟩)
    refine ⟨CBR.seq h1 (checkWaiting_c h1.1.st alive), fun q y b => ?_⟩
    simp only [List.filterMap_append, List.countP_append]
    rw [vone_nv (fun o ho => ((checkWaiting_pk _ alive).2 o ho).2), Nat.add_zero]
    exact rfq_vone hm2.st alive m.x q y b

end prepareReply

/-! ## A handler -/

/-- The acceptors a handler of `m` may count anew: a delivered ValidateOK's. -/
def nwOf (m : Msg C) : InstId → Int → Nat → Prop :=
  fun x b a => ∃ v, m = .validateOK v ∧ a = v.acceptorId ∧ x = v.x ∧ b = v.ballot

/-- The ValidateOKs a handler of `m` may send: a delivered Validate's answer. -/
def vkOf (τ : RState C) (m : Msg C) : Nat → ValidateOK → Prop :=
  fun q v => ∃ a, m = .validate a ∧ q = a.leaderId ∧ v.acceptorId = τ.id ∧ v.x = a.x ∧
    v.ballot = a.ballot

theorem hMsg_c {τ : RState C} (hS : VSt τ) (hP : PSt τ) (hB : BalSt τ) (alive : Nat → Bool)
    (m : Msg C) : CBR (nwOf m) (vkOf τ m) τ (hMsg τ alive m) ∧ VOne (hMsg τ alive m).2 := by
  cases m with
  | prepare m => exact ⟨hPrepare_c hS m, VOne.of_nv (fun o ho => ((hPrepare_pk τ m).2 o ho).2)⟩
  | prepareReply m => exact hPrepareReply_c hS hP alive m
  | preAccept m =>
    exact ⟨hPreAccept_c hS m, VOne.of_nv (fun o ho => ((hPreAccept_pk τ m).2 o ho).2)⟩
  | preAcceptReply m =>
    exact ⟨hPreAcceptReply_c hS hP alive m,
      VOne.of_nv (fun o ho => ((hPreAcceptReply_pk hP alive m).2 o ho).2)⟩
  | accept m => exact ⟨hAccept_c hS m, VOne.of_nv (fun o ho => ((hAccept_pk τ m).2 o ho).2)⟩
  | acceptReply m =>
    exact ⟨hAcceptReply_c hS hP hB alive m,
      VOne.of_nv (fun o ho => ((hAcceptReply_pk hP alive m).2 o ho).2)⟩
  | commit m =>
    exact ⟨hCommit_c hS alive m, VOne.of_nv (fun o ho => ((hCommit_pk τ alive m).2 o ho).2)⟩
  | validate m =>
    exact ⟨(hValidate_c hS m).mono_vk (fun q v h => ⟨m, rfl, h⟩),
      VOne.of_nv (fun o ho => ((hValidate_pk τ m).2 o ho).2)⟩
  | validateOK m =>
    exact ⟨(hValidateOK_c hS alive m).mono_nw (fun x b a h => Or.inl ⟨m, rfl, h⟩),
      VOne.of_nv (fun o ho => ((hValidateOK_pk τ alive m).2 o ho).2)⟩
  | waiting m =>
    exact ⟨hWaiting_c hS alive m, VOne.of_nv (fun o ho => ((hWaiting_pk τ alive m).2 o ho).2)⟩

/-! ## `hRecover` and `hPropose`: a new bookkeeping, nothing that `CauseInv` reads sent -/

/-- An output that is no Accept, Commit, Validate or ValidateOK. -/
def Quiet (o : Out C) : Prop :=
  ∀ q m, o = .send q m → (∃ pm, m = .prepare pm) ∨ (∃ pm, m = .preAccept pm)

theorem hRecover_v {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (x : InstId) :
    VSt (hRecover τ alive x).1 ∧
    (∀ y r lb, (hRecover τ alive x).1.inst y = some r → r.lb = some lb →
      (∃ r0, τ.inst y = some r0 ∧ r0.lb = some lb) ∨
      (y = x ∧ lb.validateOKs = [] ∧ ∀ b', heldAt τ x b' → b' < lb.lastTriedBallot)) ∧
    ∀ o ∈ (hRecover τ alive x).2, Quiet o := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), VSt τ0 →
      (∀ y r lb, τ0.inst y = some r → r.lb = some lb → ∃ r', τ.inst y = some r' ∧ r'.lb = some lb) →
      τ0.inst x = some r0 → (∀ r, τ.inst x = some r → r = r0) →
      let p := (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b))
      VSt p.1 ∧ (∀ y r lb, p.1.inst y = some r → r.lb = some lb →
        (∃ r0, τ.inst y = some r0 ∧ r0.lb = some lb) ∨
        (y = x ∧ lb.validateOKs = [] ∧ ∀ b', heldAt τ x b' → b' < lb.lastTriedBallot)) ∧
      ∀ o ∈ p.2, Quiet o := by
    intro τ0 r0 stop hS0 h0 hr0 hrr
    split
    · exact ⟨hS0, fun y r lb h1 h2 => Or.inl (h0 y r lb h1 h2), fun _ h => by cases h⟩
    · split
      · exact ⟨hS0, fun y r lb h1 h2 => Or.inl (h0 y r lb h1 h2), fun _ h => by cases h⟩
      · rename_i b hb
        refine ⟨fun y r lb hy hl => ?_, fun y r lb hy hl => ?_, fun o ho => ?_⟩
        · by_cases hyx : y = x
          · subst hyx
            simp only [setInst_inst, upd_same, Option.some.injEq] at hy
            subst hy
            simp only [Option.some.injEq] at hl
            subst hl
            exact ⟨by simp [ids], fun _ => ⟨rfl, rfl, rfl⟩, (fun h => by simp [lbDefault] at h),
              fun _ => comp_zero rfl⟩
          · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
            exact hS0 y r lb hy hl
        · by_cases hyx : y = x
          · subst hyx
            simp only [setInst_inst, upd_same, Option.some.injEq] at hy
            subst hy
            simp only [Option.some.injEq] at hl
            subst hl
            exact Or.inr ⟨rfl, rfl, fun b' ⟨r1, h1, hle⟩ => by
              show b' < b
              rw [hrr r1 h1] at hle; have := nextBallot_gt hb; omega⟩
          · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
            exact Or.inl (h0 y r lb hy hl)
        · simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
          rcases ho with rfl | ho
          · intro q m h; cases h
          · unfold bcastPrepare at ho
            obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
            intro q' m' h; cases h; exact Or.inl ⟨_, rfl⟩
  rcases hh : τ.inst x with _ | r0
  · have hS0 : VSt (τ.setInst x newInstanceDefault) := fun y r lb hy hl => by
      by_cases hyx : y = x
      · subst hyx; simp only [setInst_inst, upd_same, Option.some.injEq] at hy; subst hy
        simp [newInstanceDefault] at hl
      · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy; exact hS y r lb hy hl
    exact key _ newInstanceDefault false hS0 (fun y r lb hy hl => by
        by_cases hyx : y = x
        · subst hyx; simp only [setInst_inst, upd_same, Option.some.injEq] at hy; subst hy
          simp [newInstanceDefault] at hl
        · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy; exact ⟨r, hy, hl⟩)
      (by simp) (fun r h => by rw [hh] at h; cases h)
  · exact key τ r0 (decide (r0.status ≥ stCOMMITTED) && r0.cmds.isSome) hS
      (fun y r lb h1 h2 => ⟨r, h1, h2⟩) hh
      (fun r h => by rw [hh] at h; cases h; rfl)

theorem hPropose_v {τ : RState C} (hS : VSt τ) (alive : Nat → Bool) (props : List (Proposal C)) :
    VSt (hPropose τ alive props).1 ∧
    (∀ y r lb, (hPropose τ alive props).1.inst y = some r → r.lb = some lb →
      (∃ r0, τ.inst y = some r0 ∧ r0.lb = some lb) ∨
      (lb.validateOKs = [] ∧ isInitialBallot lb.lastTriedBallot y = true)) ∧
    ∀ o ∈ (hPropose τ alive props).2, Quiet o := by
  unfold hPropose
  split
  · exact ⟨hS, fun y r lb h1 h2 => Or.inl ⟨r, h1, h2⟩, fun _ h => by cases h⟩
  · unfold startPhase1
    dsimp only
    refine ⟨fun y r lb hy hl => ?_, fun y r lb hy hl => ?_, fun o ho => ?_⟩
    · simp only [updateConflicts_inst, setInst_inst, upd_apply] at hy
      split at hy
      · simp only [Option.some.injEq] at hy; subst hy; simp only [Option.some.injEq] at hl; subst hl
        exact ⟨by simp [ids, lbDefault], (fun h => by simp [lbDefault] at h),
          (fun h => by simp [lbDefault] at h), fun _ => comp_zero rfl⟩
      · exact hS y r lb hy hl
    · simp only [updateConflicts_inst, setInst_inst, upd_apply] at hy
      split at hy
      · rename_i hyx; subst hyx
        simp only [Option.some.injEq] at hy; subst hy; simp only [Option.some.injEq] at hl; subst hl
        exact Or.inr ⟨rfl, by simp [isInitialBallot]⟩
      · exact Or.inl ⟨r, hy, hl⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
      rcases ho with rfl | ho
      · intro q m h; cases h
      · obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho
        intro q' m' h; cases h; exact Or.inr ⟨_, rfl⟩

/-! ## The system invariant -/

/-- `p` answered `l`'s Validate `(x, b)`: its ValidateOK was sent. -/
def W (S : Sys C) (p l : Nat) (x : InstId) (b : Int) : Prop :=
  ∃ v, (p, l, Msg.validateOK v) ∈ S.sent ∧ v.x = x ∧ v.ballot = b

theorem W.mono {S T : Sys C} (h : ∀ e ∈ S.sent, e ∈ T.sent) {p l : Nat} {x : InstId} {b : Int}
    (hw : W S p l x b) : W T p l x b := by
  obtain ⟨v, h1, h2, h3⟩ := hw; exact ⟨v, h _ h1, h2, h3⟩

/-- **The causality invariant** (design.md). -/
structure CauseInv (S : Sys C) : Prop where
  st : ∀ i, VSt (S.rs i)
  /-- Validates go to the quorum of their bookkeeping, at a recovery ballot, to another replica. -/
  k6 : ∀ l p a, (l, p, Msg.validate a) ∈ S.sent → isInitialBallot a.ballot a.x = false ∧ p ≠ l ∧
    ∀ r lb, (S.rs l).inst a.x = some r → r.lb = some lb → lb.lastTriedBallot = a.ballot →
      0 < lb.rmax ∧ p ∈ ids (qOf lb)
  /-- A counted acceptor answered. -/
  k8 : ∀ l x r lb, (S.rs l).inst x = some r → r.lb = some lb → ∀ a ∈ lb.validateOKs,
    a = l ∨ W S a l x lb.lastTriedBallot
  /-- A ValidateOK answers a Validate. -/
  k4 : ∀ p l v, (p, l, Msg.validateOK v) ∈ S.sent → v.acceptorId = p ∧
    ∃ a, (l, p, Msg.validate a) ∈ S.sent ∧ a.x = v.x ∧ a.ballot = v.ballot
  /-- At most one Validate `(y, b)` in flight from `l` to `p`. -/
  k3 : ∀ l p y b, (S.net l p).countP (isValAt y b) ≤ 1
  /-- A Validate in flight is unanswered. -/
  k1 : ∀ l p a, Msg.validate a ∈ S.net l p → ¬ W S p l a.x a.ballot
  /-- An Accept or Commit `(x, b)` from `l` to `p` follows `p`'s answer to `l`'s Validate `(x, b)`. -/
  k2 : ∀ l p m x b, (l, p, m) ∈ S.sent → Msg.accX m = some (x, b) → ∀ a,
    (l, p, Msg.validate a) ∈ S.sent → a.x = x → a.ballot = b → W S p l x b

theorem causeInv_deliver {S : Sys C} (hI : CauseInv S) (hB : BallotInv S) (hN : NamesInv S)
    (hSf : SelfInv S) (hP : PrepInv S) (hBl : BalInv S) {fr to : Nat} (alive : Nat → Bool)
    {m : Msg C} {rest : List (Msg C)} (hnet : Picked (S.net fr to) m rest) :
    CauseInv (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to
      (hMsg (S.rs to) alive m).1 (hMsg (S.rs to) alive m).2) := by
  have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m hnet.mem
  have hc := hMsg_c (hI.st to) (hP.st to) (hBl.st to) alive m
  have hrq := hMsg_rq (hP.st to) alive m
  generalize hmsg : hMsg (S.rs to) alive m = pr at hc hrq ⊢
  obtain ⟨σ, os⟩ := pr
  obtain ⟨⟨hvr, hout⟩, hvone⟩ := hc
  obtain ⟨-, -, A, Bo, hAB, -, hA2, hBv⟩ := hrq
  generalize hS1 : ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) = S1
  have hs1 : S1.sent = S.sent := by rw [← hS1]
  have hr1 : S1.rs = S.rs := by rw [← hS1]
  have hn1 : ∀ a c, S1.net a c = upd S.net fr (upd (S.net fr) to rest) a c := by
    intro a c; rw [← hS1]
  have hsentT : ∀ a b c, (a, b, c) ∈ (S1.apply to σ os).sent ↔
      (a, b, c) ∈ S.sent ∨ (a = to ∧ Out.send b c ∈ os) := by
    intro a b c; rw [mem_apply_sent, hs1]
  have hsub : ∀ e ∈ S.sent, e ∈ (S1.apply to σ os).sent := by
    intro e he; obtain ⟨a, b, c⟩ := e; exact (hsentT a b c).mpr (Or.inl he)
  have rsT : ∀ j, (S1.apply to σ os).rs j = if j = to then σ else S.rs j := by
    intro j; rw [apply_rs_eq, hr1]
  have rsTo : (S1.apply to σ os).rs to = σ := by rw [rsT]; simp
  have hpa : ∀ q a, Out.send q (Msg.validate a) ∈ os → ∃ s, PrepAt (S.rs to) a.x a.ballot s := by
    intro q a ho
    simp only at hAB
    rw [hAB] at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hA2 _ ho q _ a.x a.ballot rfl rfl
    · have := hBv _ ho q _ rfl; simp [Msg.valX] at this
  have hid : σ.id = to := hvr.id.trans (hN.id to)
  have st : ∀ j, VSt ((S1.apply to σ os).rs j) := by
    intro j; rw [rsT]; split
    · exact hvr.st
    · exact hI.st j
  have k4 : ∀ p l v, (p, l, Msg.validateOK v) ∈ (S1.apply to σ os).sent → v.acceptorId = p ∧
      ∃ a, (l, p, Msg.validate a) ∈ (S1.apply to σ os).sent ∧ a.x = v.x ∧ a.ballot = v.ballot := by
    intro p l v h
    rcases (hsentT _ _ _).mp h with hA | ⟨rfl, ho⟩
    · obtain ⟨h1, a, h2, h3, h4⟩ := hI.k4 p l v hA
      exact ⟨h1, a, hsub _ h2, h3, h4⟩
    · obtain ⟨a, rfl, hl, hv1, hv2, hv3⟩ := hout _ ho
      have hlf : a.leaderId = fr := (hSf.msg fr p _ hmem).2 _ rfl
      refine ⟨by rw [hv1, hN.id], a, hsub _ ?_, hv2.symm, hv3.symm⟩
      rw [hl, hlf]; exact hmem
  have k8 : ∀ l x r lb, ((S1.apply to σ os).rs l).inst x = some r → r.lb = some lb →
      ∀ a ∈ lb.validateOKs, a = l ∨ W (S1.apply to σ os) a l x lb.lastTriedBallot := by
    intro l x r lb hr hl a ha
    rw [rsT] at hr
    split at hr
    · rename_i hlt
      obtain ⟨r0, lb0, hr0, hl0, hs, hok⟩ := hvr.back x r lb hr hl
      rcases hok a ha with h | h | ⟨v, rfl, rfl, hxv, hbv⟩
      · rcases hI.k8 to x r0 lb0 hr0 hl0 a h with h' | h'
        · exact Or.inl (h'.trans hlt.symm)
        · exact Or.inr (by rw [hs.ltb, hlt]; exact W.mono hsub h')
      · exact Or.inl (by rw [h, hN.id, hlt])
      · right
        refine ⟨v, hsub _ ?_, hxv.symm, by rw [hs.ltb]; exact hbv.symm⟩
        rw [(hI.k4 fr to v hmem).1, hlt]; exact hmem
    · exact (hI.k8 l x r lb hr hl a ha).imp id (W.mono hsub)
  have k6 : ∀ l p a, (l, p, Msg.validate a) ∈ (S1.apply to σ os).sent →
      isInitialBallot a.ballot a.x = false ∧ p ≠ l ∧ ∀ r lb, ((S1.apply to σ os).rs l).inst a.x = some r →
        r.lb = some lb → lb.lastTriedBallot = a.ballot → 0 < lb.rmax ∧ p ∈ ids (qOf lb) := by
    intro l p a h
    rcases (hsentT _ _ _).mp h with hA | ⟨rfl, ho⟩
    · obtain ⟨h1, h2, h3⟩ := hI.k6 l p a hA
      refine ⟨h1, h2, fun r lb hr hl hb => ?_⟩
      rw [rsT] at hr
      split at hr
      · rename_i hlt; subst hlt
        obtain ⟨r0, lb0, hr0, hl0, hs, -⟩ := hvr.back _ r lb hr hl
        obtain ⟨hz, hq⟩ := h3 r0 lb0 hr0 hl0 (by rw [← hs.ltb]; exact hb)
        obtain ⟨hz', hq', -⟩ := hs.pos hz
        exact ⟨hz', by rw [hq']; exact hq⟩
      · exact h3 r lb hr hl hb
    · obtain ⟨r, lb, hr, hl, hb, hz, hq, hne⟩ := hout _ ho
      have hv := hvr.st _ r lb hr hl
      refine ⟨by rw [← hb]; exact (hv.val hz).1, by rw [hid] at hne; exact hne,
        fun r' lb' hr' hl' _ => ?_⟩
      rw [rsTo, hr] at hr'; cases hr'; rw [hl] at hl'; cases hl'
      exact ⟨hz, hq⟩
  have k3 : ∀ l p y b, ((S1.apply to σ os).net l p).countP (isValAt y b) ≤ 1 := by
    intro l p y b
    rw [Sys.apply_net, List.countP_append]
    have hold : (S1.net l p).countP (isValAt y b) ≤ (S.net l p).countP (isValAt y b) := by
      rw [hn1]; exact (hnet.net_sub l p).countP_le
    have h0 := hI.k3 l p y b
    split
    · rename_i hlt; subst hlt
      by_cases hz : (os.filterMap (Out.sendTo p)).countP (isValAt y b) = 0
      · rw [hz]; omega
      · obtain ⟨M, hM, hMv⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hz)
        cases M with
        | validate a =>
          simp only [isValAt, decide_eq_true_eq] at hMv
          obtain ⟨s, r, lb, hr, hl, hp, hb', -⟩ := hpa _ _ (mem_filterMap_sendTo hM)
          have hold0 : (S.net l p).countP (isValAt y b) = 0 := by
            rw [List.countP_eq_zero]
            intro M' hM' hv'
            cases M' with
            | validate a' =>
              simp only [isValAt, decide_eq_true_eq] at hv'
              obtain ⟨-, -, h3⟩ := hI.k6 l p a' (hB.net l p _ hM')
              have h4 := (h3 r lb (by rw [hv'.1, ← hMv.1]; exact hr) hl
                (by rw [hb', hv'.2, hMv.2])).1
              have h5 := ((hI.st l) _ r lb hr hl).prep hp
              omega
            | _ => simp [isValAt] at hv'
          have : (os.filterMap (Out.sendTo p)).countP (isValAt y b) ≤ 1 := hvone p y b
          omega
        | _ => simp [isValAt] at hMv
    · simp only [List.countP_nil]; omega
  have k1 : ∀ l p a, Msg.validate a ∈ (S1.apply to σ os).net l p →
      ¬ W (S1.apply to σ os) p l a.x a.ballot := by
    intro l p a hn ⟨v, hv, hvx, hvb⟩
    rcases mem_apply_net hn with hnA | ⟨rfl, ho⟩
    · have hnU : Msg.validate a ∈ upd S.net fr (upd (S.net fr) to rest) l p := by
        rw [← hn1]; exact hnA
      have hn0 : Msg.validate a ∈ S.net l p := hnet.net_mem hnU
      rcases (hsentT _ _ _).mp hv with hvA | ⟨rfl, ho⟩
      · exact hI.k1 l p a hn0 ⟨v, hvA, hvx, hvb⟩
      · obtain ⟨a0, rfl, hl, -, hx0, hb0⟩ := hout _ ho
        have hlf : a0.leaderId = fr := (hSf.msg fr p _ hmem).2 _ rfl
        rw [hlf] at hl; subst hl
        have hc3 := hI.k3 l p a.x a.ballot
        rw [hnet.countP (isValAt a.x a.ballot)] at hc3
        have hpos : isValAt a.x a.ballot (Msg.validate a0) = true := by
          simp only [isValAt, decide_eq_true_eq]; exact ⟨by rw [← hx0, hvx], by rw [← hb0, hvb]⟩
        simp only [hpos, ↓reduceIte] at hc3
        have hrest : Msg.validate a ∈ rest := by simpa using hnU
        have := List.countP_pos_iff.mpr ⟨_, hrest,
          (by simp [isValAt] : isValAt a.x a.ballot (Msg.validate a) = true)⟩
        omega
    · obtain ⟨-, -, -, -, -, -, -, hne⟩ := hout _ ho
      rcases (hsentT _ _ _).mp hv with hvA | ⟨hpl, -⟩
      · obtain ⟨-, a', h1, h2, h3⟩ := hI.k4 p l v hvA
        obtain ⟨s, r1, lb1, hr1, hl1, hp1, hb1, -⟩ := hpa _ _ ho
        have h4 := ((hI.k6 l p a' h1).2.2 r1 lb1 (by rw [h2, hvx]; exact hr1) hl1
          (by rw [hb1, h3, hvb])).1
        have h5 := ((hI.st l) _ r1 lb1 hr1 hl1).prep hp1
        omega
      · rw [hid] at hne; exact hne hpl
  have k2 : ∀ l p m' x b, (l, p, m') ∈ (S1.apply to σ os).sent → Msg.accX m' = some (x, b) →
      ∀ a, (l, p, Msg.validate a) ∈ (S1.apply to σ os).sent → a.x = x → a.ballot = b →
        W (S1.apply to σ os) p l x b := by
    intro l p m' x b hm' hx a ha hax hab
    rcases (hsentT _ _ _).mp hm' with hmA | ⟨rfl, ho⟩
    · rcases (hsentT _ _ _).mp ha with haA | ⟨rfl, hoa⟩
      · exact W.mono hsub (hI.k2 l p m' x b hmA hx a haA hax hab)
      · obtain ⟨s, hps⟩ := hpa _ _ hoa
        exact absurd (by rw [← hax, ← hab]; exact hps) (hP.msg _ p m' x b hmA hx s)
    · have hacc : AccAt σ x b := by
        cases m' with
        | accept a' =>
          simp only [Msg.accX, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx; exact hout _ ho
        | commit a' =>
          simp only [Msg.accX, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx; exact hout _ ho
        | _ => simp [Msg.accX] at hx
      obtain ⟨r, lb, hr, hl, hb, -, hcomp⟩ := hacc
      obtain ⟨-, hne, h3⟩ := k6 _ p a ha
      obtain ⟨hz, hq⟩ := h3 r lb (by rw [rsTo, hax]; exact hr) hl (by rw [hb, hab])
      rcases k8 _ x r lb (by rw [rsTo]; exact hr) hl p (hcomp hz p hq) with h | h
      · exact absurd h hne
      · rw [hb] at h; exact h
  exact ⟨st, k6, k8, k4, k3, k1, k2⟩

/-- A step of replica `i` writing only new bookkeepings with no counted acceptor at ballots no
Validate of `i` is at, and sending nothing `CauseInv` reads. -/
theorem causeInv_quiet {S : Sys C} (hI : CauseInv S) (i : Nat) (σ : RState C) (os : List (Out C))
    (hst : VSt σ)
    (hlb : ∀ y r lb, σ.inst y = some r → r.lb = some lb →
      (∃ r0, (S.rs i).inst y = some r0 ∧ r0.lb = some lb) ∨
      (lb.validateOKs = [] ∧ ∀ p a, (i, p, Msg.validate a) ∈ S.sent → a.x = y →
        a.ballot ≠ lb.lastTriedBallot))
    (hq : ∀ o ∈ os, Quiet o) : CauseInv (S.apply i σ os) := by
  have hnq : ∀ q m, Out.send q m ∈ os → Msg.accX m = none ∧ (∀ a, m ≠ .validate a) ∧
      (∀ v, m ≠ .validateOK v) := by
    intro q m ho
    rcases hq _ ho q m rfl with ⟨pm, rfl⟩ | ⟨pm, rfl⟩ <;>
      exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hsentT : ∀ a b c, (a, b, c) ∈ (S.apply i σ os).sent ↔
      (a, b, c) ∈ S.sent ∨ (a = i ∧ Out.send b c ∈ os) := fun a b c => mem_apply_sent
  have hsub : ∀ e ∈ S.sent, e ∈ (S.apply i σ os).sent := by
    intro e he; obtain ⟨a, b, c⟩ := e; exact (hsentT a b c).mpr (Or.inl he)
  have hval : ∀ l p a, (l, p, Msg.validate a) ∈ (S.apply i σ os).sent → (l, p, Msg.validate a) ∈ S.sent := by
    intro l p a h
    rcases (hsentT _ _ _).mp h with h | ⟨-, ho⟩
    · exact h
    · exact absurd rfl ((hnq _ _ ho).2.1 a)
  have hvok : ∀ p l v, (p, l, Msg.validateOK v) ∈ (S.apply i σ os).sent →
      (p, l, Msg.validateOK v) ∈ S.sent := by
    intro p l v h
    rcases (hsentT _ _ _).mp h with h | ⟨-, ho⟩
    · exact h
    · exact absurd rfl ((hnq _ _ ho).2.2 v)
  have hW : ∀ p l x b, W (S.apply i σ os) p l x b → W S p l x b := by
    intro p l x b ⟨v, h1, h2, h3⟩; exact ⟨v, hvok _ _ _ h1, h2, h3⟩
  have hnetT : ∀ l p M, M ∈ (S.apply i σ os).net l p → (∀ a, M ≠ .validate a) ∨ M ∈ S.net l p := by
    intro l p M h
    rcases mem_apply_net h with h | ⟨-, ho⟩
    · exact Or.inr h
    · exact Or.inl (hnq _ _ ho).2.1
  refine ⟨fun j => ?_, fun l p a h => ?_, fun l x r lb hr hl a ha => ?_, fun p l v h => ?_,
    fun l p y b => ?_, fun l p a hn hw => ?_, fun l p m x b hm hx a ha hax hab => ?_⟩
  · rw [apply_rs_eq]; split
    · exact hst
    · exact hI.st j
  · obtain ⟨h1, h2, h3⟩ := hI.k6 l p a (hval _ _ _ h)
    refine ⟨h1, h2, fun r lb hr hl hb => ?_⟩
    rw [apply_rs_eq] at hr
    split at hr
    · rename_i hli; subst hli
      rcases hlb _ r lb hr hl with ⟨r0, hr0, hl0⟩ | ⟨-, hf⟩
      · exact h3 r0 lb hr0 hl0 hb
      · exact absurd hb.symm (hf p a (hval _ _ _ h) rfl)
    · exact h3 r lb hr hl hb
  · rw [apply_rs_eq] at hr
    split at hr
    · rename_i hli; subst hli
      rcases hlb _ r lb hr hl with ⟨r0, hr0, hl0⟩ | ⟨h0, -⟩
      · exact (hI.k8 l x r0 lb hr0 hl0 a ha).imp id (W.mono hsub)
      · rw [h0] at ha; cases ha
    · exact (hI.k8 l x r lb hr hl a ha).imp id (W.mono hsub)
  · obtain ⟨h1, a, h2, h3, h4⟩ := hI.k4 p l v (hvok _ _ _ h)
    exact ⟨h1, a, hsub _ h2, h3, h4⟩
  · rw [Sys.apply_net, List.countP_append]
    have h0 := hI.k3 l p y b
    have : ((if l = i then os.filterMap (Out.sendTo p) else []).countP (isValAt y b)) = 0 := by
      rw [List.countP_eq_zero]
      intro M hM
      split at hM
      · have := (hnq _ _ (mem_filterMap_sendTo hM)).2.1
        cases M with
        | validate a => exact absurd rfl (this a)
        | _ => simp [isValAt]
      · cases hM
    omega
  · rcases hnetT _ _ _ hn with h | h
    · exact h a rfl
    · exact hI.k1 l p a h (hW _ _ _ _ hw)
  · rcases (hsentT _ _ _).mp hm with hm | ⟨-, ho⟩
    · exact W.mono hsub (hI.k2 l p m x b hm hx a (hval _ _ _ ha) hax hab)
    · rw [(hnq _ _ ho).1] at hx; cases hx

theorem causeInv_step {S S' : Sys C} (hI : CauseInv S) (hB : BallotInv S) (hN : NamesInv S)
    (hSf : SelfInv S) (hP : PrepInv S) (hBl : BalInv S) (hs : Step S S') : CauseInv S' := by
  cases hs with
  | propose i alive props hi _ _ =>
    obtain ⟨h1, h2, h3⟩ := hPropose_v (hI.st i) alive props
    refine causeInv_quiet hI i _ _ h1 (fun y r lb hy hl => ?_) h3
    rcases h2 y r lb hy hl with h | ⟨h0, hin⟩
    · exact Or.inl h
    · refine Or.inr ⟨h0, fun p a ha hax hb => ?_⟩
      have := (hI.k6 i p a ha).1
      rw [hb, hax, hin] at this; cases this
  | deliver fr to alive m rest _ hnet => exact causeInv_deliver hI hB hN hSf hP hBl alive hnet
  | lose fr to m rest hnet =>
    refine ⟨hI.st, hI.k6, hI.k8, hI.k4, fun l p y b => ?_, fun l p a hn => ?_, hI.k2⟩
    · exact Nat.le_trans (hnet.net_sub l p).countP_le (hI.k3 l p y b)
    · exact hI.k1 l p a (hnet.net_mem hn)
  | recover i alive x hi _ _ =>
    obtain ⟨h1, h2, h3⟩ := hRecover_v (hI.st i) alive x
    refine causeInv_quiet hI i _ _ h1 (fun y r lb hy hl => ?_) h3
    rcases h2 y r lb hy hl with h | ⟨rfl, h0, hbal⟩
    · exact Or.inl h
    · refine Or.inr ⟨h0, fun p a ha hax hb => ?_⟩
      have hh := hBl.msg i p _ a.x a.ballot ha rfl
      rw [hax] at hh
      have := hbal _ hh
      omega
  | beLeader i _ =>
    have he : ∀ j, ((({ S with rs := upd S.rs i { S.rs i with isLeader := true } } : Sys C).rs j).inst =
        (S.rs j).inst) := by
      intro j; simp only [upd_apply]; split
      · rename_i h; subst h; rfl
      · rfl
    refine ⟨fun j => (hI.st j).of_inst (he j), fun l p a h => ?_, fun l x r lb hr hl => ?_,
      hI.k4, hI.k3, hI.k1, hI.k2⟩
    · obtain ⟨h1, h2, h3⟩ := hI.k6 l p a h
      exact ⟨h1, h2, fun r lb hr hl hb => h3 r lb (by rw [← he l]; exact hr) hl hb⟩
    · exact hI.k8 l x r lb (by rw [← he l]; exact hr) hl

theorem causeInv_init (t : Bool) : CauseInv (Sys.init (C := C) t) := by
  refine ⟨fun i x r lb h => by simp [Sys.init, RState.init] at h, fun l p a h => by
    simp [Sys.init] at h, fun l x r lb h => by simp [Sys.init, RState.init] at h,
    fun p l v h => by simp [Sys.init] at h, fun l p y b => by simp [Sys.init],
    fun l p a h => by simp [Sys.init] at h, fun l p m x b h => by simp [Sys.init] at h⟩

/-- Every reachable system satisfies `CauseInv`. -/
theorem causeInv_reachable : ∀ S : Sys C, Reachable S → CauseInv S :=
  reachable_induction _ causeInv_init (fun S _ hR hI hs =>
    causeInv_step hI (ballotInv_reachable S hR) (namesInv_reachable S hR) (selfInv_reachable S hR)
      (prepInv_reachable S hR) (balInv_reachable S hR) hs)

end Cause

/-- **Causality** (replaces the FIFO streams' order): an Accept or Commit `(x, b)` from `l` to
`p` and a Validate `(x, b)` from `l` still in flight to `p` never coexist, as `p` answered the
Validate before `l` sent the Accept or Commit (`Cause.CauseInv.k2`), and a Validate in flight is
unanswered (`k1`). -/
theorem causeKey_reachable (S : Sys C) (hR : Reachable S) :
    ∀ l p a m, Msg.validate a ∈ S.net l p → (l, p, m) ∈ S.sent →
      Msg.accX m = some (a.x, a.ballot) → False := by
  intro l p a m hn hm hx
  have hI := Cause.causeInv_reachable S hR
  exact hI.k1 l p a hn (hI.k2 l p m a.x a.ballot hm hx a ((ballotInv_reachable S hR).net l p _ hn)
    rfl rfl)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-
**`JustInv` of every reachable system** (Safe.lean: every Accept issued is justified, `Safe.AJ`;
helper h142's design, /shared/tmp/zeldovich-proving-3/i76/h142/design.md).

An Accept issued is an acceptance event (One's `msg`); an acceptance at the initial ballot `x.q` is
justified by its ballot, and every other one is a `recoveryAccept` (or `hAccept`'s copy of an Accept
sent, justified before). Per block, in LbQ2.lean's and VisRA.lean's shape over the step's final
system `T`: `JB T l (σ, os)` (given the block's events in `T`, the state is `JSt T` and every
acceptance among the outputs is justified, `JO`), from a state where LbQ2's `QSt` (the flagged
bookkeeping's quorum `G`), VisRA's `VSt` (a committed record's commit logged) and `JSt` hold. `JSt`:
every bookkeeping's `inv` entries come from logged validations of `x` (`prov`), its
`prepareReplies` are RecoverOKs of `x` at its ballot (`reps`), and a record's `waitingK` is backed
by a logged `waitingSent` (`wk`). The recovery lines: l. 55 (a decided reply at `bmax`), l. 56 (`x.q`
answered undecided, `q_undec`), l. 57/59-60 (`rset` too small), l. 64/72-73 (the head of `rset`,
`G`), l. 65/70/74 (a Nop against a fast commit, `NoFastW`, from `prov`, ValidSound's `KS` and
`initUnique`; l. 70's committed record by `VSt`, l. 74's `waitingK` by `wk`), l. 76-79 (a late
reply, `reps`).
-/
module

public import Proof.AbstractBullets
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Safe
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.VisRA
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.ValidSound
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.WaitK

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -6.5% of this module's CPU (2026-12-24; notes/STATUS.md, "Build performance (2026-12-24)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace JI

open LbQ2 (EO EO.left EO.right QB QSt G QLb qOf QRep Pre modLb_eq modLb_modLb head?_cons dam_false
  not_inQuorum inQuorum_mem)
open VisRA (VSt VB VLb)
open Safe (AJ NoFastW)

/-! ## Justifications -/

/-- `AJ`'s recovery part (without `n ≤ b`). -/
def AJr (S : Sys C) (x : InstId) (b : Int) (w : Val C) : Prop :=
  ∃ Q, recQuorum S Q x b ∧
    ((∃ e ∈ Q, stACCEPTED ≤ e.status ∧ abal e.vballot = bmaxOf Q ∧
        w = ⟨e.command, e.seq, e.deps⟩) ∨
     (decidedAtMax Q = false ∧
      ((w = nopVal ∧ ∃ m, recReply S m ∧ m.x = x ∧ m.ballot = b ∧ m.acceptorId = x.q ∧
          m.status < stACCEPTED) ∨
       (x.q ∉ Q.map (·.acceptorId) ∧
         ((w = nopVal ∧ (rset Q).length < Q.length - eR) ∨
          (∃ h, (rset Q).head? = some h ∧ w = ⟨h.command, h.seq, h.deps⟩) ∨
          (w = nopVal ∧ NoFastW S x Q))) ∨
       (∃ m, recReply S m ∧ m.x = x ∧ m.ballot = b ∧ stACCEPTED ≤ m.status ∧
          w = ⟨m.command, m.seq, m.deps⟩))))

section ctors
variable {S : Sys C} {Q : List (PrepareReply C)} {x : InstId} {b : Int}

theorem ajr_cD (hq : recQuorum S Q x b) {e : PrepareReply C} (he : e ∈ Q)
    (h1 : stACCEPTED ≤ e.status) (h2 : abal e.vballot = bmaxOf Q) :
    AJr S x b ⟨e.command, e.seq, e.deps⟩ := ⟨Q, hq, Or.inl ⟨e, he, h1, h2, rfl⟩⟩

theorem ajr_56 (hq : recQuorum S Q x b) (hd : decidedAtMax Q = false) {m : PrepareReply C}
    (hm : recReply S m) (h1 : m.x = x) (h2 : m.ballot = b) (h3 : m.acceptorId = x.q)
    (h4 : m.status < stACCEPTED) : AJr S x b nopVal :=
  ⟨Q, hq, Or.inr ⟨hd, Or.inl ⟨rfl, m, hm, h1, h2, h3, h4⟩⟩⟩

theorem ajr_u2 (hq : recQuorum S Q x b) (hd : decidedAtMax Q = false)
    (hx : x.q ∉ Q.map (·.acceptorId)) (hl : (rset Q).length < Q.length - eR) :
    AJr S x b nopVal :=
  ⟨Q, hq, Or.inr ⟨hd, Or.inr (Or.inl ⟨hx, Or.inl ⟨rfl, hl⟩⟩)⟩⟩

theorem ajr_u3 (hq : recQuorum S Q x b) (hd : decidedAtMax Q = false)
    (hx : x.q ∉ Q.map (·.acceptorId)) {h : PrepareReply C} (hh : (rset Q).head? = some h) :
    AJr S x b ⟨h.command, h.seq, h.deps⟩ :=
  ⟨Q, hq, Or.inr ⟨hd, Or.inr (Or.inl ⟨hx, Or.inr (Or.inl ⟨h, hh, rfl⟩)⟩)⟩⟩

theorem ajr_nf (hq : recQuorum S Q x b) (hd : decidedAtMax Q = false)
    (hx : x.q ∉ Q.map (·.acceptorId)) (hn : NoFastW S x Q) : AJr S x b nopVal :=
  ⟨Q, hq, Or.inr ⟨hd, Or.inr (Or.inl ⟨hx, Or.inr (Or.inr ⟨rfl, hn⟩)⟩)⟩⟩

theorem ajr_late (hq : recQuorum S Q x b) (hd : decidedAtMax Q = false) {m : PrepareReply C}
    (hm : recReply S m) (h1 : m.x = x) (h2 : m.ballot = b) (h3 : stACCEPTED ≤ m.status) :
    AJr S x b ⟨m.command, m.seq, m.deps⟩ :=
  ⟨Q, hq, Or.inr ⟨hd, Or.inr (Or.inr ⟨m, hm, h1, h2, h3, rfl⟩)⟩⟩

end ctors

section mono
variable {S S' : Sys C} (he : ∀ a ∈ S.evs, a ∈ S'.evs) (hs : ∀ a ∈ S.sent, a ∈ S'.sent)
include he hs

theorem rr_mono {m : PrepareReply C} (h : recReply S m) : recReply S' m := by
  rcases h with ⟨fr, to, h⟩ | ⟨p, h⟩
  · exact Or.inl ⟨fr, to, hs _ h⟩
  · exact Or.inr ⟨p, he _ h⟩

theorem rq_mono {Q : List (PrepareReply C)} {x : InstId} {b : Int} (h : recQuorum S Q x b) :
    recQuorum S' Q x b :=
  ⟨h.1, h.2.1, fun m hm => ⟨rr_mono he hs (h.2.2 m hm).1, (h.2.2 m hm).2⟩⟩

theorem nfw_mono {Q : List (PrepareReply C)} {x : InstId} (h : NoFastW S x Q) : NoFastW S' x Q := by
  obtain ⟨h0, rest, y, h1, h2, h3, h4⟩ := h
  refine ⟨h0, rest, y, h1, h2, h3, ?_⟩
  rcases h4 with ⟨b, vy, hc, a1, a2, a3⟩ | ⟨c', s', d', ⟨p, v, b', hp⟩, a1, a2, a3⟩
  · refine Or.inl ⟨b, vy, ?_, a1, a2, a3⟩
    rcases hc with ⟨l, fr, to, hm⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨l, fr, to, hs _ hm⟩
    · exact Or.inr ⟨p, he _ hp⟩
  · refine Or.inr ⟨c', s', d', ⟨p, v, b', he _ hp⟩, a1, a2, ?_⟩
    rcases a3 with a3 | ⟨p', k, hk, hk'⟩
    · exact Or.inl a3
    · exact Or.inr ⟨p', k, he _ hk, hk'⟩

theorem ajr_mono {x : InstId} {b : Int} {w : Val C} (h : AJr S x b w) : AJr S' x b w := by
  obtain ⟨Q, hq, h⟩ := h
  refine ⟨Q, rq_mono he hs hq, ?_⟩
  rcases h with h | ⟨hd, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨hd, ?_⟩
    rcases h with ⟨hw, m, hm, r⟩ | ⟨hx, h⟩ | ⟨m, hm, r⟩
    · exact Or.inl ⟨hw, m, rr_mono he hs hm, r⟩
    · refine Or.inr (Or.inl ⟨hx, ?_⟩)
      rcases h with h | h | ⟨hw, hn⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hw, nfw_mono he hs hn⟩)
    · exact Or.inr (Or.inr ⟨m, rr_mono he hs hm, r⟩)

theorem aj_mono {x : InstId} {b : Int} {w : Val C} (h : AJ S x b w) : AJ S' x b w := by
  rcases h with h | ⟨hb, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, ajr_mono he hs h⟩

end mono

/-- An acceptance's justification, from `ballotsOwned`: its ballot is `x.q` (below `n`) or a recovery
ballot. -/
theorem aj_of [LawfulEpCmd C] {S : Sys C} (hR : Reachable S) {p : Nat} {x : InstId} {b : Int} {w : Val C}
    (hev : (p, Ev.accepted x b w) ∈ S.evs) (h : AJ S x b w ∨ AJr S x b w ∨ b = x.q) :
    AJ S x b w := by
  have hxq : x.q < nR := by
    have := ev_row_lt hR hev
    simpa [Ev.inst] using this
  have init : b = x.q → AJ S x b w := fun hb => Or.inl (by rw [hb]; exact_mod_cast hxq)
  rcases h with h | h | h
  · exact h
  · rcases ballotsOwned_reachable S hR p x b w hev with hb | hb
    · exact init hb
    · exact Or.inr ⟨hb.1, h⟩
  · exact init h

/-! ## Against a fast commit (l. 65, 70, 74) -/

/-- The second half of `NoFastW`'s case (b). -/
def SideW (S : Sys C) (Q : List (PrepareReply C)) (y : InstId) : Prop :=
  (y.q ∉ Q.map (·.acceptorId) ∧ (rset Q).length ≤ Q.length - eR) ∨
    ∃ p k, evAt S p (.waitingSent y k) ∧ k > (slowQuorum : Int) - eR

section laws
variable [LawfulEpCmd C]

theorem own_of_commit {T : Sys C} (hT : Reachable T) {y : InstId} {b : Int} {v : Val C}
    (hc : commitIssued T y b v) (hnn : isNop v.cmds = false) : ∃ s d, OwnInit T y v.cmds s d := by
  rcases pay_reachable T hT y b v (Or.inr hc) with h | h
  · rw [h, isNop_noop] at hnn; cases hnn
  · exact h

theorem own_of_initOf {T : Sys C} (hT : Reachable T) {y : InstId} {c : List C} {s : Int}
    {d : List Int} (h : initOf T y c s d) : OwnInit T y c s d := by
  obtain ⟨p, v, hp⟩ := h
  exact ownInit_of T hT (Or.inl ⟨v, hp⟩)

/-- An entry `k` of a list `L` whose entries come from logged validations of `x`, against the head
`ch` of `rset Q` that `l` validated: `NoFastW` (case (a) for a committed entry, else case (b) with
`side`). -/
theorem nofast_k {T : Sys C} (hT : Reachable T) {x : InstId} {l : Nat} {β : Int}
    {Q : List (PrepareReply C)} {ch : PrepareReply C} {rest : List (PrepareReply C)}
    (hQ : rset Q = ch :: rest) {inv0 : List (Nat × Nat × Nat)}
    (hval : (l, Ev.validated x β ch.command ch.seq ch.deps inv0) ∈ T.evs)
    {L : List (Nat × Nat × Nat)}
    (hprov : ∀ k ∈ L, ∃ p b c s d inv, (p, Ev.validated x b c s d inv) ∈ T.evs ∧ k ∈ inv)
    {k : Nat × Nat × Nat} (hk : k ∈ L)
    (hside : k.2.2 < stCOMMITTED → SideW T Q ⟨k.1, k.2.1⟩) : NoFastW T x Q := by
  obtain ⟨p, b', c, s, d, invp, hev, hkin⟩ := hprov k hk
  obtain ⟨rfl, -, rfl⟩ := initUnique_reachable T hT p l x c ch.command s ch.seq d ch.deps
    (Or.inr ⟨b', invp, hev⟩) (Or.inr ⟨β, inv0, hval⟩)
  obtain ⟨k1, k2, k3, k4⟩ := vsInv_reachable T hT p x b' _ s _ invp hev k hkin
  refine ⟨ch, rest, ⟨k.1, k.2.1⟩, hQ, k1, k2, ?_⟩
  by_cases hc : stCOMMITTED ≤ k.2.2
  · exact Or.inl (k3 hc)
  · obtain ⟨c', s', d', hi, hcf, hx⟩ := k4 (Nat.lt_of_not_le hc)
    exact Or.inr ⟨c', s', d', hi, hcf, hx, hside (Nat.lt_of_not_le hc)⟩

/-- l. 70: an entry committed non-Nop at `l` without `x` in its deps. -/
theorem nofast_70 {T : Sys C} (hT : Reachable T) {x : InstId} {l : Nat} {β : Int}
    {Q : List (PrepareReply C)} {ch : PrepareReply C} {rest : List (PrepareReply C)}
    (hQ : rset Q = ch :: rest) {inv0 : List (Nat × Nat × Nat)}
    (hval : (l, Ev.validated x β ch.command ch.seq ch.deps inv0) ∈ T.evs)
    {L : List (Nat × Nat × Nat)}
    (hprov : ∀ k ∈ L, ∃ p b c s d inv, (p, Ev.validated x b c s d inv) ∈ T.evs ∧ k ∈ inv)
    {k : Nat × Nat × Nat} (hk : k ∈ L) {b : Int} {vy : Val C}
    (hcom : commitIssued T ⟨k.1, k.2.1⟩ b vy) (hnn : isNop vy.cmds = false)
    (hxd : inDeps vy.deps x = false) : NoFastW T x Q := by
  obtain ⟨p, b', c, s, d, invp, hev, hkin⟩ := hprov k hk
  obtain ⟨rfl, -, rfl⟩ := initUnique_reachable T hT p l x c ch.command s ch.seq d ch.deps
    (Or.inr ⟨b', invp, hev⟩) (Or.inr ⟨β, inv0, hval⟩)
  obtain ⟨k1, k2, k3, k4⟩ := vsInv_reachable T hT p x b' _ s _ invp hev k hkin
  obtain ⟨s0, d0, ho⟩ := own_of_commit hT hcom hnn
  refine ⟨ch, rest, ⟨k.1, k.2.1⟩, hQ, k1, k2, Or.inl ⟨b, vy, hcom, hnn, ?_, hxd⟩⟩
  by_cases hc : stCOMMITTED ≤ k.2.2
  · obtain ⟨b2, vy2, hc2, hn2, hcf2, -⟩ := k3 hc
    obtain ⟨s2, d2, ho2⟩ := own_of_commit hT hc2 hn2
    rw [ownInit_unique T hT ho ho2]; exact hcf2
  · obtain ⟨c', s', d', hi, hcf, -⟩ := k4 (Nat.lt_of_not_le hc)
    rw [ownInit_unique T hT ho (own_of_initOf hT hi)]; exact hcf

end laws

/-- A flagged bookkeeping's quorum is a recovery quorum. -/
theorem rq_of_G {T : Sys C} {E : Ev C → Prop} {x : InstId} {lb : LbRec C}
    (h : G (recReply T) E x lb) : recQuorum T (qOf lb) x lb.lastTriedBallot := by
  obtain ⟨g1, g2, g3, -⟩ := h
  refine ⟨?_, g3.1, g3.2⟩
  unfold qOf; rw [List.length_take]; omega

theorem qOf_len {T : Sys C} {E : Ev C → Prop} {x : InstId} {lb : LbRec C}
    (h : G (recReply T) E x lb) : (qOf lb).length = lb.qSize := by
  obtain ⟨g1, g2, -⟩ := h
  unfold qOf; rw [List.length_take]; omega

/-- l. 64/72-73: the head of `rset Q`. -/
theorem ajr_head {T : Sys C} {E : Ev C → Prop} {x : InstId} {lb : LbRec C}
    (h : G (recReply T) E x lb) :
    AJr T x lb.lastTriedBallot ⟨lb.cmds.getD [], lb.seq, lb.deps⟩ := by
  have hq := rq_of_G h
  obtain ⟨-, -, -, g4, -, -, ⟨ch, rest, a1, a2, a3, a4, -⟩, -⟩ := h
  have := ajr_u3 hq g4.1 g4.2 (h := ch) (by rw [a1]; rfl)
  rw [a2, a3, a4]; exact this

/-! ## The state predicate -/

/-- A bookkeeping of `x`: `prov` and `reps`. -/
def JLb (T : Sys C) (x : InstId) (lb : LbRec C) : Prop :=
  (∀ k ∈ lb.inv, ∃ p b c s d inv, (p, Ev.validated x b c s d inv) ∈ T.evs ∧ k ∈ inv) ∧
  (∀ e ∈ lb.prepareReplies, recReply T e ∧ e.x = x ∧ e.ballot = lb.lastTriedBallot)

def JRec (T : Sys C) (x : InstId) (r : InstRec C) : Prop :=
  (∀ lb, r.lb = some lb → JLb T x lb) ∧
  (0 < r.waitingK → ∃ p k, (p, Ev.waitingSent x k) ∈ T.evs ∧ r.waitingK ≤ k)

def JSt (T : Sys C) (σ : RState C) : Prop := ∀ x r, σ.inst x = some r → JRec T x r

theorem JLb.frame {T : Sys C} {x : InstId} {lb lb' : LbRec C} (h : JLb T x lb)
    (h1 : lb'.inv = lb.inv) (h2 : lb'.prepareReplies = lb.prepareReplies)
    (h3 : lb'.lastTriedBallot = lb.lastTriedBallot) : JLb T x lb' :=
  ⟨by rw [h1]; exact h.1, by rw [h2, h3]; exact h.2⟩

theorem jlb_nil {T : Sys C} {x : InstId} {lb : LbRec C} (h1 : lb.inv = [])
    (h2 : lb.prepareReplies = []) : JLb T x lb :=
  ⟨(by rw [h1]; intro k hk; cases hk), (by rw [h2]; intro e he; cases he)⟩

theorem JSt.mono {T T' : Sys C} (he : ∀ a ∈ T.evs, a ∈ T'.evs) (hs : ∀ a ∈ T.sent, a ∈ T'.sent)
    {σ : RState C} (h : JSt T σ) : JSt T' σ := by
  intro x r hr
  obtain ⟨h1, h2⟩ := h x r hr
  refine ⟨fun lb hl => ?_, fun hw => ?_⟩
  · obtain ⟨a, b⟩ := h1 lb hl
    refine ⟨fun k hk => ?_, fun e hm => ?_⟩
    · obtain ⟨p, b', c, s, d, inv, h3, h4⟩ := a k hk
      exact ⟨p, b', c, s, d, inv, he _ h3, h4⟩
    · obtain ⟨c1, c2, c3⟩ := b e hm
      exact ⟨rr_mono he hs c1, c2, c3⟩
  · obtain ⟨p, k, h3, h4⟩ := h2 hw
    exact ⟨p, k, he _ h3, h4⟩

namespace JSt

variable {T : Sys C} {σ : RState C}

theorem of_inst (h : JSt T σ) {σ' : RState C} (he : σ'.inst = σ.inst) : JSt T σ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem bumpRecv (h : JSt T σ) (b : Int) : JSt T (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : JSt T σ) (q : Nat) (n : Int) : JSt T (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : JSt T σ) (cmds : List C) (x : InstId) (seq : Int) :
    JSt T (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : JSt T σ) (L : List InstId) :
    JSt T { σ with waitingRecoveries := L } := h.of_inst rfl
theorem crtSet (h : JSt T σ) (f : Nat → Int) : JSt T { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : JSt T σ) (x : InstId) (r' : InstRec C) (hr : JRec T x r') :
    JSt T (σ.setInst x r') := by
  intro y r hy
  by_cases hyx : y = x
  · subst hyx
    simp only [setInst_inst, upd_same, Option.some.injEq] at hy
    subst hy
    exact hr
  · simp only [setInst_inst, upd_other _ _ _ _ hyx] at hy
    exact h y r hy

/-- A write keeping the bookkeeping and `waitingK`. -/
theorem setInst_keep (h : JSt T σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r' : InstRec C) (hl : r'.lb = r0.lb) (hw : r'.waitingK = r0.waitingK) :
    JSt T (σ.setInst x r') :=
  h.setInst x r' ⟨fun lb' e2 => (h x r0 hx).1 lb' (hl ▸ e2), fun h' => by
    rw [hw] at h' ⊢; exact (h x r0 hx).2 h'⟩

/-- A write changing the bookkeeping to one implied, keeping `waitingK`. -/
theorem setInst_lb (h : JSt T σ) {x : InstId} {r0 : InstRec C} {lb0 lb' : LbRec C}
    (hx : σ.inst x = some r0) (hl0 : r0.lb = some lb0) (r' : InstRec C) (hl : r'.lb = some lb')
    (hlb : JLb T x lb0 → JLb T x lb') (hw : r'.waitingK = r0.waitingK) : JSt T (σ.setInst x r') :=
  h.setInst x r' ⟨fun lb e => by rw [hl] at e; cases e; exact hlb ((h x r0 hx).1 lb0 hl0),
    fun h' => by rw [hw] at h' ⊢; exact (h x r0 hx).2 h'⟩

theorem getOrDefault (h : JSt T σ) (x : InstId) : JSt T (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst _ _ ⟨fun lb h' => by simp [newInstanceDefault] at h',
      fun hw => by simp [newInstanceDefault] at hw⟩

theorem modLb_at (h : JSt T σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (f : LbRec C → LbRec C)
    (hf : JLb T x (f lb)) : JSt T (model.modLb σ x f) := by
  rw [modLb_eq hr hl f]
  exact h.setInst_lb hr hl _ rfl (fun _ => hf) rfl

theorem modLb_frame (h : JSt T σ) (x : InstId) (f : LbRec C → LbRec C)
    (hf : ∀ lb, (f lb).inv = lb.inv ∧ (f lb).prepareReplies = lb.prepareReplies ∧
      (f lb).lastTriedBallot = lb.lastTriedBallot) : JSt T (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      obtain ⟨a, b, c⟩ := hf lb
      exact h.setInst_lb hr hlb _ rfl (fun hj => hj.frame a b c) rfl
    · exact h
  · exact h

theorem modLb_wfalse (h : JSt T σ) (x : InstId) :
    JSt T (model.modLb σ x (fun lb => { lb with waiting := false })) :=
  h.modLb_frame x _ (fun _ => ⟨rfl, rfl, rfl⟩)

end JSt

/-! ## Blocks -/

/-- Every acceptance among the outputs is justified (or at an initial ballot). -/
def JO (T : Sys C) (os : List (Out C)) : Prop :=
  ∀ x b w, Out.ev (.accepted x b w) ∈ os → AJ T x b w ∨ AJr T x b w ∨ b = x.q

/-- A block: given its events in `T`, its state is `JSt` and its acceptances are justified. -/
def JB (T : Sys C) (l : Nat) (p : RState C × List (Out C)) : Prop :=
  EO (fun e => (l, e) ∈ T.evs) p.2 → JSt T p.1 ∧ JO T p.2

section blocks
variable {T : Sys C} {l : Nat}

theorem JO.nil : JO T ([] : List (Out C)) := fun _ _ _ h => (nomatch h)
theorem JO.append {o1 o2 : List (Out C)} (h1 : JO T o1) (h2 : JO T o2) : JO T (o1 ++ o2) :=
  fun x b w h => (List.mem_append.mp h).elim (h1 x b w) (h2 x b w)
theorem jo_sendAll (to : List Nat) (m : Msg C) : JO T (sendAll to m) := by
  intro x b w h; obtain ⟨q, _, hq⟩ := mem_sendAll.mp h; cases hq
theorem jo_rep (ps : List (Proposal C)) : JO T (ps.map Out.repropose) := by
  intro x b w h; simp at h
theorem jo_ev {e : Ev C} (he : ∀ x b w, e ≠ .accepted x b w) : JO T [Out.ev e] := by
  intro x b w h
  simp only [List.mem_singleton, Out.ev.injEq] at h
  exact absurd h.symm (he x b w)
theorem jo_sends {α : Type} (L : List α) (f : α → Nat) (g : α → Msg C) :
    JO T (L.map (fun a => Out.send (f a) (g a))) := by
  intro x b w h; simp at h

theorem JB.nil {σ : RState C} (h : JSt T σ) : JB T l (σ, []) := fun _ => ⟨h, JO.nil⟩
theorem JB.mk {σ : RState C} {os : List (Out C)} (h : JSt T σ) (hw : JO T os) :
    JB T l (σ, os) := fun _ => ⟨h, hw⟩

/-- Sequencing, with the first block's `QSt` and `VSt` carried to the second. -/
theorem JB.seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : JB T l (σ1, o1))
    (hq : QB (recReply T) (fun e => (l, e) ∈ T.evs) (σ1, o1))
    (hv : VB (fun p e => (p, e) ∈ T.evs) l (σ1, o1))
    (h2 : QSt (recReply T) (fun e => (l, e) ∈ T.evs) σ1 → VSt (fun p e => (p, e) ∈ T.evs) l σ1 →
      JSt T σ1 → JB T l (σ2, o2)) : JB T l (σ2, o1 ++ o2) := by
  intro hE
  obtain ⟨j1, w1⟩ := h1 hE.left
  obtain ⟨j2, w2⟩ := h2 (hq hE.left).1 (hv hE.left).1 j1 hE.right
  exact ⟨j2, w1.append w2⟩

end blocks

/-! ## The building blocks -/

/-- `QSt` and `VSt` over the final system `T`, for replica `l`. -/
abbrev QS (T : Sys C) (l : Nat) (σ : RState C) : Prop :=
  QSt (recReply T) (fun e => (l, e) ∈ T.evs) σ
abbrev VS (T : Sys C) (l : Nat) (σ : RState C) : Prop := VSt (fun p e => (p, e) ∈ T.evs) l σ

section blocks2
variable {T : Sys C} {l : Nat}

theorem JB.app_out {σ : RState C} {os bc : List (Out C)} (h : JB T l (σ, os)) (hb : JO T bc) :
    JB T l (σ, os ++ bc) := fun hE => ⟨(h hE.left).1, (h hE.left).2.append hb⟩

theorem committedHere_j {τ : RState C} (hS : JSt T τ) (x : InstId) :
    JB T l (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact JB.nil hS
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact JB.mk (hS.setInst_lb hr hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl)) (by rfl)) (jo_rep ps)

theorem recoveryAccept_j {τ : RState C} (hS : JSt T τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool)
    (hJ : ∀ r lb, τ.inst x = some r → r.lb = some lb →
      AJr T x lb.lastTriedBallot ⟨cmds, seq, deps⟩ ∨ lb.lastTriedBallot = x.q) :
    JB T l (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      refine JB.mk (((hS.setInst_lb hr hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl)) (by rfl)).bumpCrt
        _ _).updateConflicts _ _ _) ?_
      intro x' b v h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · simp only [List.mem_singleton, Out.ev.injEq, Ev.accepted.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inr (hJ r lb hr hlb)
        · cases fv <;> simp at h
      · exact jo_sendAll _ _ x' b v h
    · exact JB.nil hS
  · exact JB.nil hS

theorem recoveryAcceptNop_j {τ : RState C} (hS : JSt T τ) (alive : Nat → Bool) (x : InstId)
    (hJ : ∀ r lb, τ.inst x = some r → r.lb = some lb →
      AJr T x lb.lastTriedBallot nopVal ∨ lb.lastTriedBallot = x.q) :
    JB T l (recoveryAcceptNop τ alive x) :=
  recoveryAccept_j hS alive x _ _ _ false hJ

theorem rc_tail_j {σ1 : RState C} (hS : JSt T σ1) (x : InstId) (alive : Nat → Bool) (e : Ev C)
    (he : ∀ y b v, e ≠ .accepted y b v) (lb : LbRec C) :
    JB T l ((committedHere σ1 x).1,
      [.ev e] ++ (committedHere σ1 x).2 ++ bcastCommitOf (committedHere σ1 x).1 alive x lb) := by
  intro hE
  have hc := committedHere_j (l := l) hS x (fun e he => hE e (List.mem_append_left _
    (List.mem_append_right _ he)))
  exact ⟨hc.1, JO.append (JO.append (jo_ev he) hc.2) (jo_sendAll _ _)⟩

theorem recoveryCommit_j {τ : RState C} (hS : JSt T τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    JB T l (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · rename_i r hr
    split
    · rename_i lb hlb
      dsimp only
      exact rc_tail_j (((hS.setInst_lb hr hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl)) (by rfl)).bumpCrt
        _ _).updateConflicts _ _ _) x alive _ (fun _ _ _ h => by cases h) _
    · exact JB.nil hS
  · exact JB.nil hS

theorem recoveryLB_j {τ τ' : RState C} (hS : JSt T τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : JSt T τ' := by
  rcases o with _ | lb
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact hS
    · rw [h]; exact hS.setInst_lb hr hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl)) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact hS

theorem eR_le_slow : eR ≤ (slowQuorum : Nat) := by
  unfold slowQuorum; ep_n; omega

theorem validateHere_j {τ : RState C} (hS : JSt T τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) : JSt T (validateHere τ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  exact (((hS.getOrDefault x).setInst_keep (Mono.getOrDefault_snd_eq τ x) _ (by rfl) (by rfl)).bumpCrt
    _ _).updateConflicts _ _ _

theorem wK_j {σ : RState C} (h : JSt T σ) (x : InstId) (k : Int)
    (hev : ∃ p, (p, Ev.waitingSent x k) ∈ T.evs) : JSt T (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · obtain ⟨p, hp⟩ := hev
      exact h.setInst x _ ⟨fun lb hl => (h x r hr).1 lb hl, fun _ => ⟨p, k, hp, Int.le_refl _⟩⟩
    · exact h
  · exact h

section laws
variable [LawfulEpCmd C]

/-- `endWait` at a waiting bookkeeping (l. 69-79). -/
theorem endWait_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (alive : Nat → Bool) (x : InstId)
    (hw : ∀ r lb, τ.inst x = some r → r.lb = some lb → lb.waiting = true)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : JB T l p := by
  unfold endWait at he
  split at he
  · cases he
  rename_i r hr
  split at he
  · cases he
  rename_i lb hlb
  have hG : G (recReply T) (fun e => (l, e) ∈ T.evs) x lb := (hQ x r lb hr hlb).2 (Or.inr (hw r lb hr hlb))
  have hq := rq_of_G hG
  obtain ⟨-, -, -, g4, -, -, ⟨ch, rest, a1, -, -, -, inv0, hval⟩, -⟩ := id hG
  have hJ := (hS x r hr).1 lb hlb
  dsimp only at he
  split at he
  · next e hfind =>
    have hmem : e ∈ lb.prepareReplies := List.mem_of_mem_drop (List.mem_of_find?_eq_some hfind)
    have hpe := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpe
    obtain ⟨e1, e2, e3⟩ := hJ.2 e hmem
    split at he
    · injection he with he; subst he; exact recoveryCommit_j hS alive x _ _ _
    · next hc =>
      split at he
      · next ha =>
        injection he with he; subst he
        refine recoveryAccept_j hS alive x _ _ _ _ (fun r' lb' hr' hl' => ?_)
        rw [hr] at hr'; cases hr'; rw [hlb] at hl'; cases hl'
        exact Or.inl (ajr_late hq g4.1 e1 e2 e3 (Nat.le_of_eq ha.symm))
      · next ha =>
        injection he with he; subst he
        refine recoveryAcceptNop_j hS alive x (fun r' lb' hr' hl' => ?_)
        rw [hr] at hr'; cases hr'; rw [hlb] at hl'; cases hl'
        refine Or.inl (ajr_56 hq g4.1 e1 e2 e3 ?_ ?_)
        · rcases hpe with h | h | h
          · exact absurd h hc
          · exact absurd h ha
          · exact h
        · simp only [stCOMMITTED, stACCEPTED, ge_iff_le, Nat.not_le] at hc ha ⊢; omega
  · split at he
    · next h70 =>
      injection he with he; subst he
      obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp h70
      rcases ho : τ.inst ⟨k.1, k.2.1⟩ with _ | o
      · simp [ho] at hk'
      · simp only [ho, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk'
        obtain ⟨⟨hs, hnn⟩, hxd⟩ := hk'
        have hcom : commitIssued T ⟨k.1, k.2.1⟩ o.vbal (valOf o) := Or.inr ⟨l, (hV _ o ho).2 hs⟩
        refine recoveryAcceptNop_j hS alive x (fun r' lb' hr' hl' => ?_)
        rw [hr] at hr'; cases hr'; rw [hlb] at hl'; cases hl'
        exact Or.inl (ajr_nf hq g4.1 g4.2 (nofast_70 hT a1 hval hJ.1 hk hcom hnn hxd))
    · split at he
      · injection he with he; subst he
        refine recoveryAccept_j hS alive x _ _ _ _ (fun r' lb' hr' hl' => ?_)
        rw [hr] at hr'; cases hr'; rw [hlb] at hl'; cases hl'
        exact Or.inl (ajr_head (lb := lb) hG)
      · split at he
        · next h74 =>
          injection he with he; subst he
          obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp h74
          rcases ho : τ.inst ⟨k.1, k.2.1⟩ with _ | o
          · simp [ho] at hk'
          · simp only [ho, decide_eq_true_eq] at hk'
            have hle := eR_le_slow
            obtain ⟨p, k', hp, hk2⟩ := (hS _ o ho).2 (by omega)
            refine recoveryAcceptNop_j hS alive x (fun r' lb' hr' hl' => ?_)
            rw [hr] at hr'; cases hr'; rw [hlb] at hl'; cases hl'
            exact Or.inl (ajr_nf hq g4.1 g4.2 (nofast_k hT a1 hval hJ.1 hk
              (fun _ => Or.inr ⟨p, k', hp, by omega⟩)))
        · cases he

theorem checkWaitingPass_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (alive : Nat → Bool) :
    JB T l ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool =>
      EO (fun e => (l, e) ∈ T.evs) acc.2.1 →
        QS T l acc.1 ∧ VS T l acc.1 ∧ JSt T acc.1 ∧ JO T acc.2.1)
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
    τ.waitingRecoveries (τ, [], [], false) (fun _ => ⟨hQ, hV, hS, JO.nil⟩) ?_
  · intro hE; obtain ⟨-, -, h3, h4⟩ := key hE; exact ⟨h3, h4⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · next lb0 hb =>
      split
      · exact hacc
      · next hwb =>
        rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          intro hE
          obtain ⟨h1, h2, h3, h4⟩ := hacc hE
          exact ⟨LbQ2.recoveryLB_q h1 hr, VisRA.recoveryLB_v h2 hr, recoveryLB_j h3 hr, h4⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            intro hE
            obtain ⟨h1, h2, h3, h4⟩ := hacc hE.left
            have hw : ∀ r lb, σ2.inst iid = some r → r.lb = some lb → lb.waiting = true := by
              intro r lb hr' hl'
              obtain ⟨r0, hr0, hl0⟩ := bind_lb_some hb
              rw [hr0] at hr'; cases hr'; rw [hl0] at hl'; cases hl'
              revert hwb; cases lb0.waiting <;> simp
            have hq := LbQ2.endWait_q h1 alive iid he hE.right
            have hv := VisRA.endWait_v h2 alive iid hw he hE.right
            have hj := endWait_j hT h1 h2 h3 alive iid hw he hE.right
            exact ⟨hq.1.modLb_wfalse iid, hv.1.modLb_flags iid, hj.1.modLb_wfalse iid,
              h4.append hj.2⟩

theorem checkWaitingN_j (hT : Reachable T) (alive : Nat → Bool) (k : Nat) {τ : RState C}
    (hQ : QS T l τ) (hV : VS T l τ) (hS : JSt T τ) : JB T l (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact JB.nil hS
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact JB.seq (checkWaitingPass_j hT hQ hV hS alive) (LbQ2.checkWaitingPass_q hQ alive)
        (VisRA.checkWaitingPass_v hV alive) (fun q v j => ih q v j)
    · have := checkWaitingPass_j (l := l) hT hQ hV hS alive
      simpa using this

theorem checkWaiting_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (alive : Nat → Bool) : JB T l (checkWaiting τ alive) :=
  checkWaitingN_j hT alive _ hQ hV hS

/-- A commit's write, `committedHere`, then `checkWaiting`. -/
theorem commit_tail_j (hT : Reachable T) {σf : RState C} (x : InstId) (alive : Nat → Bool)
    (pre : List (Out C)) (hpre : JO T pre) (hq : QS T l σf)
    (hv : EO (fun e => (l, e) ∈ T.evs) pre → VS T l σf) (hj : JSt T σf) :
    JB T l ((checkWaiting (committedHere σf x).1 alive).1,
      pre ++ (committedHere σf x).2 ++ (checkWaiting (committedHere σf x).1 alive).2) := by
  intro hE
  have hE1 := hE.left
  have hc_q := (LbQ2.committedHere_q hq x hE1.right).1
  have hc_v := (VisRA.committedHere_v (hv hE1.left) x hE1.right).1
  have hc_j := committedHere_j (l := l) hj x hE1.right
  have hw := checkWaiting_j hT hc_q hc_v hc_j.1 alive hE.right
  exact ⟨hw.1, JO.append (JO.append hpre hc_j.2) hw.2⟩

/-- The same, with a Commit broadcast before `checkWaiting` (`hAcceptReply`). -/
theorem commit_tail2_j (hT : Reachable T) {σf : RState C} (x : InstId) (alive : Nat → Bool)
    (pre : List (Out C)) (hpre : JO T pre) (lb : LbRec C) (hq : QS T l σf)
    (hv : EO (fun e => (l, e) ∈ T.evs) pre → VS T l σf) (hj : JSt T σf) :
    JB T l ((checkWaiting (committedHere σf x).1 alive).1,
      pre ++ (committedHere σf x).2 ++ bcastCommitOf (committedHere σf x).1 alive x lb ++
        (checkWaiting (committedHere σf x).1 alive).2) := by
  intro hE
  have hE1 := hE.left.left
  have hc_q := (LbQ2.committedHere_q hq x hE1.right).1
  have hc_v := (VisRA.committedHere_v (hv hE1.left) x hE1.right).1
  have hc_j := committedHere_j (l := l) hj x hE1.right
  have hw := checkWaiting_j hT hc_q hc_v hc_j.1 alive hE.right
  exact ⟨hw.1, JO.append (JO.append (JO.append hpre hc_j.2) (jo_sendAll _ _)) hw.2⟩

theorem addInv_mem {inv : List (Nat × Nat × Nat)} {k k0 : Nat × Nat × Nat}
    (h : k ∈ addInvalidating inv k0) : k ∈ inv ∨ k = k0 := by
  unfold addInvalidating at h
  split at h
  · obtain ⟨k', hk', rfl⟩ := List.mem_map.mp h
    split
    · exact Or.inr rfl
    · exact Or.inl hk'
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

theorem foldl_mem (ms : List (Nat × Nat × Nat)) {inv : List (Nat × Nat × Nat)}
    {k : Nat × Nat × Nat} (h : k ∈ ms.foldl addInvalidating inv) : k ∈ inv ∨ k ∈ ms := by
  induction ms generalizing inv with
  | nil => exact Or.inl h
  | cons a ms ih =>
    rcases ih h with h | h
    · rcases addInv_mem h with h | rfl
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The wait (l. 67-68). -/
theorem wait_tail_j (hT : Reachable T) {σ : RState C} (alive : Nat → Bool) (x : InstId) (k : Int)
    (ws : List (Out C)) (L : List InstId) (hws : JO T ws)
    (hQ : (l, Ev.waitingSent x k) ∈ T.evs → QS T l σ) (hV : VS T l σ) (h : JSt T σ) :
    JB T l ((checkWaiting { wK σ x k with waitingRecoveries := L } alive).1,
      [.ev (.waitingSent x k)] ++ ws ++
        (checkWaiting { wK σ x k with waitingRecoveries := L } alive).2) := by
  intro hE
  have hev : (l, Ev.waitingSent x k) ∈ T.evs :=
    hE _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have hc := checkWaiting_j hT ((LbQ2.wK_q (hQ hev) x k).waitingRecoveries L)
    ((VisRA.wK_v hV x k).waitingRecoveries L) ((wK_j h x k ⟨l, hev⟩).waitingRecoveries L) alive
    hE.right
  exact ⟨hc.1, JO.append (JO.append (jo_ev (fun _ _ _ h => by cases h)) hws) hc.2⟩

theorem hValidateOK_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (alive : Nat → Bool) (m : ValidateOK)
    (hP : ∃ c s d, (m.acceptorId, Ev.validated m.x m.ballot c s d m.inv) ∈ T.evs) :
    JB T l (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have q0 := hQ.bumpRecv m.ballot
  have v0 := hV.bumpRecv m.ballot
  have j0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact JB.nil (recoveryLB_j j0 hr)
  · obtain ⟨he, r, hrr, hlb, hb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    split
    · exact JB.nil j0
    next hv =>
    have hval : lb.validating = true := by simpa using hv
    have hQl := q0 m.x r lb hrr hlb
    have hpf : lb.preparing = false := by
      cases hp : lb.preparing
      · rfl
      · have := (hQl.1 hp).1; rw [hval] at this; cases this
    have hG := hQl.2 (Or.inl hval)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := id hG
    obtain ⟨u, f, w⟩ := (v0 m.x r hrr).1 lb hlb
    obtain ⟨q1, nd, hβ, hvv⟩ := f (Or.inl hval)
    have hJl := (j0 m.x r hrr).1 lb hlb
    split
    · exact JB.nil j0
    next hq =>
    have hin : inQuorum lb m.acceptorId = true := by
      revert hq; cases inQuorum lb m.acceptorId <;> simp
    have hnc : m.acceptorId ∉ lb.validateOKs := by
      intro hmem
      apply hq
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      exact Or.inr (List.elem_eq_true_of_mem hmem)
    have hnd : (lb.validateOKs ++ [m.acceptorId]).Nodup :=
      List.nodup_append.mpr ⟨g8, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
        fun a ha b hb hab => by
          simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnc ha⟩
    have hG1 : G (recReply T) (fun e => (l, e) ∈ T.evs) m.x { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv } := by
      refine ⟨g1, g2, g3, g4, g5, g6, g7, hnd, ?_, fun hw => ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact g9 a ha
        · simp only [List.mem_singleton] at ha; subst ha; exact inQuorum_mem hin
      · obtain ⟨a, b⟩ := g10 hw
        refine ⟨?_, b⟩
        simp only [List.length_append]; omega
    have hV1 : VLb (fun p e => (p, e) ∈ T.evs) l m.x { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv } := by
      refine ⟨fun p hp => ?_, fun _ => ⟨q1, hnd, hβ, hvv⟩, fun hw => ?_⟩
      · rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨c, s, d, inv, a, b⟩ := u p hp
          exact ⟨c, s, d, inv, a, fun k hk => VisRA.foldl_old _ (b k hk)⟩
        · simp only [List.mem_singleton] at hp; subst hp
          obtain ⟨c, s, d, a⟩ := hP
          refine ⟨c, s, d, m.inv, ?_, fun k hk => VisRA.foldl_new _ _ hk⟩
          simp only; rw [hb]; exact a
      · have := w hw; simp only [List.length_append]; omega
    have hJ1 : JLb T m.x { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv } := by
      refine ⟨fun k hk => ?_, hJl.2⟩
      rcases foldl_mem _ hk with hk | hk
      · exact hJl.1 k hk
      · obtain ⟨c, s, d, hev⟩ := hP
        exact ⟨m.acceptorId, m.ballot, c, s, d, m.inv, hev, hk⟩
    have jm := j0.modLb_at hrr hlb (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv }) hJ1
    split
    · exact JB.nil jm
    next hlen =>
    have hlen' : lb.qSize ≤ (lb.validateOKs ++ [m.acceptorId]).length := by
      omega
    have jm2 := jm.modLb_frame m.x (fun lb => { lb with validating := false })
      (fun _ => ⟨rfl, rfl, rfl⟩)
    split
    · refine recoveryAccept_j jm2 alive m.x _ _ _ _ (fun r' lb' hr' hl' => ?_)
      rw [modLb_modLb hrr hlb] at hr'
      simp only [setInst_inst, upd_same, Option.some.injEq] at hr'
      subst hr'
      simp only [Option.some.injEq] at hl'
      subst hl'
      exact Or.inl (ajr_head (lb := lb) hG)
    split
    · next hc =>
      refine recoveryAcceptNop_j jm2 alive m.x (fun r' lb' hr' hl' => ?_)
      rw [modLb_modLb hrr hlb] at hr'
      simp only [setInst_inst, upd_same, Option.some.injEq] at hr'
      subst hr'
      simp only [Option.some.injEq] at hl'
      subst hl'
      refine Or.inl (ajr_nf (rq_of_G (lb := lb) hG) g4.1 g4.2 ?_)
      obtain ⟨ch, rest, a1, -, -, -, inv0, hval0⟩ := g7
      rcases hc with hc | ⟨hrm, hco⟩
      · obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp hc
        simp only [decide_eq_true_eq] at hk'
        exact nofast_k hT a1 hval0 hJ1.1 hk (fun h => absurd hk' (Nat.not_le.mpr h))
      · obtain ⟨k, hk, hk'⟩ := List.any_eq_true.mp hco
        simp only [Bool.not_eq_true'] at hk'
        have hk2 : inQuorum lb k.1 = false := hk'
        refine nofast_k hT a1 hval0 hJ1.1 hk (fun _ => Or.inl ⟨not_inQuorum (lb := lb) (q := k.1)
          (by rw [hk2]; simp), ?_⟩)
        have hrm' : lb.rmax = lb.qSize - eR := hrm
        rw [qOf_len hG, ← g5]; omega
    refine wait_tail_j hT alive m.x _ _ _ (fun _ _ _ h => by simp at h) (fun hEw => ?_) ?_ ?_
    · refine q0.modLb3 hrr hlb _ _ _ ⟨fun hp => (by simp only at hp; rw [hpf] at hp; cases hp),
        fun _ => ?_⟩
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := hG1
      exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, fun _ => ⟨Nat.le_of_not_lt hlen, hEw⟩⟩
    · exact v0.modLb3 hrr hlb _ _ _ ⟨hV1.1, fun _ => ⟨q1, hnd, hβ, hvv⟩, fun _ => hlen'⟩
    · exact jm2.modLb_frame m.x _ (fun _ => ⟨rfl, rfl, rfl⟩)

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_j (hT : Reachable T) {σa : RState C} (alive : Nat → Bool) (x : InstId) (b : Int)
    (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C)) (hs : JO T sends)
    (hid : σa.id = l) (hu : ∀ r, σa.inst x = some r → r.status < stCOMMITTED)
    (hQ : (l, Ev.validated x b cmd seq deps (invalidating σa x cmd deps)) ∈ T.evs → QS T l σa)
    (hV : (l, Ev.validated x b cmd seq deps (invalidating σa x cmd deps)) ∈ T.evs → VS T l σa)
    (hS : JSt T σa) :
    JB T l
      ((hValidateOK (validateHere σa x b cmd seq deps).1 alive
        (validateHere σa x b cmd seq deps).2.1).1,
      (validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) := by
  intro hE
  have hv : (l, Ev.validated x b cmd seq deps (invalidating σa x cmd deps)) ∈ T.evs :=
    hE _ (List.mem_append_left _ (List.mem_append_left _ (by unfold validateHere; simp)))
  have h1q := LbQ2.validateHere_q (hQ hv) x b cmd seq deps
  have h1v := VisRA.validateHere_v (hV hv) x b cmd seq deps hu
  have h1j := validateHere_j hS x b cmd seq deps
  have hown : (validateHere σa x b cmd seq deps).2.1 = ⟨l, x, b, invalidating σa x cmd deps⟩ := by
    unfold validateHere; simp [getOrDefault_id, hid]
  have h2 := hValidateOK_j hT h1q h1v h1j alive (validateHere σa x b cmd seq deps).2.1
    (by rw [hown]; exact ⟨cmd, seq, deps, hv⟩) hE.right
  refine ⟨h2.1, JO.append (JO.append ?_ hs) h2.2⟩
  intro y b' v h
  unfold validateHere at h
  simp at h

theorem recoverFromQuorum_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (hid : τ.id = l) {x : InstId} (hP : Pre (recReply T) x τ)
    (hpre : ∀ r lb, τ.inst x = some r → r.lb = some lb →
      slowQuorum ≤ lb.qSize ∧ lb.lastTriedBallot ≠ (x.q : Int) ∧ lb.waiting = false ∧
        r.status < stCOMMITTED)
    (alive : Nat → Bool) : JB T l (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact JB.nil hS
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP r lb0 hr hrl
  obtain ⟨u1, u2, u3, u4⟩ := hpre r lb0 hr hrl
  have hql : (qOf lb0).length = lb0.qSize := by unfold qOf; rw [List.length_take]; omega
  have hq : recQuorum T (qOf lb0) x lb0.lastTriedBallot := ⟨by rw [hql, p4], p6.1, p6.2⟩
  have fix : ∀ (w : Val C), AJr T x lb0.lastTriedBallot w → ∀ r' lb', τ.inst x = some r' →
      r'.lb = some lb' → AJr T x lb'.lastTriedBallot w ∨ lb'.lastTriedBallot = x.q := by
    intro w h r' lb' hr' hl'
    rw [hr] at hr'; cases hr'; rw [hrl] at hl'; cases hl'; exact Or.inl h
  dsimp only
  split
  · exact recoveryCommit_j hS alive x _ _ _
  next h1 =>
  split
  · next e he =>
    have hme := List.mem_of_find?_eq_some he
    have hpe := List.find?_some he
    rw [List.mem_filter] at hme
    simp only [decide_eq_true_eq] at hpe hme
    exact recoveryAccept_j hS alive x _ _ _ _ (fix _ (ajr_cD hq hme.1 (Nat.le_of_eq hpe.symm) hme.2))
  next h2 =>
  split
  · next h3 =>
    obtain ⟨m, hm, hmq⟩ := List.mem_map.mp (inQuorum_mem h3)
    have hd := dam_false h1 h2
    exact recoveryAcceptNop_j hS alive x (fix _ (ajr_56 hq hd (p6.2 m hm).1 (p6.2 m hm).2.1
      (p6.2 m hm).2.2 hmq (q_undec hT (fun m hm => (p6.2 m hm).1) hd m hm)))
  next h3 =>
  split
  · next hnone =>
    have h0 : rset (qOf lb0) = [] := List.head?_eq_none_iff.mp hnone
    refine recoveryAcceptNop_j hS alive x (fix _ (ajr_u2 hq (dam_false h1 h2) (not_inQuorum h3) ?_))
    rw [h0, List.length_nil, hq.1]; unfold slowQuorum; ep_n; omega
  next ch hch =>
  split
  · next h5 =>
    exact recoveryAcceptNop_j hS alive x (fix _ (ajr_u2 hq (dam_false h1 h2) (not_inQuorum h3)
      (by rw [hql]; exact h5)))
  next h5 =>
  refine rfq_tail_j hT alive x _ _ _ _ _ (fun _ _ _ h => by simp at h)
    (by rw [modLb_eq hr hrl]; simp [hid]) (fun r' hr' => ?_) (fun hv => ?_) (fun hv => ?_) ?_
  · rw [modLb_eq hr hrl] at hr'
    simp only [setInst_inst, upd_same, Option.some.injEq] at hr'
    subst hr'; exact u4
  · exact hQ.modLb_at hr hrl _ (LbQ2.qlb_new p1 p3 p4 p5 p6 (dam_false h1 h2) (not_inQuorum h3)
      hch h5 ⟨_, hv⟩)
  · exact hV.modLb_at hr hrl _ ⟨fun p hp => (by cases hp), fun _ => ⟨u1, List.nodup_nil, u2, _, hv⟩,
      fun hw => (by simp only at hw; rw [u3] at hw; cases hw)⟩
  · exact hS.modLb_at hr hrl _ ⟨fun k hk => (by cases hk), ((hS x r hr).1 lb0 hrl).2⟩

theorem hPrepareReply_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (hid : τ.id = l) (alive : Nat → Bool) (m : PrepareReply C)
    (hpr : LbQ2.PRok (recReply T) τ m) : JB T l (hPrepareReply τ alive m) := by
  obtain ⟨hm, h2, hrep⟩ := hpr
  unfold hPrepareReply
  dsimp only
  have q0 := hQ.bumpRecv m.ballot
  have v0 := hV.bumpRecv m.ballot
  have j0 := hS.bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact JB.nil (recoveryLB_j j0 hr)
  · obtain ⟨he, r, hrr, hlb, hb, hni, -, hst⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hQl := q0 m.x r lb hrr hlb
    have hv0 := (v0 m.x r hrr).1 lb hlb
    have hJl := (j0 m.x r hrr).1 lb hlb
    have hrr' : τ.inst m.x = some r := by simpa using hrr
    obtain ⟨hnd, hpr⟩ := hrep r lb hrr' hlb
    have japp : JLb T m.x { lb with prepareReplies := lb.prepareReplies ++ [m] } := by
      refine ⟨hJl.1, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hJl.2 e he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨hm, rfl, hb.symm⟩
    have vapp : VLb (fun p e => (p, e) ∈ T.evs) l m.x
        { lb with prepareReplies := lb.prepareReplies ++ [m] } :=
      hv0.frame rfl rfl rfl rfl rfl rfl rfl id id
    split
    · exact JB.nil j0
    split
    · exact JB.nil j0
    next hany =>
    have happ : lb.preparing = false →
        QLb (recReply T) (fun e => (l, e) ∈ T.evs) m.x
          { lb with prepareReplies := lb.prepareReplies ++ [m] } := by
      intro hpf
      refine ⟨fun h => (by simp only at h; rw [hpf] at h; cases h), fun hf => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hQl.2 hf
      have hq : qOf { lb with prepareReplies := lb.prepareReplies ++ [m] } = qOf lb := by
        unfold qOf; exact List.take_append_of_le_length g2
      refine ⟨g1, ?_, by rw [hq]; exact g3, by rw [hq]; exact g4, by rw [hq]; exact g5, g6,
        by rw [hq]; exact g7, g8, by rw [hq]; exact g9, g10⟩
      simp only [List.length_append]; omega
    split
    · next hw =>
      have hpf : lb.preparing = false := by
        cases hp : lb.preparing
        · rfl
        · have := (hQl.1 hp).2.1; rw [hw] at this; cases this
      exact checkWaiting_j hT (q0.modLb_at hrr hlb _ (happ hpf)) (v0.modLb_at hrr hlb _ vapp)
        (j0.modLb_at hrr hlb _ japp) alive
    split
    · exact JB.nil (j0.modLb_at hrr hlb _ japp)
    next hc =>
    have hp : lb.preparing = true := by
      revert hc; cases lb.preparing <;> simp
    have hlen : ¬ (lb.prepareReplies ++ [m]).length < slowQuorum := by
      intro h; apply hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]; exact Or.inr h
    obtain ⟨hv, hw, hl⟩ := hQl.1 hp
    have hL : (lb.prepareReplies ++ [m]).length = slowQuorum := by
      simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
    have hnew : m.acceptorId ∉ lb.prepareReplies.map (·.acceptorId) := by
      intro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      exact hany (List.any_eq_true.mpr ⟨e, he, by simp [heq]⟩)
    have hβ : lb.lastTriedBallot ≠ (m.x.q : Int) := by
      intro h
      have : m.ballot ≠ (m.x.q : Int) := by simpa [isInitialBallot] using hni
      exact this (hb ▸ h)
    rw [modLb_modLb hrr hlb]
    refine JB.seq (recoverFromQuorum_j hT ?q1 ?v1 ?j1 ?hid1 ?pre1 ?hpre1 alive)
      (LbQ2.recoverFromQuorum_q ?q1 ?pre1 alive) (VisRA.recoverFromQuorum_v ?v1 ?hid1 ?hpre1 alive)
      (fun q v j => checkWaiting_j hT q v j alive)
    case q1 =>
      exact q0.setInst_off _ _ (fun lb' h' => by
        simp only [Option.some.injEq] at h'; subst h'; exact ⟨rfl, hv, hw⟩)
    case pre1 =>
      intro r1 lb1 h1 h1l
      simp only [setInst_inst, upd_same, Option.some.injEq] at h1
      subst h1
      simp only [Option.some.injEq] at h1l
      subst h1l
      refine ⟨rfl, hv, hw, hL, Nat.le_refl _, ?_⟩
      have hq : qOf { { lb with prepareReplies := lb.prepareReplies ++ [m] } with preparing := false, qSize := (lb.prepareReplies ++ [m]).length } = lb.prepareReplies ++ [m] := by
        unfold qOf; exact List.take_length
      rw [hq]
      refine ⟨?_, fun e he => ?_⟩
      · rw [List.map_append]
        exact List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun a ha b hb hab => by
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb; subst hab
            exact hnew ha⟩
      · rcases List.mem_append.mp he with he | he
        · exact hpr e he
        · simp only [List.mem_singleton] at he; subst he; exact ⟨hm, rfl, hb.symm⟩
    case v1 =>
      refine v0.setInst_lb hrr hlb _ rfl (fun _ => ?_) rfl rfl rfl
      refine ⟨hv0.1, fun hf => ?_, fun hw' => ?_⟩
      · obtain ⟨-, b, c, d⟩ := hv0.2.1 hf; exact ⟨Nat.le_of_eq hL.symm, b, c, d⟩
      · simp only at hw'; rw [hw] at hw'; cases hw'
    case hid1 => simp [hid]
    case hpre1 =>
      intro r1 lb1 h1 h1l
      simp only [setInst_inst, upd_same, Option.some.injEq] at h1
      subst h1
      simp only [Option.some.injEq] at h1l
      subst h1l
      exact ⟨Nat.le_of_eq hL.symm, hβ, hw, hst⟩
    case j1 =>
      exact j0.setInst_lb hrr hlb _ (by rfl) (fun _ => japp.frame (by rfl) (by rfl) (by rfl))
        (by rfl)

end laws

theorem hRecover_j {τ : RState C} (hS : JSt T τ) (alive : Nat → Bool) (x : InstId) :
    JB T l (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), JSt T τ0 →
      τ0.inst x = some r0 →
      JB T l (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0 hr0
    split
    · exact JB.nil h0
    · split
      · exact JB.nil h0
      · intro hE
        have hsr := hE _ (List.mem_append_left _ (List.mem_singleton_self _))
        refine ⟨h0.setInst _ _ ⟨fun lb' h' => ?_, fun hw => (h0 x r0 hr0).2 hw⟩,
          JO.append (jo_ev (fun _ _ _ h => by cases h)) (jo_sendAll _ _)⟩
        simp only [Option.some.injEq] at h'; subst h'
        refine ⟨fun k hk => (by cases hk), fun e he => ?_⟩
        simp only [List.mem_singleton] at he; subst he
        exact ⟨Or.inr ⟨l, hsr⟩, rfl, rfl⟩
  rcases hh : τ.inst x with _ | r0
  · exact key _ newInstanceDefault false
      (hS.setInst _ _ ⟨fun lb h' => by simp [newInstanceDefault] at h',
        fun hw => by simp [newInstanceDefault] at hw⟩) (by simp)
  · exact key _ _ _ hS hh

theorem startPhase1_j {σ : RState C} (h : JSt T σ) (alive : Nat → Bool) (cmds : List C)
    (x : InstId) (props : List (Proposal C)) : JB T l (startPhase1 σ alive cmds x props) := by
  unfold startPhase1
  dsimp only
  exact JB.mk ((h.setInst _ _ ⟨fun lb' h' => (by
    simp only [Option.some.injEq] at h'; subst h'; exact jlb_nil rfl rfl),
    fun hw => (by simp at hw)⟩).updateConflicts _ _ _)
    (JO.append (jo_ev (fun _ _ _ h => by cases h)) (jo_sendAll _ _))

theorem hPropose_j {τ : RState C} (hS : JSt T τ) (alive : Nat → Bool)
    (props : List (Proposal C)) : JB T l (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact JB.nil hS
  · exact startPhase1_j (hS.crtSet _) alive _ _ _

section laws2
variable [LawfulEpCmd C]

theorem hPreAcceptReply_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (hfl : One.Fl τ) (alive : Nat → Bool) (m : PreAcceptReply) :
    JB T l (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact JB.nil hS
  · rename_i r hr
    split
    · exact JB.nil hS
    · rename_i lb hlb
      have q0 := hQ.bumpRecv m.ballot
      have v0 := hV.bumpRecv m.ballot
      have j0 := hS.bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by rw [bumpRecv_inst]; exact hr
      have hJl := (hS m.x r hr).1 lb hlb
      dsimp only
      split
      · exact JB.nil j0
      split
      · exact JB.nil j0
      next hg2 =>
      have hβ : lb.lastTriedBallot = (m.x.q : Int) := by simpa [isInitialBallot] using hg2
      obtain ⟨u0, f0, -⟩ := (hV m.x r hr).1 lb hlb
      have hoffv : lb.validating = false ∧ lb.waiting = false := by
        refine ⟨?_, ?_⟩
        · cases hv : lb.validating
          · rfl
          · exact absurd hβ (f0 (Or.inl hv)).2.2.1
        · cases hw : lb.waiting
          · rfl
          · exact absurd hβ (f0 (Or.inr hw)).2.2.1
      have hvl : ∀ lb' : LbRec C, lb'.validateOKs = lb.validateOKs → lb'.inv = lb.inv →
          lb'.lastTriedBallot = lb.lastTriedBallot → lb'.validating = lb.validating →
          lb'.waiting = lb.waiting → VLb (fun p e => (p, e) ∈ T.evs) l m.x lb' := by
        intro lb' a b c d e
        exact (show VLb (fun p e => (p, e) ∈ T.evs) l m.x lb from
          ⟨u0, f0, fun h => by rw [hoffv.2] at h; cases h⟩).off a b c
          (by rw [d]; exact hoffv.1) (by rw [e]; exact hoffv.2)
      split
      · exact JB.nil j0
      split
      · exact JB.nil j0
      split
      · exact JB.nil j0
      rename_i hg5
      have hoff := LbQ2.off_of_fl hfl hr hlb (fun h => hg5 (by rw [h]; decide))
      split
      · refine JB.app_out (commit_tail_j hT m.x alive _ (fun _ _ _ h => by simp at h)
          (q0.setInst_off m.x _ (fun lb' h' => ?pafoff))
          (fun hE => v0.setInst m.x _ ⟨fun lb' h' => ?pafoffv, fun _ => by
            exact hE _ (List.mem_cons_self ..)⟩)
          (j0.setInst_lb hr' hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl))
            (by rfl))) (jo_sendAll _ _)
        case pafoff => simp only [Option.some.injEq] at h'; subst h'; exact hoff
        case pafoffv =>
          simp only [Option.some.injEq] at h'; subst h'; exact hvl _ rfl rfl rfl rfl rfl
      split
      · refine JB.mk (j0.setInst_lb hr' hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl))
          (by rfl)) ?_
        intro x' b w h
        rcases List.mem_append.mp h with h | h
        · simp only [List.mem_singleton, Out.ev.injEq, Ev.accepted.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact Or.inr (Or.inr hβ)
        · exact jo_sendAll _ _ x' b w h
      · exact JB.nil (j0.setInst_lb hr' hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl))
          (by rfl))

theorem hAcceptReply_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ)
    (hS : JSt T τ) (hfl : One.Fl τ) (alive : Nat → Bool) (m : AcceptReply) :
    JB T l (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact JB.nil hS
  · rename_i r hr
    split
    · exact JB.nil hS
    · rename_i lb hlb
      have q0 := hQ.bumpRecv m.ballot
      have v0 := hV.bumpRecv m.ballot
      have j0 := hS.bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by rw [bumpRecv_inst]; exact hr
      have hv0 := (hV m.x r hr).1 lb hlb
      dsimp only
      split
      · exact JB.nil j0
      rename_i hg
      have hst : lb.status = stACCEPTED := by
        revert hg; unfold stACCEPTED stCOMMITTED; intro hg; omega
      have hoff := LbQ2.off_of_fl hfl hr hlb (by rw [hst]; decide)
      split
      · exact JB.nil j0
      split
      · exact JB.nil j0
      split
      · refine commit_tail2_j hT m.x alive _ (jo_ev (fun _ _ _ h => by cases h)) _
          (q0.setInst_off m.x _ (fun lb' h' => ?arfoff))
          (fun hE => v0.setInst m.x _ ⟨fun lb' h' => ?arfoffv, fun _ => by
            exact hE _ (List.mem_singleton_self _)⟩)
          (j0.setInst_lb hr' hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl))
            (by rfl))
        case arfoff => simp only [Option.some.injEq] at h'; subst h'; exact hoff
        case arfoffv =>
          simp only [Option.some.injEq] at h'; subst h'
          exact hv0.frame rfl rfl rfl rfl rfl rfl rfl id id
      · exact JB.nil (j0.setInst_lb hr' hlb _ (by rfl) (fun hj => hj.frame (by rfl) (by rfl) (by rfl))
          (by rfl))

theorem hMsg_j (hT : Reachable T) {τ : RState C} (hQ : QS T l τ) (hV : VS T l τ) (hS : JSt T τ)
    (hid : τ.id = l) (hfl : One.Fl τ) (alive : Nat → Bool) (m : Msg C)
    (hP : ∀ vm, m = .validateOK vm →
      ∃ c s d, (vm.acceptorId, Ev.validated vm.x vm.ballot c s d vm.inv) ∈ T.evs)
    (hpr : ∀ p, m = .prepareReply p → LbQ2.PRok (recReply T) τ p)
    (hacc : ∀ am, m = .accept am → AJ T am.x am.ballot ⟨am.command, am.seq, am.deps⟩)
    (hwt : ∀ wm, m = .waiting wm → ∃ p, (p, Ev.waitingSent wm.x wm.k) ∈ T.evs) :
    JB T l (hMsg τ alive m) := by
  cases m with
  | prepareReply p => exact hPrepareReply_j hT hQ hV hS hid alive p (hpr p rfl)
  | preAcceptReply a => exact hPreAcceptReply_j hT hQ hV hS hfl alive a
  | acceptReply a => exact hAcceptReply_j hT hQ hV hS hfl alive a
  | validateOK a => exact hValidateOK_j hT hQ hV hS alive a (hP a rfl)
  | prepare m =>
    unfold hMsg hPrepare; dsimp only; split
    · exact JB.nil (hS.bumpRecv _ |>.getOrDefault _)
    · refine JB.mk ((hS.bumpRecv _ |>.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _)
        _ (by rfl) (by rfl)) ?_
      intro _ _ _ h; simp at h
  | preAccept m =>
    unfold hMsg hPreAccept; dsimp only; split
    · exact JB.nil ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · refine JB.mk ((((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _).setInst_keep
        (Mono.getOrDefault_snd_eq _ _) _ (by rfl) (by rfl)).updateConflicts _ _ _) ?_
      intro _ _ _ h; simp at h
  | accept m =>
    unfold hMsg hAccept; dsimp only; split
    · exact JB.nil ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _)
    · split
      · refine JB.mk ((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _) ?_
        intro _ _ _ h; simp at h
      · refine JB.mk (((hS.bumpRecv _ |>.bumpCrt _ _).getOrDefault _ |>.setInst_keep
          (Mono.getOrDefault_snd_eq _ _) _ (by rfl) (by rfl)).updateConflicts _ _ _) ?_
        intro x' b w h
        rcases List.mem_append.mp h with h | h
        · simp only [List.mem_singleton, Out.ev.injEq, Ev.accepted.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inl (hacc m rfl)
        · simp at h
  | commit m =>
    unfold hMsg hCommit; dsimp only; split
    · exact JB.nil ((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
    · split
      · exact JB.nil ((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _)
      · refine commit_tail_j hT _ alive _ (jo_ev (fun _ _ _ h => by cases h)) ?cq (fun hE => ?cv) ?cj
        case cq =>
          exact ((hQ.bumpCrt _ _ |>.bumpRecv _).getOrDefault _ |>.setInst_keep
            (Mono.getOrDefault_snd_eq _ _) _ (by rfl)).updateConflicts _ _ _
        case cv =>
          exact ((hV.bumpCrt _ _ |>.bumpRecv _).getOrDefault _ |>.setInst_keep
            (Mono.getOrDefault_snd_eq _ _) _ (by rfl)
              (fun _ => by exact hE _ (List.mem_singleton_self _))).updateConflicts _ _ _
        case cj =>
          exact ((hS.bumpCrt _ _ |>.bumpRecv _).getOrDefault _ |>.setInst_keep
            (Mono.getOrDefault_snd_eq _ _) _ (by rfl) (by rfl)).updateConflicts _ _ _
  | validate m =>
    unfold hMsg hValidate; dsimp only; split
    · exact JB.nil (hS.bumpRecv _ |>.getOrDefault _)
    · refine JB.mk (validateHere_j (hS.bumpRecv _ |>.getOrDefault _) m.x m.ballot m.command m.seq
        m.deps) ?_
      intro _ _ _ h; unfold validateHere at h; simp at h
  | waiting w =>
    unfold hMsg hWaiting; dsimp only; split
    · exact JB.nil hS
    · refine checkWaiting_j hT ?_ ?_ ?_ alive
      · split
        · exact (hQ.getOrDefault _).setInst_keep (Mono.getOrDefault_snd_eq _ _) _ rfl
        · exact hQ.getOrDefault _
      · split
        · exact (hV.getOrDefault _).setInst_same (Mono.getOrDefault_snd_eq _ _) _ rfl rfl rfl rfl
        · exact hV.getOrDefault _
      · split
        · obtain ⟨p, hp⟩ := hwt w rfl
          exact (hS.getOrDefault _).setInst w.x _
            ⟨fun lb hl => ((hS.getOrDefault w.x) w.x _ (Mono.getOrDefault_snd_eq _ _)).1 lb hl,
              fun _ => ⟨p, w.k, hp, Int.le_refl _⟩⟩
        · exact hS.getOrDefault _

end laws2

end blocks2

/-! ## The system invariant -/

/-- **`JustInv` with its state part**: every replica's records are `JSt`, and every acceptance is
justified. -/
def JInv (S : Sys C) : Prop :=
  (∀ l, JSt S (S.rs l)) ∧ ∀ p x b w, (p, Ev.accepted x b w) ∈ S.evs → AJ S x b w

theorem JInv.apply [LawfulEpCmd C] {S S1 : Sys C} (hI : JInv S) (hevs : S1.evs = S.evs)
    (hsent : S1.sent = S.sent) (hrs : S1.rs = S.rs) (i : Nat) (σ : RState C) (os : List (Out C))
    (hR' : Reachable (S1.apply i σ os))
    (hk : JSt (S1.apply i σ os) (S.rs i) → JB (S1.apply i σ os) i (σ, os)) :
    JInv (S1.apply i σ os) := by
  have he : ∀ a ∈ S.evs, a ∈ (S1.apply i σ os).evs := by
    intro a ha; rw [Sys.apply_evs, hevs]; exact List.mem_append_left _ ha
  have hs : ∀ a ∈ S.sent, a ∈ (S1.apply i σ os).sent := by
    intro a ha; rw [Sys.apply_sent, hsent]; exact List.mem_append_left _ ha
  have hEO : EO (fun e => (i, e) ∈ (S1.apply i σ os).evs) os :=
    fun e h => mem_apply_evs.mpr (Or.inr ⟨rfl, h⟩)
  obtain ⟨hst, hjo⟩ := hk ((hI.1 i).mono he hs) hEO
  refine ⟨fun l => ?_, fun p x b w h => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]
    split
    · rename_i hli; subst hli; exact hst
    · rw [hrs]; exact (hI.1 l).mono he hs
  · rcases mem_apply_evs' hevs h with h0 | ⟨-, ho⟩
    · exact aj_mono he hs (hI.2 p x b w h0)
    · exact aj_of hR' h (hjo x b w ho)

theorem jInv_step [LawfulEpCmd C] {S S' : Sys C} (hR : Reachable S) (hI : JInv S)
    (hs : Step S S') : JInv S' := by
  have hR' : Reachable S' := by
    obtain ⟨t, hr⟩ := hR
    exact ⟨t, Reach.step _ _ _ hr hs⟩
  have hQI := LbQ2.qInv_reachable S hR
  have hRA := VisRA.raInv_reachable S hR
  have hO := oneInv_reachable S hR
  have hid := (namesInv_reachable S hR).id
  have hGr := hs.grows
  have he : ∀ a ∈ S.evs, a ∈ S'.evs := fun a h => hGr.evs.subset h
  have hsn : ∀ a ∈ S.sent, a ∈ S'.sent := fun a h => hGr.sent.subset h
  have hq : ∀ l, QS S' l (S.rs l) := fun l =>
    (hQI.1 l).mono (fun m h => rr_mono he hsn h) (fun e h => he _ h)
  have hv : ∀ l, VS S' l (S.rs l) := fun l => (hRA.1 l).mono (fun p e h => he _ h)
  cases hs with
  | propose i alive props _ _ _ =>
    exact hI.apply rfl rfl rfl i _ _ hR' (fun hJ => hPropose_j hJ alive props)
  | deliver fr to alive m rest hto hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m hnet.mem
    refine JInv.apply (S1 := { S with net := upd S.net fr (upd (S.net fr) to rest) }) hI rfl rfl rfl
      to _ _ hR' (fun hJ => hMsg_j hR' (hq to) (hv to) hJ (hid to) (hO.st to).1 alive m
        (fun vm hvm => ?_) (fun p hp => ?_) (fun am ham => ?_) (fun wm hwm => ?_))
    · subst hvm
      obtain ⟨c, s, d, h⟩ := vpInv_reachable S hR fr to vm hmem
      exact ⟨c, s, d, he _ h⟩
    · subst hp
      refine ⟨Or.inl ⟨fr, to, hsn _ hmem⟩, ?_, fun r lb hr hl => ?_⟩
      · have h1 := (no_self_sends S hR fr to _ hmem).1
        have h2 := (LbQ.lowInv_reachable S hR).2 fr to _ hmem
        unfold slowQuorum; ep_n; omega
      · obtain ⟨a, b, -, -⟩ := (repInv_reachable S hR).st to p.x r lb hr hl
        refine ⟨b, fun e he' => ?_⟩
        obtain ⟨e1, e2, e3⟩ := a e he'
        refine ⟨?_, e1, e2⟩
        rcases e3 with ⟨-, h⟩ | h
        · exact Or.inr ⟨to, he _ h⟩
        · exact Or.inl ⟨_, _, hsn _ h⟩
    · subst ham
      exact aj_mono he hsn (hI.2 _ _ _ _ (hO.msg fr to am hmem))
    · subst hwm
      exact ⟨fr, he _ ((wInv_reachable S hR).msg fr to wm hmem)⟩
  | lose fr to m rest _ => exact ⟨hI.1, hI.2⟩
  | recover i alive x _ _ _ =>
    exact hI.apply rfl rfl rfl i _ _ hR' (fun hJ => hRecover_j hJ alive x)
  | beLeader i _ =>
    refine ⟨fun l => ?_, hI.2⟩
    by_cases h : l = i
    · subst h; simp only [upd_same]; exact (hI.1 l).of_inst rfl
    · simp only [upd_other _ _ _ _ h]; exact hI.1 l

theorem jInv_init (t : Bool) : JInv (Sys.init (C := C) t) :=
  ⟨fun l x r h => by simp [Sys.init, RState.init] at h, fun p x b w h => by simp [Sys.init] at h⟩

theorem jInv_reachable [LawfulEpCmd C] : ∀ S : Sys C, Reachable S → JInv S :=
  reachable_induction _ jInv_init (fun _ _ hR hI hs => jInv_step hR hI hs)

end JI

/-- **`JustInv` of every reachable system** (Safe.lean): every Accept issued is justified. -/
theorem justInv_reachable [LawfulEpCmd C] (S : Sys C) (hR : Reachable S) : Safe.JustInv S := by
  intro x b w h
  have hJ := (JI.jInv_reachable S hR).2
  rcases h with ⟨l, fr, to, hm⟩ | ⟨p, hp⟩
  · exact hJ _ _ _ _ ((oneInv_reachable S hR).msg fr to _ hm)
  · exact hJ _ _ _ _ hp

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

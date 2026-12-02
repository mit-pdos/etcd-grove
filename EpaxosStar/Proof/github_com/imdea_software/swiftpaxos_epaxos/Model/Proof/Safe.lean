/-
**Paxos safety of EPaxos*, the static half** (notes/epaxos-optimized-quorum-plan.md §11.4, rows
`chosenSafe` (Inv. 9), `fastSafe` (Inv. 10), `agreement` (Inv. 1); helper h134's design §1): at one
reachable system, given

- `JustInv` (every Accept's justification, `AJ`: one case per line of the recovery that sends an
  Accept, stated over the history only, so that it is stable),
- `FX` (a fast commit of `x` is `x.q`'s commit at its initial ballot, and `x.q` never accepted `x`
  at that ballot: the fast and the slow path exclude each other),
- `FNN` (a fast-committed payload is not a Nop: it is the owner's proposal, `Step.propose`'s
  premise),
- `AChosen` (Ack.lean, kept by `aChosen_step`) and `visibility` (Inv. 2, for l. 65/70),

every Accept at a ballot `b'` carries the value slow-chosen at any `b ≤ b'` and the fast-committed
value (`accept_safe`, by strong induction on `b'`); hence `chosenSafe_of`, `fastSafe_of`, and
`agreement_of` (with `AChosen`). The inductive half (`JustInv`, `FX`, `FNN` of every reachable
system) is not here.

Also **strict VB** (`VBs`): a RecoverOK reports `vballot < ballot` (Chosen.lean's `VB` with `<`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Chosen
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.WaitFast

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace Safe

/-! ## Strict VB -/

/-- Every RecoverOK (sent, or the recovering replica's own) reports `vballot < ballot`. -/
def VBs (S : Sys C) : Prop := ∀ m, recReply S m → m.vballot < m.ballot

theorem vbs_new {τ σ : RState C} (hB : BalSt τ) {e : PrepareReply C} (hn : NewSt τ σ e) :
    e.vballot < e.ballot := by
  obtain ⟨-, -, r, hc, hlt, ⟨-, -, hvb, -⟩, -⟩ := hn
  have hr : r.vbal ≤ r.bal := by
    rcases hc with h | ⟨-, rfl⟩
    · exact (hB _ r h).1
    · simp [newInstanceDefault]
  rw [hvb]; omega

theorem vbs_apply {S T : Sys C} (hI : VBs S) (hTs : T.sent = S.sent) (hTe : T.evs = S.evs)
    (i : Nat) (σ : RState C) (os : List (Out C))
    (hk : ∀ o ∈ os, ∀ e, RepOut o e → e.vballot < e.ballot) : VBs (T.apply i σ os) := by
  intro m hm
  rcases hm with ⟨fr, to, h⟩ | ⟨p, h⟩
  · rcases mem_apply_sent.mp h with h | ⟨-, ho⟩
    · rw [hTs] at h; exact hI m (Or.inl ⟨fr, to, h⟩)
    · exact hk _ ho m (Or.inl ⟨to, rfl⟩)
  · rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · rw [hTe] at h; exact hI m (Or.inr ⟨p, h⟩)
    · exact hk _ ho m (Or.inr rfl)

theorem vbs_step {S S' : Sys C} (hR : Reachable S) (hI : VBs S) (hs : Step S S') : VBs S' := by
  have hN := namesInv_reachable S hR
  have hB := ballotInv_reachable S hR
  have hBl := balInv_reachable S hR
  have hRk := rokInv_reachable S hR
  have of_qkp : ∀ {i : Nat} {p : RState C × List (Out C)},
      QKP (fun e => (i, e) ∈ S.evs) (S.rs i) p →
      ∀ o ∈ p.2, ∀ e, RepOut o e → e.vballot < e.ballot :=
    fun hk o ho e he => absurd he (norep (hk.2.2 o ho).2.2 e)
  have of_qkq : ∀ {i : Nat} {p : RState C × List (Out C)},
      QKQ (fun e => (i, e) ∈ S.evs) (S.rs i) p →
      ∀ o ∈ p.2, ∀ e, RepOut o e → e.vballot < e.ballot :=
    fun hk o ho e he => vbs_new (hBl.st _) ((hk.2 o ho).2.2 e he)
  cases hs with
  | propose i alive props hi _ _ =>
    refine vbs_apply hI rfl rfl i _ _
      (of_qkp (hPropose_qk (hRk.st i) alive props (hN.low i _) (fun n hn => ?_)))
    rw [hN.id i] at hn ⊢
    cases hh : (S.rs i).inst ⟨i, n⟩ with
    | none => rfl
    | some r =>
      have := (hN.st i).1 _ r hh
      simp only [okName, ownerCrt] at this; omega
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    refine vbs_apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) hI
      rfl rfl to _ _ ?_
    by_cases hp : ∃ pm, m = .prepare pm
    · obtain ⟨pm, rfl⟩ := hp
      exact of_qkq (hPrepare_qkq (hRk.st to) pm (hBl.prep fr to pm hmem))
    · exact of_qkp (hMsg_qk (hRk.st to) (hBl.st to) alive m (fun pm h => hp ⟨pm, h⟩))
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact vbs_apply hI rfl rfl i _ _ (of_qkq (hRecover_qkq (hRk.st i) alive x))
  | beLeader i _ => exact hI

theorem vbs_init (t : Bool) : VBs (Sys.init (C := C) t) := by
  intro m hm
  rcases hm with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [Sys.init, evAt] at h

theorem vbs_reachable : ∀ S : Sys C, Reachable S → VBs S :=
  reachable_induction _ vbs_init (fun _ _ hR hI hs => vbs_step hR hI hs)

/-! ## The hypotheses -/

/-- l. 65, 70, 74's witnesses against a fast commit of `x`, for a recovery quorum `Q` reaching
l. 57, with `h` the head of `rset Q` (the candidate value): an instance `y ≠ x`, `y ∉ h.deps`,
(a) committed non-Nop with a payload conflicting with `h`'s and `x ∉` its deps (l. 65, a committed
entry of `I`; l. 70), or (b) with initial `(c', s', d')`, `c'` conflicting with `h`'s payload,
`x ∉ d'`, and (b1) `y.q ∉ Q` with `|rset Q| ≤ |Q| - e` (l. 65, Lemma 11) or (b2) a Waiting of `y`
with `k > n - f - e` (l. 74, Lemma 12). -/
def NoFastW (S : Sys C) (x : InstId) (Q : List (PrepareReply C)) : Prop :=
  ∃ h rest y, rset Q = h :: rest ∧ y ≠ x ∧ inDeps h.deps y = false ∧
    ((∃ b vy, commitIssued S y b vy ∧ isNop vy.cmds = false ∧
        conflictBatch vy.cmds h.command = true ∧ inDeps vy.deps x = false) ∨
     (∃ c' s' d', initOf S y c' s' d' ∧ conflictBatch c' h.command = true ∧ inDeps d' x = false ∧
        ((y.q ∉ Q.map (·.acceptorId) ∧ (rset Q).length ≤ Q.length - eR) ∨
         ∃ p k, evAt S p (.waitingSent y k) ∧ k > (slowQuorum : Int) - eR)))

/-- **An Accept's justification** (h134's design §1.1): an initial ballot, or a recovery quorum `Q`
at `b` and the line of the recovery that sent it: l. 53-55 (a decided reply at `bmax`), or, none
decided at `bmax`, l. 56/79 (`x.q` answered undecided: Nop), l. 57/59-60 (too few in `rset`: Nop),
l. 64/72-73 (the head of `rset`), l. 65/70/74 (Nop, `NoFastW`), l. 76-78 (a decided late reply). -/
def AJ (S : Sys C) (x : InstId) (b : Int) (w : Val C) : Prop :=
  b < nR ∨ ((nR : Int) ≤ b ∧ ∃ Q, recQuorum S Q x b ∧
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
          w = ⟨m.command, m.seq, m.deps⟩)))))

/-- Every Accept issued is justified. -/
def JustInv (S : Sys C) : Prop := ∀ x b w, acceptIssued S x b w → AJ S x b w

/-- The fast path is `x.q`'s commit at its initial ballot, exclusive with its slow path. -/
def FX (S : Sys C) : Prop :=
  ∀ x v, fastCommitted S x v →
    evAt S x.q (.committed x (x.q : Int) v) ∧ ∀ w, ¬ evAt S x.q (.accepted x (x.q : Int) w)

/-- A fast-committed payload is not a Nop. -/
def FNN (S : Sys C) : Prop := ∀ x v, fastCommitted S x v → isNop v.cmds = false

/-! ## Lemmas at one state -/

section laws
variable [LawfulEpCmd C]

theorem val_ext' {v w : Val C} (h1 : v.cmds = w.cmds) (h2 : v.seq = w.seq)
    (h3 : v.deps = w.deps) : v = w := by
  obtain ⟨c, s, d⟩ := v
  obtain ⟨c', s', d'⟩ := w
  simp only at h1 h2 h3
  subst h1 h2 h3; rfl

theorem fast_unique (S : Sys C) (hR : Reachable S) {x : InstId} {v v' : Val C}
    (h : fastCommitted S x v) (h' : fastCommitted S x v') : v = v' := by
  have h1 := (fastQ_reachable S hR x v h).1
  have h2 := (fastQ_reachable S hR x v' h').1
  obtain ⟨e1, e2, e3⟩ := initUnique_reachable S hR x.q x.q x v.cmds v'.cmds v.seq v'.seq v.deps
    v'.deps (Or.inl ⟨v, _, h1⟩) (Or.inl ⟨v', _, h2⟩)
  exact val_ext' e1 e2 e3

theorem slow_acc {S : Sys C} {x : InstId} {b : Int} {v : Val C} (h : slowChosen S x b v) :
    acceptIssued S x b v := by
  obtain ⟨Q, -, hl, hacc⟩ := h
  match Q, hl, hacc with
  | [], hl, _ =>
    exfalso
    rw [List.length_nil] at hl
    unfold slowQuorum at hl; ep_n; omega
  | p :: _, _, hacc => exact Or.inr ⟨p, hacc p (by simp)⟩

/-- An Accept at an initial ballot is `x.q`'s, at `x.q`. -/
theorem init_accept (S : Sys C) (hR : Reachable S) {x : InstId} {b : Int} {w : Val C}
    (h : acceptIssued S x b w) (hb : b < nR) :
    b = x.q ∧ evAt S x.q (.accepted x (x.q : Int) w) := by
  obtain ⟨l, hob, hm⟩ := One.acceptIssued_own (oneInv_reachable S hR) (ownInv_reachable S hR) h
  obtain ⟨hev, -⟩ := One.mem_ownAccs.mp hm
  have hbo := ballotsOwned_reachable S hR l x b w hev
  have hbq : b = x.q := hbo.resolve_right (fun h => by omega)
  have hxq : x.q < nR := by
    have := ev_row_lt hR hev
    simpa [Ev.inst] using this
  have hl : (l : Int) = x.q := by
    unfold ownB at hob; rw [hbq] at hob
    have h0 : ((x.q : Nat) : Int) % (nR : Int) = x.q := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h0] at hob; exact hob.symm
  have hl' : l = x.q := by exact_mod_cast hl
  subst hl'; subst hbq; exact ⟨rfl, hev⟩

theorem fast_noinit {S : Sys C} (hR : Reachable S) (hF : FX S) {x : InstId} {v w : Val C}
    {b : Int} (hf : fastCommitted S x v) (ha : acceptIssued S x b w) (hb : b < nR) : False :=
  (hF x v hf).2 w (init_accept S hR ha hb).2

open LbQ in
/-- `noSlowBelow_reachable` from `decidedAtMax Q = false` alone (its proof reads nothing else). -/
theorem noSlow (S : Sys C) (hR : Reachable S) (Q : List (PrepareReply C))
    (x : InstId) (β : Int) (hQ : recQuorum S Q x β) (hd : decidedAtMax Q = false) (b : Int)
    (v : Val C) (hb : b < β) : ¬ slowChosen S x b v := by
  rintro ⟨Q', hnd, hlen, hacc⟩
  obtain ⟨hQl, hQn, hQm⟩ := hQ
  have hidlow : ∀ a ∈ Q.map (·.acceptorId), a < nR := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    exact rep_acceptor_lt hR (hQm m hm).1
  obtain ⟨q, hq1, hq2⟩ := quorum_meet (Q.map (·.acceptorId)) Q' hQn hnd hidlow
    (fun p hp => ev_replica_lt hR (hacc p hp))
    (by rw [List.length_map, hQl]; unfold slowQuorum at hlen ⊢; ep_n; omega)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq1
  obtain ⟨hrep, hmx, hmb⟩ := hQm m hm
  have hev : evAt S m.acceptorId (.accepted m.x b v) := by rw [hmx]; exact hacc _ hq2
  have h2 := rok2_reachable S hR m hrep b v (Or.inl hev) (by rw [hmb]; exact hb)
  have := decided_in_quorum hR (fun e he => (hQm e he).1) hm h2.1
  rw [hd] at this
  cases this

/-- The members of a fast quorum in an undecided recovery quorum without `x.q` are in its `rset`
(FastSeen.lean's count, for a set `B` around the fast quorum). -/
theorem fq_rset {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C}
    (hown : (x.q, Ev.preAccepted x (x.q : Int) v.cmds v.seq v.deps v) ∈ S.evs) {P : List Nat}
    (hP : ∀ p ∈ P, p ≠ x.q ∧ ∃ s d, (p, Ev.preAccepted x (x.q : Int) v.cmds s d v) ∈ S.evs)
    {Q : List (PrepareReply C)} {b : Int} (hQm : ∀ m ∈ Q, recReply S m ∧ m.x = x ∧ m.ballot = b)
    (hd : decidedAtMax Q = false) (B : List Nat)
    (hB : ∀ a ∈ B, a ∈ Q.map (·.acceptorId) → a ∈ P) :
    (Q.filter ((fun a => decide (a ∈ B)) ∘ (·.acceptorId))).length ≤ (rset Q).length := by
  have hund := q_undec hR (fun m hm => (hQm m hm).1) hd
  have hU : ∀ p bb c s d w, (p, Ev.preAccepted x bb c s d w) ∈ S.evs →
      c = v.cmds ∧ s = v.seq ∧ d = v.deps := fun p bb c s d w he =>
    initUnique_reachable S hR p x.q x c v.cmds s v.seq d v.deps (Or.inl ⟨w, bb, he⟩)
      (Or.inl ⟨v, _, hown⟩)
  have hr : (rset Q).length = (Q.filter (fun e => isPreAccepted e.status && e.seq == e.initSeq &&
      sameDeps e.deps e.initDeps)).length := rfl
  rw [hr]
  refine filter_len_mono Q (fun m hm hin => ?_)
  simp only [Function.comp, decide_eq_true_eq] at hin
  have hinP : m.acceptorId ∈ P := hB _ hin (List.mem_map.mpr ⟨m, hm, rfl⟩)
  obtain ⟨-, s, d, he⟩ := hP _ hinP
  obtain ⟨-, rfl, rfl⟩ := hU _ _ _ _ _ _ he
  obtain ⟨hrep, hmx, -⟩ := hQm m hm
  have h3 := rok3_reachable S hR m hrep v.cmds v.seq v.deps v ⟨_, by rw [hmx]; exact he⟩
  obtain ⟨-, hs, hdp, his, hid⟩ := h3.2 (hund m hm)
  have hpa : isPreAccepted m.status = true := by
    refine pa_of_lt ?_ (hund m hm)
    have := h3.1
    simp only [stNONE, stPREACCEPTED] at this ⊢
    omega
  simp [hpa, hs, hdp, his, hid, sameDeps]

/-- `PS x b' w`: an Accept `(x, b', w)` is safe: `w` is every value slow-chosen at `b ≤ b'` and the
fast-committed value. -/
def PS (S : Sys C) (x : InstId) (b' : Int) (w : Val C) : Prop :=
  (∀ b u, b ≤ b' → slowChosen S x b u → w = u) ∧ (∀ v, fastCommitted S x v → w = v)

/-- A value issued (Accept or Commit) at `c < b'` is safe, given the induction hypothesis below
`b'`. -/
theorem issued_safe {S : Sys C} (hR : Reachable S) (hA : AChosen S) {x : InstId} {b' c : Int}
    {u : Val C} (IH : ∀ c, c < b' → ∀ u, acceptIssued S x c u → PS S x c u) (hc : c < b')
    (hu : acceptIssued S x c u ∨ commitIssued S x c u) : PS S x c u := by
  rcases hu with hu | hu
  · exact IH c hc u hu
  · rcases hA x c u hu with hf | ⟨b0, hb0, hs⟩
    · refine ⟨fun b u0 hb hs0 => ?_, fun v hv => fast_unique S hR hf hv⟩
      exact ((IH b (by omega) u0 (slow_acc hs0)).2 u hf).symm
    · have hP0 := IH b0 (by omega) u (slow_acc hs)
      refine ⟨fun b u0 hb hs0 => ?_, hP0.2⟩
      rcases Int.le_total b b0 with h | h
      · exact hP0.1 b u0 h hs0
      · exact ((IH b (by omega) u0 (slow_acc hs0)).1 b0 u h hs).symm

/-- A RecoverOK at status ≥ ACCEPTED: its value is issued at its `vballot`. -/
theorem rep_issued {S : Sys C} (hR : Reachable S) {m : PrepareReply C} (hrep : recReply S m)
    (hs : stACCEPTED ≤ m.status) :
    acceptIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩ ∨
      commitIssued S m.x m.vballot ⟨m.command, m.seq, m.deps⟩ := by
  have h := rok_reachable S hR m hrep
  rcases Nat.lt_or_ge m.status stCOMMITTED with hlt | hge
  · left; exact h.1 (by unfold stACCEPTED at hs ⊢; unfold stCOMMITTED at hlt; omega)
  · right; exact h.2.1 hge

/-! ## The induction step -/


/-- The fast part of l. 65 (b1): `y.q` is in the fast quorum, which pre-accepted both. -/
theorem nofast_b1 {S : Sys C} (hR : Reachable S) {x y : InstId} {v : Val C} {b : Int}
    {Q : List (PrepareReply C)} (hv : fastCommitted S x v) (hQ : recQuorum S Q x b)
    (hd : decidedAtMax Q = false) (hxq : x.q ∉ Q.map (·.acceptorId)) {h : PrepareReply C}
    (hhv : h.command = v.cmds ∧ h.seq = v.seq ∧ h.deps = v.deps) (hyx : y ≠ x)
    (hyD : inDeps h.deps y = false) {c' : List C} {s' : Int} {d' : List Int}
    (hi : initOf S y c' s' d') (hcf : conflictBatch c' h.command = true) (hxd : inDeps d' x = false)
    (hyq : y.q ∉ Q.map (·.acceptorId)) (hle : (rset Q).length ≤ Q.length - eR) : False := by
  obtain ⟨hown, P, hPn, hPl, hP⟩ := fastQ_reachable S hR x v hv
  obtain ⟨hQl, hQn, hQm⟩ := hQ
  obtain ⟨pi, vi, bi, hei⟩ := hi
  have hyn : y.q < nR := by
    have := ev_row_lt hR hei
    simpa [Ev.inst] using this
  -- y.q pre-accepted x reporting v
  have hpx : ∃ s d, preAcc S y.q x v.cmds s d v := by
    rcases Classical.em (y.q = x.q ∨ y.q ∈ P) with hyF | hno
    · rcases hyF with hyF | hyF
      · exact ⟨v.seq, v.deps, _, by rw [hyF]; exact hown⟩
      · obtain ⟨-, s, d, he⟩ := hP _ hyF
        exact ⟨s, d, _, he⟩
    · exfalso
      have hyqx : y.q ≠ x.q := fun h => hno (Or.inl h)
      have hyP : y.q ∉ P := fun h => hno (Or.inr h)
      have hxP : x.q ∉ P := fun h => (hP _ h).1 rfl
      have hidlow : ∀ a ∈ Q.map (·.acceptorId), a < nR := by
        intro a ha
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
        exact rep_acceptor_lt hR (hQm m hm).1
      have hcnt := inter_count (n := nR) (A := Q.map (·.acceptorId)) (B := y.q :: x.q :: P) hQn
        (List.nodup_cons.mpr ⟨by simp [hyqx, hyP], List.nodup_cons.mpr ⟨hxP, hPn⟩⟩) hidlow
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hyn
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact ev_replica_lt hR hown
            · obtain ⟨-, s, d, he⟩ := hP a ha
              exact ev_replica_lt hR he)
      rw [List.filter_map, List.length_map, List.length_map] at hcnt
      simp only [List.length_cons] at hcnt
      have hm := fq_rset hR hown hP hQm hd (y.q :: x.q :: P) (fun a ha hin => by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact absurd hin hyq
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact absurd hin hxq
          · exact ha)
      rw [hQl] at hcnt hle
      unfold slowQuorum at hcnt hle
      unfold fastQuorumReplies at hPl
      ep_n
      omega
  obtain ⟨s, d, hpx⟩ := hpx
  -- y.q's own pre-accept of y reports its initial attributes
  obtain ⟨vv, hvv⟩ := ownInit_of S hR (p := pi) (Or.inl ⟨vi, bi, hei⟩)
  have hrep := WaitFast.ownRep_reachable S hR y _ c' s' d' vv hvv
  subst hrep
  have hcv : conflictBatch v.cmds c' = true := by
    rw [conflictBatch_symm, ← hhv.1]; exact hcf
  rcases preAcceptsCover_reachable S hR y.q x y v.cmds c' s s' d d' v ⟨c', s', d'⟩ hyx.symm hpx
      ⟨_, hvv⟩ hcv with h1 | h1
  · rw [← hhv.2.2] at h1; rw [hyD] at h1; cases h1
  · simp only at h1; rw [hxd] at h1; cases h1

/-- The induction step: an Accept at `b'` is safe if every Accept below `b'` is (needed only at a
recovery ballot). -/
theorem step_safe {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hF : FX S) (hA : AChosen S)
    (hV : visibility S) (hN : FNN S) {x : InstId} {b' : Int} {w : Val C}
    (IH : (nR : Int) ≤ b' → ∀ c, c < b' → ∀ u, acceptIssued S x c u → PS S x c u)
    (hw : acceptIssued S x b' w) : PS S x b' w := by
  have same : ∀ u, slowChosen S x b' u → w = u := fun u hs =>
    acceptIssued_unique S hR x b' w u hw (slow_acc hs)
  rcases hJ x b' w hw with hlt | ⟨hge, Q, hQ, hcase⟩
  · -- an initial ballot: `x.q`'s slow path
    obtain ⟨hbq, hev⟩ := init_accept S hR hw hlt
    refine ⟨fun b u hb hs => ?_, fun v hv => absurd hev ((hF x v hv).2 w)⟩
    obtain ⟨hbq', -⟩ := init_accept S hR (slow_acc hs) (by omega)
    have : b = b' := by omega
    subst this; exact same u hs
  have IH' := IH hge
  have slow_u : decidedAtMax Q = false → ∀ b u, b ≤ b' → slowChosen S x b u → w = u := by
    intro hd b u hb hs
    rcases Int.lt_or_eq_of_le hb with hlt | heq
    · exact absurd hs (noSlow S hR Q x b' hQ hd b u hlt)
    · subst heq; exact same u hs
  have hvbs := vbs_reachable S hR
  rcases hcase with ⟨e, he, hst, hmax, rfl⟩ | ⟨hd, hU⟩
  · -- l. 53-55: a decided reply at `bmax`
    have hQ' := hQ
    obtain ⟨hQl, hQn, hQm⟩ := hQ'
    obtain ⟨hrep, hex, heb⟩ := hQm e he
    have hvb : e.vballot < b' := by have := hvbs e hrep; rw [heb] at this; exact this
    have hiss := rep_issued hR hrep hst
    rw [hex] at hiss
    have hP := issued_safe hR hA IH' hvb hiss
    refine ⟨fun b u hb hs => ?_, hP.2⟩
    by_cases heq : b = b'
    · subst heq; exact same u hs
    have hlt : b < b' := by omega
    have hs' := hs
    obtain ⟨Q', hnd, hlen, hacc⟩ := hs'
    have hidlow : ∀ a ∈ Q.map (·.acceptorId), a < nR := by
      intro a ha
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
      exact rep_acceptor_lt hR (hQm m hm).1
    obtain ⟨q, hq1, hq2⟩ := LbQ.quorum_meet (Q.map (·.acceptorId)) Q' hQn hnd hidlow
      (fun p hp => ev_replica_lt hR (hacc p hp))
      (by rw [List.length_map, hQl]; unfold slowQuorum at hlen ⊢; ep_n; omega)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq1
    obtain ⟨hrepm, hmx, hmb⟩ := hQm m hm
    have hev : evAt S m.acceptorId (.accepted m.x b u) := by rw [hmx]; exact hacc _ hq2
    have h2 := rok2_reachable S hR m hrepm b u (Or.inl hev) (by rw [hmb]; exact hlt)
    have hle : abal m.vballot ≤ bmaxOf Q := LbQ.fmax_ge 0 hm
    rcases Int.lt_or_le b nR with hbn | hbn
    · -- `b` initial: `b = x.q`; `e`'s value issued at `vballot ≥ b`, or below it (impossible)
      have hbq := (init_accept S hR (slow_acc hs) hbn).1
      rcases Int.lt_or_le e.vballot b with hc | hc
      · exfalso
        rcases hiss with ha | hcm
        · have := (init_accept S hR ha (by omega)).1; omega
        · rcases hA x _ _ hcm with hf | ⟨b0, hb0, hs0⟩
          · exact fast_noinit hR hF hf (slow_acc hs) hbn
          · have := (init_accept S hR (slow_acc hs0) (by omega)).1; omega
      · exact hP.1 b u hc hs
    · have hc : b ≤ e.vballot := by
        have h1 : abal m.vballot = m.vballot := by unfold abal; simp only [show ¬ m.vballot < (nR : Int) by omega, ↓reduceIte]
        have h3 : abal e.vballot = e.vballot ∨ abal e.vballot = 0 := by
          unfold abal; split <;> simp
        have hn1 : (0 : Int) < nR := by ep_n; omega
        rcases h3 with h3 | h3 <;> omega
      exact hP.1 b u hc hs
  · refine ⟨slow_u hd, fun v hv => ?_⟩
    rcases hU with ⟨-, m, hrep, hmx, hmb, hmq, hms⟩ | ⟨hxq, hU⟩ | ⟨m, hrep, hmx, hmb, hms, rfl⟩
    · -- l. 56/79: `x.q` answered undecided at `b' ≥ n`, after (or before) its fast commit at `x.q`
      exfalso
      have hc := (hF x v hv).1
      have hxn : x.q < nR := by
        have := ev_row_lt hR hc
        simpa [Ev.inst] using this
      have h2 := rok2_reachable S hR m hrep (x.q : Int) v
        (Or.inr (by rw [hmq, hmx]; exact hc)) (by rw [hmb]; omega)
      omega
    · have hfs := fastSeen_reachable S hR x v Q b' hv hQ ⟨hd, hxq⟩
      have hhead : ∀ h, (rset Q).head? = some h → h ∈ rset Q := by
        intro h hh
        cases hr : rset Q with
        | nil => rw [hr] at hh; cases hh
        | cons a t => rw [hr] at hh; cases hh; simp
      rcases hU with ⟨-, hlt⟩ | ⟨h, hh, rfl⟩ | ⟨-, hW⟩
      · -- l. 57/59-60: too few in `rset`
        exfalso; have := hfs.1; omega
      · -- l. 64/72-73: the head of `rset`
        obtain ⟨e1, e2, e3⟩ := hfs.2 h (hhead h hh)
        exact val_ext' e1 e2 e3
      · -- l. 65/70/74
        exfalso
        obtain ⟨h, rest, y, hr, hyx, hyD, hW⟩ := hW
        have hhv := hfs.2 h (by rw [hr]; simp)
        rcases hW with ⟨b2, vy, hcy, hny, hcf, hxd⟩ | ⟨c', s', d', hi, hcf, hxd, hb⟩
        · -- a committed conflicting `y` without `x`: Visibility
          have hcx : commitIssued S x (x.q : Int) v := Or.inr ⟨x.q, (hF x v hv).1⟩
          have hcv : conflictBatch v.cmds vy.cmds = true := by
            rw [conflictBatch_symm, ← hhv.1]; exact hcf
          rcases hV x y _ _ v vy hyx.symm hcx hcy (hN x v hv) hny hcv with h1 | h1
          · rw [← hhv.2.2, hyD] at h1; cases h1
          · rw [hxd] at h1; cases h1
        · rcases hb with ⟨hyq, hle⟩ | ⟨p, k, hwk, hk⟩
          · exact nofast_b1 hR hv hQ hd hxq hhv hyx hyD hi hcf hxd hyq hle
          · -- Lemma 12
            have hown := (fastQ_reachable S hR x v hv).1
            have hcv : conflictBatch v.cmds c' = true := by
              rw [conflictBatch_symm, ← hhv.1]; exact hcf
            exact waitingExcludesFast_reachable S hR x y v.cmds c' v.seq s' v.deps d' k p hyx.symm
              ⟨x.q, v, _, hown⟩ hi hcv (by rw [← hhv.2.2]; exact hyD) hxd hwk hk v hv
    · -- l. 76-78: a decided late reply
      have hvb : m.vballot < b' := by have := hvbs m hrep; rw [hmb] at this; exact this
      have hiss := rep_issued hR hrep hms
      rw [hmx] at hiss
      exact (issued_safe hR hA IH' hvb hiss).2 v hv

/-- Every Accept is safe (strong induction on its ballot). -/
theorem accept_safe_lt {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hF : FX S)
    (hA : AChosen S) (hV : visibility S) (hN : FNN S) (x : InstId) :
    ∀ k : Nat, ∀ b' : Int, b' < k → ∀ w, acceptIssued S x b' w → PS S x b' w := by
  intro k
  induction k with
  | zero =>
    intro b' hb w hw
    exact step_safe hR hJ hF hA hV hN (fun hge => absurd hge (by omega)) hw
  | succ k ih =>
    intro b' hb w hw
    exact step_safe hR hJ hF hA hV hN (fun _ c hc u hu => ih c (by omega) u hu) hw

theorem accept_safe {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hF : FX S)
    (hA : AChosen S) (hV : visibility S) (hN : FNN S) {x : InstId} {b' : Int} {w : Val C}
    (hw : acceptIssued S x b' w) : PS S x b' w :=
  accept_safe_lt hR hJ hF hA hV hN x (b'.toNat + 1) b'
    (by have := Int.self_le_toNat b'; omega) w hw

/-- **`chosenSafe`** (Inv. 9) at one state. -/
theorem chosenSafe_of {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hF : FX S)
    (hA : AChosen S) (hV : visibility S) (hN : FNN S) : chosenSafe S := by
  intro x b v hs
  refine ⟨fun b' v' hb hacc => (accept_safe hR hJ hF hA hV hN hacc).1 b v hb hs,
    fun b' v' hb hcm => ?_⟩
  rcases hA x b' v' hcm with hf | ⟨b0, hb0, hs0⟩
  · exact ((accept_safe hR hJ hF hA hV hN (slow_acc hs)).2 v' hf).symm
  · rcases Int.le_total b b0 with h | h
    · exact (accept_safe hR hJ hF hA hV hN (slow_acc hs0)).1 b v h hs
    · exact ((accept_safe hR hJ hF hA hV hN (slow_acc hs)).1 b0 v' h hs0).symm

/-- **`fastSafe`** (Inv. 10) at one state. -/
theorem fastSafe_of {S : Sys C} (hR : Reachable S) (hJ : JustInv S) (hF : FX S)
    (hA : AChosen S) (hV : visibility S) (hN : FNN S) : fastSafe S := by
  intro x v hf
  refine ⟨fun b v' hacc => (accept_safe hR hJ hF hA hV hN hacc).2 v hf, fun b v' hcm => ?_⟩
  rcases hA x b v' hcm with hf' | ⟨b0, -, hs0⟩
  · exact fast_unique S hR hf' hf
  · exact (accept_safe hR hJ hF hA hV hN (slow_acc hs0)).2 v hf


/-- **`agreement`** (Inv. 1) from Paxos safety and A-chosen. -/
theorem agreement_of {S : Sys C} (hc : chosenSafe S) (hf : fastSafe S) (hA : AChosen S) :
    agreement S := by
  intro x b b' v v' h h'
  rcases hA x b v h with hf1 | ⟨b0, -, hs0⟩
  · exact ((hf x v hf1).2 b' v' h').symm
  · rcases hA x b' v' h' with hf2 | ⟨b1, -, hs1⟩
    · exact (hf x v' hf2).1 b0 v (slow_acc hs0)
    · rcases Int.le_total b0 b1 with hl | hl
      · exact ((hc x b0 v hs0).1 b1 v' hl (slow_acc hs1)).symm
      · exact (hc x b1 v' hs1).1 b0 v hl (slow_acc hs0)

/-- `agreement` and `ackSound` of a reachable system with Paxos safety and A-chosen. -/
theorem agreement_ackSound {S : Sys C} (hR : Reachable S) (hc : chosenSafe S) (hf : fastSafe S)
    (hA : AChosen S) : agreement S ∧ ackSound S :=
  ⟨agreement_of hc hf hA, ackSound_of_safe S hR hc hf hA⟩


/-! ## FNN: a fast-committed payload is not a Nop (`Step.propose`'s premise) -/

/-- `x.q`'s pre-accepts of `x` carry a payload that is not a Nop: a proposal batch. -/
def OwnNN (S : Sys C) : Prop :=
  ∀ x b c s d v, (x.q, Ev.preAccepted x b c s d v) ∈ S.evs → isNop c = false

theorem isNop_props {props : List (Proposal C)} (h : ∀ p ∈ props, EpCmd.isNone p.cmd = false) :
    isNop (props.map (·.cmd)) = false := by
  match props, h with
  | [], _ => rfl
  | [p], h => exact h p (List.mem_singleton_self p)
  | _ :: _ :: _, _ => rfl

theorem hPropose_nn (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C))
    (hp : ∀ p ∈ props, EpCmd.isNone p.cmd = false)
    {x : InstId} {b : Int} {c : List C} {s : Int} {d : List Int} {v : Val C}
    (ho : Out.ev (.preAccepted x b c s d v) ∈ (hPropose τ alive props).2) : isNop c = false := by
  unfold hPropose at ho
  split at ho
  · cases ho
  · unfold startPhase1 at ho
    dsimp only at ho
    rcases List.mem_append.mp ho with ho | ho
    · simp only [List.mem_singleton, Out.ev.injEq, Ev.preAccepted.injEq] at ho
      obtain ⟨-, -, rfl, -, -, -⟩ := ho
      exact isNop_props hp
    · obtain ⟨q, _, h⟩ := mem_sendAll.mp ho; cases h

theorem ownNN_step {S S' : Sys C} (hR : Reachable S) (hI : OwnNN S) (hs : Step S S') :
    OwnNN S' := by
  have hN := namesInv_reachable S hR
  cases hs with
  | propose i alive props _ _ hp =>
    intro x b c s d v h
    rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · exact hI x b c s d v h
    · exact hPropose_nn _ alive props hp ho
  | deliver fr to alive m rest hto hnet =>
    have hmem : (fr, to, m) ∈ S.sent :=
      (ballotInv_reachable S hR).net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    intro x b c s d v h
    rcases mem_apply_evs' (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl h
      with h | ⟨hto', ho⟩
    · exact hI x b c s d v h
    · cases m with
      | preAccept a =>
        obtain ⟨rfl, hb⟩ := WaitFast.hPreAccept_ev ho
        exfalso
        have h1 := (no_self_sends S hR fr to _ hmem).1
        have h2 := (ballots_owner S hR).1 fr to _ a.ballot hmem rfl
        have h3 : a.x.q < nR := WaitFast.msg_row_lt hR hmem
        rw [hb] at h2
        have h4 : (a.x.q : Int) % (nR : Int) = a.x.q := Int.emod_eq_of_lt (by omega) (by omega)
        omega
      | _ =>
        have := ((hMsg_nk (hN.st to) alive _ (hN.msg fr to _ hmem) (fun _ h => by cases h)).2 _ ho).2
        simp [Ev.isPA] at this
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ hx =>
    intro y b c s d v h
    rcases mem_apply_evs.mp h with h | ⟨-, ho⟩
    · exact hI y b c s d v h
    · have := ((hRecover_nk (hN.st i) alive x (Int.le_trans hx ((hN.st i).2 x.q))).2 _ ho).2
      simp [Ev.isPA] at this
  | beLeader i _ => exact hI

theorem ownNN_reachable : ∀ S : Sys C, Reachable S → OwnNN S :=
  reachable_induction _ (fun t x b c s d v h => by simp [Sys.init] at h)
    (fun S _ hR hI hs => ownNN_step hR hI hs)

/-- **FNN** of every reachable system. -/
theorem fnn_reachable (S : Sys C) (hR : Reachable S) : FNN S := fun x v hv =>
  ownNN_reachable S hR x _ _ _ _ _ (fastQ_reachable S hR x v hv).1

end laws

end Safe

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-
gryff-star G1.3a (notes/epaxos-optimized-quorum-plan.md §14.10; design: h156's `design.md`): the
abstract core of per-instance agreement, rewritten from `Gryff/`'s (`notes/unit-A1.md`) for EPaxos*'s
commit path and recovery, **N-generic** (counting by `qcard`, no `N = 3` case split in a statement).

One EPaxos instance `x = (L, i)`, `N` acceptors (`Fin nR`), ballots as integers. The run's history is a
ghost `Gh` (monotone along a run):
* `acc a b v`: acceptor `a` accepted `(b, v)` (`stepAccept`, or a leader's `acceptAsLeader`);
* `prop b v`: an Accept `(b, v)` was issued (by `L` at ballot 0, by the owner of a recovery ballot);
* `cre v`: `L` created the instance with value `v` (its initial payload and attributes);
* `pre a v`: `a` pre-accepted the instance reporting `v` (`L`'s creation counts: `pre L = cre`);
* `fast v`: `L` committed `v` on the fast path (Fig. 3 l. 23);
* `val a b`: `a` validated the instance at ballot `b` (Fig. 5 l. 83-86);
* `recAcc b v`: the recovery at `b` proposed `v` from its Validate phase (l. 64, 72);
* `wsent k`: a Waiting(id, `k`) was sent (l. 68).
(`Gryff/`'s `rst`, the phase-1 restart, is gone: EPaxos* has none.) `eq a` (derived): `a ≠ L` pre-accepted
reporting the created value unchanged, a vote the fast path counts.

The current state enters through `bal a` (acceptor `a`'s copy's ballot) and `shut a` (`a` can never newly
become an `eq` pre-acceptor: `Concrete.shutOf`). *Chosen*: fast-committed, or accepted at one ballot by a
slow quorum (`n - f`). `chosen_unique`: under `AInv`, at most one value is chosen. The key clause is
`SafeAt`, stable along a run (`safeAt_evolve`): below a proposal's ballot no other value can ever be
chosen, because more than `f` acceptors are blocked there, or another value was proposed there; at
ballot 0 also the fast path is blocked (`FastNoChoice`), by the creation, by `L` having moved on, by a
ballot-0 Accept, or by more than `e` non-leaders `shut` and not equal (`ManyBlk`).
-/
module

public import GryffStar.Proof.gryff.Model.StepBase
public import GryffStar.Proof.gryff.Proto.TagOrder

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pureA

open Perennial.gryff.model

variable [GrN]

/-! ## Counting replicas -/

/-- The number of replicas satisfying `P` (`qcard`, any predicate: classical). -/
noncomputable def qc (P : Fin nR → Prop) : Nat := @proto.qcard nR P (Classical.decPred P)

/-- Two sets of replicas whose sizes sum past `n` share a replica. -/
theorem qc_inter {P Q : Fin nR → Prop} (h : nR < qc P + qc Q) : ∃ a, P a ∧ Q a :=
  @proto.qcard_inter nR P Q (Classical.decPred P) (Classical.decPred Q) h

theorem qc_mono {P Q : Fin nR → Prop} (h : ∀ a, P a → Q a) : qc P ≤ qc Q :=
  @proto.qcard_mono nR P Q (Classical.decPred P) (Classical.decPred Q) h

theorem exists_of_qc_pos {P : Fin nR → Prop} (h : 0 < qc P) : ∃ a, P a :=
  @proto.exists_of_qcard_pos nR P (Classical.decPred P) h

/-- A list of distinct replicas satisfying `P` bounds `qc P` from below (how a step proof counts). -/
theorem qc_of_list {P : Fin nR → Prop} {B : List (Fin nR)} (hB : B.Nodup) (hP : ∀ a ∈ B, P a) :
    B.length ≤ qc P := by
  unfold qc proto.qcard
  rw [List.countP_eq_length_filter]
  refine (List.Nodup.subperm hB fun a ha => ?_).length_le
  exact List.mem_filter.2 ⟨List.mem_finRange a, by simpa using hP a ha⟩

/-! ## Quorum sizes (`configureQuorums`): the three facts the proof uses -/

/-- `f < n - f`: two slow quorums meet, and a slow quorum is more than `f`. -/
theorem quorumF_lt_slow : quorumF < slowQuorum := by
  unfold slowQuorum quorumF; have := nR_two_le; omega

/-- `n - f = n - f` and `f + (n - f) = n`. -/
theorem quorumF_add_slow : quorumF + slowQuorum = nR := by
  unfold slowQuorum quorumF; have := nR_two_le; omega

/-- `e + e ≤ n - f` (EPaxos*'s `e ≤ (n - f + 1) / 2`, lowered by Gryff's base condition: at every
deployed `n`, `2e ≤ n - f`): a recovery's `R ∪ {L}` has more than `e` replicas. -/
theorem fastE_twice_le : fastE + fastE ≤ slowQuorum := by
  rcases nR_cases with h | h <;>
    (unfold fastE slowQuorum quorumF; rw [h]; decide)

theorem fastE_lt_slow : fastE < slowQuorum := by
  have := fastE_twice_le; have := quorumF_lt_slow; omega

theorem fastE_lt_nR : fastE < nR := by
  have := fastE_lt_slow; unfold slowQuorum at this; omega

/-! ## The ghost history -/

/-- The ghost history of one instance. -/
structure Gh (V : Type) where
  acc : Fin nR → Int → V → Prop
  prop : Int → V → Prop
  cre : V → Prop
  pre : Fin nR → V → Prop
  fast : V → Prop
  val : Fin nR → Int → Prop
  recAcc : Int → V → Prop
  wsent : Nat → Prop

variable {V : Type}

/-- The empty history. -/
def Gh.empty : Gh V := ⟨fun _ _ _ => False, fun _ _ => False, fun _ => False, fun _ _ => False,
  fun _ => False, fun _ _ => False, fun _ _ => False, fun _ => False⟩

/-- `a ≠ L` pre-accepted reporting the created value unchanged (a vote of the fast path). -/
def Gh.eq (g : Gh V) (L : Fin nR) (a : Fin nR) : Prop := a ≠ L ∧ ∃ v, g.cre v ∧ g.pre a v

/-- `g'` extends `g`. -/
structure Gh.Le (g g' : Gh V) : Prop where
  acc : ∀ a b v, g.acc a b v → g'.acc a b v
  prop : ∀ b v, g.prop b v → g'.prop b v
  cre : ∀ v, g.cre v → g'.cre v
  pre : ∀ a v, g.pre a v → g'.pre a v
  fast : ∀ v, g.fast v → g'.fast v
  val : ∀ a b, g.val a b → g'.val a b
  recAcc : ∀ b v, g.recAcc b v → g'.recAcc b v
  wsent : ∀ k, g.wsent k → g'.wsent k

theorem Gh.Le.refl (g : Gh V) : g.Le g :=
  ⟨fun _ _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ h => h,
   fun _ _ h => h, fun _ h => h⟩

theorem Gh.Le.trans {g1 g2 g3 : Gh V} (h1 : g1.Le g2) (h2 : g2.Le g3) : g1.Le g3 :=
  ⟨fun a b v h => h2.acc a b v (h1.acc a b v h), fun b v h => h2.prop b v (h1.prop b v h),
   fun v h => h2.cre v (h1.cre v h), fun a v h => h2.pre a v (h1.pre a v h),
   fun v h => h2.fast v (h1.fast v h), fun a b h => h2.val a b (h1.val a b h),
   fun b v h => h2.recAcc b v (h1.recAcc b v h), fun k h => h2.wsent k (h1.wsent k h)⟩

theorem Gh.Le.eq {g g' : Gh V} (h : g.Le g') {L a : Fin nR} (he : g.eq L a) : g'.eq L a :=
  ⟨he.1, he.2.elim fun v hv => ⟨v, h.cre v hv.1, h.pre a v hv.2⟩⟩

/-! ## Blocking -/

section block
variable (g : Gh V) (bal : Fin nR → Option Int) (shut : Fin nR → Prop) (L : Fin nR)

/-- Acceptor `a` is blocked at ballot `b'` for value `w`: its ballot is above `b'` and it did not
accept `(b', w)`. Stable: an acceptor accepts only at ballots `≥` its ballot. -/
def Blk (a : Fin nR) (b' : Int) (w : V) : Prop :=
  ∃ B, bal a = some B ∧ b' < B ∧ ¬ g.acc a b' w

/-- `w` can never be chosen (slowly) at `b'`: another value was proposed there, or more than `f`
acceptors are blocked (no slow quorum, `n - f`, is left). -/
def SlowNoChoice (b' : Int) (w : V) : Prop :=
  (∃ u, u ≠ w ∧ g.prop b' u) ∨ quorumF < qc (fun a => Blk g bal a b' w)

/-- Non-leader `a` can never be an equal pre-acceptor (stable: `shut` only grows, and a new `eq`
needs `¬ shut`). -/
def FBlk (a : Fin nR) : Prop := ¬ g.eq L a ∧ shut a

/-- More than `e` non-leaders are fast-blocked: no fast quorum (`n - e`, `L` included) is left. -/
def ManyBlk : Prop := fastE < qc (fun a => a ≠ L ∧ FBlk g shut L a)

/-- `w` can never be fast-chosen (at ballot 0 by `L`). -/
def FastNoChoice (w : V) : Prop :=
  (∃ v, g.cre v ∧ w ≠ v) ∨ (∃ B, bal L = some B ∧ 0 < B ∧ ∀ v, ¬ g.fast v) ∨
    (∃ u, g.prop 0 u) ∨ ManyBlk g shut L

/-- Nothing but `v` can be chosen below `b` (A3's conclusion for a proposal `(b, v)`). -/
def SafeAt (b : Int) (v : V) : Prop :=
  ∀ b', 0 ≤ b' → b' < b → ∀ w, w ≠ v →
    SlowNoChoice g bal b' w ∧ (b' = 0 → FastNoChoice g bal shut L w)

/-- Nothing at all can be chosen below `b` (a no-op's proposal at `b`). -/
def SafeAll (b : Int) : Prop :=
  ∀ b', 0 ≤ b' → b' < b → ∀ w, SlowNoChoice g bal b' w ∧ (b' = 0 → FastNoChoice g bal shut L w)

/-- Chosen: fast-committed, or accepted at one ballot by a slow quorum. -/
def Chosen (v : V) : Prop :=
  g.fast v ∨ ∃ b, slowQuorum ≤ qc (fun a => g.acc a b v)

/-- The abstract invariant (the clauses `chosen_unique` needs, and the uniqueness facts of the
creation and of pre-accepts the concrete invariant reads). -/
structure AInv : Prop where
  /-- A-one: one proposal per ballot. -/
  prop_uniq : ∀ b v w, g.prop b v → g.prop b w → v = w
  /-- a vote is for a proposal -/
  acc_prop : ∀ a b v, g.acc a b v → g.prop b v
  /-- ballots are nonnegative -/
  prop_nonneg : ∀ b v, g.prop b v → 0 ≤ b
  /-- A3 -/
  prop_safe : ∀ b v, g.prop b v → SafeAt g bal shut L b v
  /-- the creation is unique -/
  cre_uniq : ∀ v w, g.cre v → g.cre w → v = w
  /-- Inv. 3: each acceptor pre-accepts at most once -/
  pre_uniq : ∀ a v w, g.pre a v → g.pre a w → v = w
  /-- `L`'s pre-accept is its creation -/
  pre_L : ∀ v, g.pre L v ↔ g.cre v
  /-- a fast commit commits the created value, after `n - e - 1` equal pre-accepts (with `L`'s own,
  a fast quorum), without a ballot-0 Accept -/
  fast_cre : ∀ v, g.fast v → g.cre v
  fast_eq : ∀ v, g.fast v → nR - fastE ≤ qc (fun a => a = L ∨ g.eq L a)
  fast_noprop : ∀ v, g.fast v → ∀ u, ¬ g.prop 0 u

end block

/-! ## At most one value is chosen -/

section uniq
variable {g : Gh V} {bal : Fin nR → Option Int} {shut : Fin nR → Prop} {L : Fin nR}

theorem slow_vs_slow (I : AInv g bal shut L) {b0 b1 : Int} (hb : b0 < b1) {v w : V}
    (h0 : slowQuorum ≤ qc (fun a => g.acc a b0 v)) {c1 : Fin nR} (hc1 : g.acc c1 b1 w) : v = w := by
  refine Classical.byContradiction fun hne => ?_
  have hp := I.acc_prop _ _ _ hc1
  obtain ⟨a0, ha0⟩ := exists_of_qc_pos (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _)
    quorumF_lt_slow) h0)
  have hn0 : 0 ≤ b0 := I.prop_nonneg _ _ (I.acc_prop _ _ _ ha0)
  obtain ⟨hs, _⟩ := I.prop_safe _ _ hp b0 hn0 hb v hne
  rcases hs with ⟨u, hu, hpu⟩ | hq
  · exact hu (I.prop_uniq _ _ _ hpu (I.acc_prop _ _ _ ha0))
  · have := quorumF_add_slow
    obtain ⟨a, ha, ⟨B, _, _, hn⟩⟩ := qc_inter (P := fun a => g.acc a b0 v)
      (Q := fun a => Blk g bal a b0 v) (by omega)
    exact hn ha

theorem fast_vs_slow (I : AInv g bal shut L) {b : Int} {v w : V} {c1 : Fin nR}
    (hf : g.fast v) (hc1 : g.acc c1 b w) : v = w := by
  have hp := I.acc_prop _ _ _ hc1
  have hb0 := I.prop_nonneg _ _ hp
  rcases Int.lt_or_eq_of_le hb0 with hb | hb
  · refine Classical.byContradiction fun hne => ?_
    obtain ⟨_, hf0⟩ := I.prop_safe _ _ hp 0 (Int.le_refl 0) hb v hne
    rcases hf0 rfl with ⟨v', hc, hne'⟩ | ⟨B, _, _, h⟩ | ⟨u, hu⟩ | hm
    · exact hne' (I.cre_uniq _ _ (I.fast_cre v hf) hc)
    · exact h v hf
    · exact I.fast_noprop v hf u hu
    · have h1 := I.fast_eq v hf
      have := fastE_lt_nR
      obtain ⟨a, ha1, ha2, ha3, _⟩ := qc_inter (P := fun a => a = L ∨ g.eq L a)
        (Q := fun a => a ≠ L ∧ FBlk g shut L a) (by unfold ManyBlk at hm; omega)
      rcases ha1 with h | h
      · exact ha2 h
      · exact ha3 h
  · subst hb; exact absurd hp (I.fast_noprop v hf w)

/-- **At most one value is chosen.** -/
theorem chosen_unique (I : AInv g bal shut L) {v w : V} (hv : Chosen g v) (hw : Chosen g w) :
    v = w := by
  have pos : ∀ {b : Int} {u : V}, slowQuorum ≤ qc (fun a => g.acc a b u) → ∃ a, g.acc a b u :=
    fun h => exists_of_qc_pos (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _)
      quorumF_lt_slow) h)
  rcases hv with hv | ⟨b0, h0⟩ <;> rcases hw with hw | ⟨b1, h1⟩
  · exact I.cre_uniq _ _ (I.fast_cre _ hv) (I.fast_cre _ hw)
  · obtain ⟨c, hc⟩ := pos h1; exact fast_vs_slow I hv hc
  · obtain ⟨c, hc⟩ := pos h0; exact (fast_vs_slow I hw hc).symm
  · rcases Int.lt_trichotomy b0 b1 with hb | hb | hb
    · obtain ⟨c, hc⟩ := pos h1; exact slow_vs_slow I hb h0 hc
    · subst hb
      obtain ⟨a, ha⟩ := pos h0; obtain ⟨c, hc⟩ := pos h1
      exact I.prop_uniq _ _ _ (I.acc_prop _ _ _ ha) (I.acc_prop _ _ _ hc)
    · obtain ⟨c, hc⟩ := pos h0; exact (slow_vs_slow I hb h1 hc).symm

theorem chosen_mono {g g' : Gh V} (h : g.Le g') {v : V} (hv : Chosen g v) : Chosen g' v := by
  rcases hv with hv | ⟨b, hb⟩
  · exact Or.inl (h.fast v hv)
  · exact Or.inr ⟨b, Nat.le_trans hb (qc_mono fun a ha => h.acc a b v ha)⟩

end uniq

/-! ## Stability of `SafeAt` along a run -/

/-- One configuration evolving into another (any number of steps): the ghost grows, copies stay and
their ballots do not decrease, `shut` only grows, and the new history respects them:
* a new vote `(b, w)` at `a` is at a ballot `≥` `a`'s former ballot;
* a new equal pre-accept at `a` needs `a` not `shut` before;
* a new fast commit needs `L`'s former ballot `≤ 0`, and the new history keeps `AInv`'s fast clauses. -/
structure Evolve (L : Fin nR) (g : Gh V) (bal : Fin nR → Option Int) (shut : Fin nR → Prop)
    (g' : Gh V) (bal' : Fin nR → Option Int) (shut' : Fin nR → Prop) : Prop where
  le : g.Le g'
  bal_mono : ∀ a B, bal a = some B → ∃ B', bal' a = some B' ∧ B ≤ B'
  shut_mono : ∀ a, shut a → shut' a
  acc_new : ∀ a b w, g'.acc a b w → ¬ g.acc a b w → ∀ B, bal a = some B → B ≤ b
  eq_new : ∀ a, g'.eq L a → ¬ g.eq L a → ¬ shut a
  fast_new : ∀ v, g'.fast v → ¬ g.fast v → ∀ B, bal L = some B → B ≤ 0
  fast_cre : ∀ v, g'.fast v → g'.cre v
  fast_eq : ∀ v, g'.fast v → nR - fastE ≤ qc (fun a => a = L ∨ g'.eq L a)
  fast_noprop : ∀ v, g'.fast v → ∀ u, ¬ g'.prop 0 u

section evolve
variable {L : Fin nR}

theorem Evolve.refl {g : Gh V} {bal : Fin nR → Option Int} {shut : Fin nR → Prop}
    (I : AInv g bal shut L) : Evolve L g bal shut g bal shut where
  le := Gh.Le.refl g
  bal_mono _ B h := ⟨B, h, Int.le_refl B⟩
  shut_mono _ h := h
  acc_new _ _ _ h hn := absurd h hn
  eq_new _ h hn := absurd h hn
  fast_new _ h hn := absurd h hn
  fast_cre := I.fast_cre
  fast_eq := I.fast_eq
  fast_noprop := I.fast_noprop

theorem Evolve.trans {g1 g2 g3 : Gh V} {b1 b2 b3 : Fin nR → Option Int}
    {s1 s2 s3 : Fin nR → Prop}
    (h1 : Evolve L g1 b1 s1 g2 b2 s2) (h2 : Evolve L g2 b2 s2 g3 b3 s3) :
    Evolve L g1 b1 s1 g3 b3 s3 where
  le := h1.le.trans h2.le
  bal_mono a B h := by
    obtain ⟨B2, h2', hle⟩ := h1.bal_mono a B h
    obtain ⟨B3, h3', hle'⟩ := h2.bal_mono a B2 h2'
    exact ⟨B3, h3', Int.le_trans hle hle'⟩
  shut_mono a h := h2.shut_mono a (h1.shut_mono a h)
  acc_new a b w h3 hn1 B hB := by
    by_cases h2' : g2.acc a b w
    · exact h1.acc_new a b w h2' hn1 B hB
    · obtain ⟨B2, hB2, hle⟩ := h1.bal_mono a B hB
      exact Int.le_trans hle (h2.acc_new a b w h3 h2' B2 hB2)
  eq_new a h3 hn1 hs := by
    by_cases h2' : g2.eq L a
    · exact h1.eq_new a h2' hn1 hs
    · exact h2.eq_new a h3 h2' (h1.shut_mono a hs)
  fast_new v h3 hn1 B hB := by
    by_cases h2' : g2.fast v
    · exact h1.fast_new v h2' hn1 B hB
    · obtain ⟨B2, hB2, hle⟩ := h1.bal_mono L B hB
      exact Int.le_trans hle (h2.fast_new v h3 h2' B2 hB2)
  fast_cre := h2.fast_cre
  fast_eq := h2.fast_eq
  fast_noprop := h2.fast_noprop

variable {g g' : Gh V} {bal bal' : Fin nR → Option Int} {shut shut' : Fin nR → Prop}

theorem blk_evolve (E : Evolve L g bal shut g' bal' shut') {a : Fin nR} {b' : Int} {w : V}
    (h : Blk g bal a b' w) : Blk g' bal' a b' w := by
  obtain ⟨B, hB, hlt, hn⟩ := h
  obtain ⟨B', hB', hle⟩ := E.bal_mono a B hB
  refine ⟨B', hB', Int.lt_of_lt_of_le hlt hle, fun h' => ?_⟩
  have := E.acc_new a b' w h' hn B hB
  omega

theorem fblk_evolve (E : Evolve L g bal shut g' bal' shut') {a : Fin nR}
    (h : FBlk g shut L a) : FBlk g' shut' L a :=
  ⟨fun he => by
    by_cases h0 : g.eq L a
    · exact h.1 h0
    · exact E.eq_new a he h0 h.2, E.shut_mono a h.2⟩

theorem manyBlk_evolve (E : Evolve L g bal shut g' bal' shut') (h : ManyBlk g shut L) :
    ManyBlk g' shut' L :=
  Nat.lt_of_lt_of_le h (qc_mono fun a ha => ⟨ha.1, fblk_evolve E ha.2⟩)

theorem slowNoChoice_evolve (E : Evolve L g bal shut g' bal' shut') {b' : Int} {w : V}
    (h : SlowNoChoice g bal b' w) : SlowNoChoice g' bal' b' w := by
  rcases h with ⟨u, hu, hp⟩ | h
  · exact Or.inl ⟨u, hu, E.le.prop _ _ hp⟩
  · exact Or.inr (Nat.lt_of_lt_of_le h (qc_mono fun a ha => blk_evolve E ha))

theorem fastNoChoice_evolve (E : Evolve L g bal shut g' bal' shut') {w : V}
    (h : FastNoChoice g bal shut L w) : FastNoChoice g' bal' shut' L w := by
  rcases h with ⟨v, hv, hne⟩ | ⟨B, hB, hpos, hf⟩ | ⟨u, hu⟩ | h
  · exact Or.inl ⟨v, E.le.cre v hv, hne⟩
  · obtain ⟨B', hB', hle⟩ := E.bal_mono L B hB
    refine Or.inr (Or.inl ⟨B', hB', Int.lt_of_lt_of_le hpos hle, fun v hv => ?_⟩)
    by_cases hv0 : g.fast v
    · exact hf v hv0
    · have := E.fast_new v hv hv0 B hB; omega
  · exact Or.inr (Or.inr (Or.inl ⟨u, E.le.prop _ _ hu⟩))
  · exact Or.inr (Or.inr (Or.inr (manyBlk_evolve E h)))

theorem safeAt_evolve (E : Evolve L g bal shut g' bal' shut') {b : Int} {v : V}
    (h : SafeAt g bal shut L b v) : SafeAt g' bal' shut' L b v :=
  fun b' h0 h1 w hw => ⟨slowNoChoice_evolve E (h b' h0 h1 w hw).1,
    fun h2 => fastNoChoice_evolve E ((h b' h0 h1 w hw).2 h2)⟩

theorem safeAll_evolve (E : Evolve L g bal shut g' bal' shut') {b : Int}
    (h : SafeAll g bal shut L b) : SafeAll g' bal' shut' L b :=
  fun b' h0 h1 w => ⟨slowNoChoice_evolve E (h b' h0 h1 w).1,
    fun h2 => fastNoChoice_evolve E ((h b' h0 h1 w).2 h2)⟩

theorem SafeAll.safeAt {g : Gh V} {bal : Fin nR → Option Int} {shut : Fin nR → Prop} {b : Int}
    (h : SafeAll g bal shut L b) (v : V) : SafeAt g bal shut L b v :=
  fun b' h0 h1 w _ => h b' h0 h1 w

end evolve

end Perennial.gryff.pureA

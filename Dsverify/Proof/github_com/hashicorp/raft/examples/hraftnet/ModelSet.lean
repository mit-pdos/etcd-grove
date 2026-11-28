/-
The list of appends' porcupine model, pure (notes/dsv-hraft.md, "Appends"), as the register's was (craq's
`craqnet/ModelSet.lean`).

* **The store** `regB` (`Kit.lean`): linkv's pending-writes store of the list (`service.Reg`, the elements
  concatenated), on the kit's inputs `HIn` (an append of an 8-byte element, or a read in a way; an append of
  unknown outcome is pending: it may take effect later, once, or never).
* **The Go model's state** `(L, P)` (`ModelStep.lean`: the list's elements, the pending appends with their
  `At`) stands for exactly the configurations `Cset L P`: the list is `L` with some of the pending appends
  inserted, each after at least its `At` elements of `L` (a placement, `ModelSetMt.lean`'s `Mt`), the others
  still pending. A put's input is determined by its element (way 0), so the set is exact, and `Sim L P S`
  says `S` is it. The kit's `Equal` stays always false: two Go states with equal lists can stand for
  different sets (their `At`s).
* **The simulation** `sim_step`: from `Cset L P`, the model's step on `(i, o)` is defined exactly when the Go
  step (`goStep`) allows it, and the next set is `Cset` of the Go step's next state. A read's answer is the
  greedy `match`'s (`matchLoop_sound`, `matchLoop_complete`).
* **The size premise** (`k + 1 < 2 ^ 60`, porcupine's): the model answers a read in a configuration longer
  than `outBound` (`2 ^ 63 - 16` bytes) with `bndO`'s `(false, [])`, which Go's step refuses; after `k` steps
  a configuration has at most `k` elements (`GoInv`), so none is longer while `8 k ≤ 2 ^ 63 - 16`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelSetMt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv

section pure
variable [GooseExts]

/-- `HIn`'s `BEq` is its decidable equality's (the instance linkv's pending lists erase with). -/
@[reducible] instance (priority := high) HIn.beq : BEq HIn := instBEqOfDecidableEq

/-- A configuration of the store. -/
abbrev Cfg := PCfg service.Reg HIn

/-! ## The store's steps, puts -/

theorem step_put (i : HIn) (h : i.1.1 = true) (st : service.Reg) :
    regB.step i st = (st ++ pendV i, bndO (false, [])) := by
  simp [regB, h, pendV]

theorem step_get (i : HIn) (h : i.1.1 = false) (st : service.Reg) :
    regB.step i st = (st, bndO (true, st)) := by
  simp [regB, h, regOut]

theorem put_len {i : HIn} (h : i.1.1 = true) : (pendV i).length = elemLen := (i.2.2.2 h).1

/-- A put's input is its element's (its way is 0). -/
theorem put_inj {i j : HIn} (hi : i.1.1 = true) (hj : j.1.1 = true) (h : pendV i = pendV j) :
    i = j := by
  apply Subtype.ext
  have wi := (i.2.2.2 hi).2
  have wj := (j.2.2.2 hj).2
  exact Prod.ext (hi.trans hj.symm) (Prod.ext (wi.trans wj.symm) h)

theorem bndO_put : bndO (false, []) = ⟨(false, []), by simp⟩ := bndO_of (o := (false, [])) (by simp)

/-- Pending appends that are puts. -/
def Puts (P : List PendA) : Prop := ∀ x ∈ P, x.1.1.1 = true

/-- Pending appends that are puts, each `At` within `L`. -/
def PendOk (L : List GoString) (P : List PendA) : Prop := ∀ x ∈ P, x.1.1.1 = true ∧ x.2 ≤ L.length

/-- Puts with the same elements (up to order) are the same inputs. -/
theorem perm_fst_of_vals : ∀ (A B : List PendA), Puts A → Puts B →
    (A.map pvA).Perm (B.map pvA) → (A.map Prod.fst).Perm (B.map Prod.fst) := by
  intro A
  induction A with
  | nil =>
    intro B _ _ h
    have := h.symm.eq_nil
    rw [List.map_eq_nil_iff] at this
    subst this
    exact .refl _
  | cons a A ih =>
    intro B hA hB h
    have hm : pvA a ∈ B.map pvA := h.mem_iff.1 List.mem_cons_self
    obtain ⟨b, hb, hba⟩ := List.mem_map.1 hm
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    have hab : a.1 = b.1 := put_inj (hA a List.mem_cons_self) (hB b hb) hba.symm
    have h2 : (A.map pvA).Perm ((s ++ t).map pvA) := by
      rw [List.map_cons, List.map_append, List.map_cons] at h
      have h3 := h.trans List.perm_middle
      rw [hba] at h3
      rw [List.map_append]
      exact h3.cons_inv
    have hB' : Puts (s ++ t) := by
      intro x hx
      apply hB x
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact .inl hx
      · exact .inr (.inr hx)
    have := ih (s ++ t) (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hB' h2
    rw [List.map_cons, hab, List.map_append, List.map_cons]
    refine (this.cons b.1).trans ?_
    rw [List.map_append]
    exact List.perm_middle.symm

/-! ## The configurations a Go state stands for -/

/-- **The configurations of the Go state `(L, P)`**: the list is a placement of `L` and `P` (`Mt`),
the pending inputs those left. -/
def Cset (L : List GoString) (P : List PendA) : PSet service.Reg HIn := fun c =>
  ∃ (r : List GoString) (R : List PendA), Mt L 0 P r R ∧ c.st = r.flatten ∧
    c.pend.Perm (R.map Prod.fst)

/-- **The Go state `(L, P)` stands for the model's set `S`** (exactly). -/
def Sim (L : List GoString) (P : List PendA) (S : PSet service.Reg HIn) : Prop :=
  ∀ c, S c ↔ Cset L P c

theorem cset_nonempty (L : List GoString) (P : List PendA) :
    Cset L P ⟨L.flatten, P.map Prod.fst⟩ :=
  ⟨L, P, Mt.all (L := L) P L 0 (List.drop_zero) (Nat.zero_le _), rfl, .refl _⟩

theorem flatten_length : ∀ (r : List GoString), (∀ v ∈ r, v.length = elemLen) →
    r.flatten.length = elemLen * r.length := by
  intro r
  induction r with
  | nil => intro _; simp
  | cons x r ih =>
    intro h
    rw [List.flatten_cons, List.length_append, h x List.mem_cons_self,
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv)), List.length_cons]
    simp only [elemLen]
    omega

/-- Lists of 8-byte elements with the same bytes are the same. -/
theorem flatten_inj : ∀ (a b : List GoString), (∀ v ∈ a, v.length = elemLen) →
    (∀ v ∈ b, v.length = elemLen) → a.flatten = b.flatten → a = b := by
  intro a
  induction a with
  | nil =>
    intro b _ hb h
    cases b with
    | nil => rfl
    | cons y b =>
      exfalso
      have := congrArg List.length h
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append,
        hb y List.mem_cons_self] at this
      simp only [elemLen] at this
      omega
  | cons x a ih =>
    intro b ha hb h
    cases b with
    | nil =>
      exfalso
      have := congrArg List.length h
      simp only [List.flatten_nil, List.flatten_cons, List.length_nil, List.length_append,
        ha x List.mem_cons_self] at this
      simp only [elemLen] at this
      omega
    | cons y b =>
      simp only [List.flatten_cons] at h
      obtain ⟨hxy, hr⟩ := List.append_inj h
        (by rw [ha x List.mem_cons_self, hb y List.mem_cons_self])
      rw [hxy, ih b (fun v hv => ha v (List.mem_cons_of_mem _ hv))
        (fun v hv => hb v (List.mem_cons_of_mem _ hv)) hr]

/-- The elements of a placement are 8 bytes. -/
theorem Mt.elems8 {L : List GoString} {k : Nat} {P R : List PendA} {r : List GoString}
    (h : Mt L k P r R) (hL : ∀ v ∈ L, v.length = elemLen) (hP : Puts P) :
    ∀ v ∈ r, v.length = elemLen :=
  h.elems hL (fun p hp => put_len (hP p hp))

theorem PendOk.puts {L : List GoString} {P : List PendA} (h : PendOk L P) : Puts P :=
  fun x hx => (h x hx).1

/-- The configurations are closed under late effects. -/
theorem cset_silent {L : List GoString} {P : List PendA} (hP : PendOk L P) {c c' : Cfg}
    (hc : Cset L P c) (hs : PSilent regB c c') : Cset L P c' := by
  obtain ⟨r, R, hm, hst, hpd⟩ := hc
  cases hs with
  | apply j hj =>
    obtain ⟨p, hpR, rfl⟩ := List.mem_map.1 (hpd.mem_iff.1 hj)
    obtain ⟨hput, hat⟩ := hP p (hm.sub p hpR)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hpR
    refine ⟨r ++ [pvA p], s ++ t, hm.snoc List.perm_middle hat, ?_, ?_⟩
    · show (regB.step p.1 c.st).1 = (r ++ [pvA p]).flatten
      rw [step_put _ hput, hst]
      simp [pvA]
    · show (c.pend.erase p.1).Perm ((s ++ t).map Prod.fst)
      have h1 : c.pend.Perm (p.1 :: (s ++ t).map Prod.fst) := by
        refine hpd.trans ?_
        rw [List.map_append, List.map_cons, List.map_append]
        exact List.perm_middle
      have := h1.erase p.1
      rwa [List.erase_cons_head] at this
  | perm q hq => exact ⟨r, R, hm, hst, hq.trans hpd⟩

theorem cset_reach {L : List GoString} {P : List PendA} (hP : PendOk L P) {c c' : Cfg}
    (hc : Cset L P c) (hr : PReach regB c c') : Cset L P c' := by
  induction hr with
  | refl => exact hc
  | step hs _ ih => exact ih (cset_silent hP hc hs)

/-- **Fires after all of `L`** are late effects. -/
theorem Mt.tail {L : List GoString} {k : Nat} {P R : List PendA} {r : List GoString}
    (h : Mt L k P r R) : k = L.length → Puts P → ∀ st : service.Reg,
      PReach regB ⟨st, P.map Prod.fst⟩ ⟨st ++ r.flatten, R.map Prod.fst⟩ := by
  induction h with
  | done h =>
    intro _ _ st
    simp only [List.flatten_nil, List.append_nil]
    exact .single (.perm _ _ (h.map _).symm)
  | log hx _ _ =>
    intro hk
    rw [hk, List.getElem?_eq_none (Nat.le_refl _)] at hx
    cases hx
  | @fire k P Q R p r hP' _ _ ih =>
    intro hk hP st
    have hput : p.1.1.1 = true := hP p (hP'.mem_iff.2 List.mem_cons_self)
    have hQ : Puts Q := fun x hx => hP x (hP'.mem_iff.2 (List.mem_cons_of_mem _ hx))
    have e1 : PSilent regB ⟨st, P.map Prod.fst⟩ ⟨st, p.1 :: Q.map Prod.fst⟩ :=
      .perm _ _ (hP'.map Prod.fst).symm
    have e2 : PSilent regB ⟨st, p.1 :: Q.map Prod.fst⟩ ⟨st ++ pvA p, Q.map Prod.fst⟩ := by
      have := PSilent.apply (P := regB) ⟨st, p.1 :: Q.map Prod.fst⟩ p.1 List.mem_cons_self
      simp only [step_put _ hput, List.erase_cons_head] at this
      exact this
    refine .step e1 (.step e2 ?_)
    have := ih hk hQ (st ++ pvA p)
    simpa [List.flatten_cons, List.append_assoc] using this

/-! ## The model's steps from the Go state's configurations -/

theorem pstep_inv {c c₁ : Cfg} {i : HIn} {o : Ans HOut} (h : PStep regB c i o c₁) :
    (o = .ok (regB.step i c.st).2 ∧ c₁ = ⟨(regB.step i c.st).1, c.pend⟩) ∨
    (o = .err ∧ i.1.1 = true ∧ c₁ = ⟨c.st, i :: c.pend⟩) ∨
    (o = .err ∧ i.1.1 = false ∧ c₁ = c) := by
  cases h with
  | ok => exact .inl ⟨rfl, rfl⟩
  | errW hw _ => exact .inr (.inl ⟨rfl, hw, rfl⟩)
  | errR hw _ => exact .inr (.inr ⟨rfl, hw, rfl⟩)
  | obs _ hob _ => exact absurd hob (by simp [regB])

theorem post_iff {L : List GoString} {P : List PendA} {S : PSet service.Reg HIn} (hS : Sim L P S)
    (hP : PendOk L P) (i : HIn) (o : Ans HOut) (c' : Cfg) :
    ppost regB S i o c' ↔ ∃ c c₁, Cset L P c ∧ PStep regB c i o c₁ ∧ PReach regB c₁ c' := by
  constructor
  · rintro ⟨c₀, c, c₁, h0, hr, hs, hr'⟩
    exact ⟨c, c₁, cset_reach hP ((hS c₀).1 h0) hr, hs, hr'⟩
  · rintro ⟨c, c₁, hc, hs, hr'⟩
    exact ⟨c, c, c₁, (hS c).2 hc, .refl _, hs, hr'⟩

/-- The configurations' lists are at most `8 (|L| + |P|)` bytes. -/
theorem cset_size {L : List GoString} {P : List PendA} (hL : ∀ v ∈ L, v.length = elemLen)
    (hP : PendOk L P) {c : Cfg} (hc : Cset L P c) :
    c.st.length ≤ elemLen * (L.length + P.length) := by
  obtain ⟨r, R, hm, hst, -⟩ := hc
  rw [hst, flatten_length r (hm.elems8 hL hP.puts)]
  have := hm.length
  exact Nat.mul_le_mul_left _ (by omega)

/-- `chunks`: `split8`'s pieces. -/
theorem chunks_spec : ∀ (m : Nat) (v : List w8), v.length = elemLen * m →
    ((List.range m).map (fun j => (v.drop (elemLen * j)).take elemLen)).flatten = v ∧
    ∀ x ∈ (List.range m).map (fun j => (v.drop (elemLen * j)).take elemLen), x.length = elemLen := by
  intro m
  induction m with
  | zero =>
    intro v h
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at h
    subst h
    simp
  | succ m ih =>
    intro v h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : (fun j => (v.drop (elemLen * j)).take elemLen) ∘ Nat.succ =
        fun j => ((v.drop elemLen).drop (elemLen * j)).take elemLen := by
      funext j
      simp only [Function.comp_apply, List.drop_drop]
      congr 2
      simp only [elemLen]
      omega
    rw [e]
    obtain ⟨ih1, ih2⟩ := ih (v.drop elemLen) (by rw [List.length_drop, h]; simp only [elemLen]; omega)
    refine ⟨?_, ?_⟩
    · rw [List.flatten_cons, ih1, Nat.mul_zero, List.drop_zero, List.take_append_drop]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [Nat.mul_zero, List.drop_zero, List.length_take, h]
        simp only [elemLen]
        omega
      · exact ih2 x hx

theorem split8P_some {v : GoString} {rr : List GoString} (h : split8P v = some rr) :
    rr.flatten = v ∧ ∀ x ∈ rr, x.length = elemLen := by
  unfold split8P at h
  split at h
  · next hm =>
    injection h with h
    subst h
    exact chunks_spec _ v (by have := Nat.mod_add_div v.length elemLen; omega)
  · cases h

theorem split8P_none {v : GoString} (h : split8P v = none) : v.length % elemLen ≠ 0 := by
  intro h0
  simp [split8P, h0] at h

theorem goMatch_some {L : List GoString} {P : List PendA} {rr L' : List GoString} {P' : List PendA}
    (h : goMatch L P rr = some (L', P')) :
    ∃ P0, matchLoop L 0 P rr = some (L.length, P0) ∧ L' = rr ∧
      P' = P0.map (fun p => (p.1, rr.length)) := by
  unfold goMatch at h
  rcases hm : matchLoop L 0 P rr with _ | ⟨kk, P0⟩ <;> rw [hm] at h
  · cases h
  · simp only at h
    split at h
    · next hkk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨P0, by rw [hkk], rfl, rfl⟩
    · cases h

theorem goMatch_none {L : List GoString} {P : List PendA} {rr : List GoString}
    (h : goMatch L P rr = none) (P0 : List PendA) : matchLoop L 0 P rr ≠ some (L.length, P0) := by
  intro hm
  unfold goMatch at h
  rw [hm] at h
  simp at h

/-- **The model's next set is the Go step's next state's configurations** (or empty when the Go step
refuses), under the size premise. -/
theorem post_eq {k : Nat} {L : List GoString} {P : List PendA} {S : PSet service.Reg HIn}
    (hS : Sim L P S) (hinv : GoInv k L P) (hk : k + 1 < 2 ^ 60) (i : HIn) (o : Ans HOut) :
    (∀ L' P', goStep L P i o = some (L', P') → ∀ c, ppost regB S i o c ↔ Cset L' P' c) ∧
    (goStep L P i o = none → ∀ c, ¬ ppost regB S i o c) := by
  obtain ⟨hPO, hL8, -, -, hLP⟩ := hinv
  have hPO' : PendOk L P := hPO
  have hsz : ∀ c, Cset L P c → c.st.length ≤ outBound := by
    intro c hc
    have := cset_size hL8 hPO' hc
    simp only [elemLen, outBound] at this ⊢
    omega
  cases o with
  | err =>
    cases hput : i.1.1
    · -- an unknown read: nothing changes
      have hg : goStep L P i .err = some (L, P) := by simp [goStep, hput]
      refine ⟨fun L' P' h c => ?_, fun h => by rw [hg] at h; cases h⟩
      rw [hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [post_iff hS hPO' i .err c]
      constructor
      · rintro ⟨c0, c1, hc, hs, hr⟩
        rcases pstep_inv hs with ⟨he, -⟩ | ⟨-, hw, -⟩ | ⟨-, -, rfl⟩
        · cases he
        · rw [hput] at hw; cases hw
        · exact cset_reach hPO' hc hr
      · intro hc
        exact ⟨c, c, hc, .errR c i hput rfl, .refl _⟩
    · -- an unknown put: pending, after all of `L`
      have hg : goStep L P i .err = some (L, P ++ [(i, L.length)]) := by simp [goStep, hput]
      refine ⟨fun L' P' h c => ?_, fun h => by rw [hg] at h; cases h⟩
      rw [hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hPq : PendOk L (P ++ [(i, L.length)]) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hPO' x hx
        · rw [List.mem_singleton] at hx
          subst hx
          exact ⟨hput, Nat.le_refl _⟩
      rw [post_iff hS hPO' i .err c]
      constructor
      · rintro ⟨c0, c1, hc, hs, hr⟩
        rcases pstep_inv hs with ⟨he, -⟩ | ⟨-, -, rfl⟩ | ⟨-, hw, -⟩
        · cases he
        · refine cset_reach hPq ?_ hr
          obtain ⟨r, R, hm, hst, hpd⟩ := hc
          exact ⟨r, (i, L.length) :: R,
            (hm.cons_both (i, L.length)).perm (List.perm_append_singleton _ _).symm, hst, hpd.cons i⟩
        · rw [hput] at hw; cases hw
      · rintro ⟨r, R', hm, hst, hpd⟩
        obtain ⟨r1, r2, R1, rfl, h1, h2⟩ :=
          hm.split_q (List.perm_append_singleton _ _) rfl (Nat.zero_le _)
        refine ⟨⟨r1.flatten, R1.map Prod.fst⟩, ⟨r1.flatten, i :: R1.map Prod.fst⟩,
          ⟨r1, R1, h1, rfl, .refl _⟩, .errW _ i hput rfl, ?_⟩
        have hq : Puts ((i, L.length) :: R1) := by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hput
          · exact (hPO' x (h1.sub x hx)).1
        have ht := h2.tail rfl hq r1.flatten
        rcases c with ⟨st, pd⟩
        simp only at hst hpd
        subst hst
        rw [List.flatten_append]
        exact ht.trans (.single (.perm _ _ hpd))
  | ok o =>
    cases hput : i.1.1
    · -- a read: the list, `match`'s
      have hg : goStep L P i (.ok o) =
          if o.1.1 = false then none else (split8P o.1.2).bind (goMatch L P) := by
        simp [goStep, hput]
      have rpost : ∀ c', ppost regB S i (.ok o) c' ↔
          ∃ c, Cset L P c ∧ o.1 = (true, c.st) ∧ PReach regB c c' := by
        intro c'
        rw [post_iff hS hPO' i (.ok o) c']
        constructor
        · rintro ⟨c0, c1, hc, hs, hr⟩
          rcases pstep_inv hs with ⟨he, hc1⟩ | ⟨he, -⟩ | ⟨he, -⟩
          · rw [step_get _ hput, bndO_of (hsz c0 hc)] at he hc1
            injection he with he
            refine ⟨c0, hc, by rw [he], ?_⟩
            rw [hc1] at hr
            exact hr
          · cases he
          · cases he
        · rintro ⟨c, hc, ho, hr⟩
          rcases c with ⟨st, pd⟩
          have hob : (regB.step i st).2 = o := by
            rw [step_get _ hput, bndO_of (hsz _ hc)]
            exact Subtype.ext ho.symm
          have hos : (regB.step i st).1 = st := by rw [step_get _ hput]
          have hs := PStep.ok (P := regB) ⟨st, pd⟩ i rfl
          simp only [hob, hos] at hs
          exact ⟨⟨st, pd⟩, ⟨st, pd⟩, hc, hs, hr⟩
      by_cases hf : o.1.1 = false
      · rw [hg, if_pos hf]
        refine ⟨(fun _ _ h => by cases h), fun _ c hc => ?_⟩
        obtain ⟨c0, -, ho, -⟩ := (rpost c).1 hc
        rw [ho] at hf
        cases hf
      · rw [hg, if_neg hf]
        have hft : o.1.1 = true := by simpa using hf
        cases hs8 : split8P o.1.2 with
        | none =>
          refine ⟨(fun _ _ h => by cases h), fun _ c hc => ?_⟩
          obtain ⟨c0, ⟨r, R, hm, hst, -⟩, ho, -⟩ := (rpost c).1 hc
          apply split8P_none hs8
          rw [ho, hst, flatten_length r (hm.elems8 hL8 hPO'.puts)]
          simp
        | some rr =>
          obtain ⟨hrr, hrr8⟩ := split8P_some hs8
          simp only [Option.bind_some]
          -- a configuration answering `rr`'s bytes holds a placement of `rr` itself
          have hplace : ∀ c, Cset L P c → o.1 = (true, c.st) →
              ∃ R, Mt L 0 P rr R ∧ c.pend.Perm (R.map Prod.fst) := by
            intro c ⟨r, R, hm, hst, hpd⟩ ho
            have hc : c.st = rr.flatten := by rw [hrr]; exact (congrArg Prod.snd ho).symm
            have : r = rr := flatten_inj r rr (hm.elems8 hL8 hPO'.puts) hrr8 (hst.symm.trans hc)
            subst this
            exact ⟨R, hm, hpd⟩
          cases hgm : goMatch L P rr with
          | none =>
            refine ⟨(fun _ _ h => by cases h), fun _ c hc => ?_⟩
            obtain ⟨c0, hc0, ho, -⟩ := (rpost c).1 hc
            obtain ⟨R, hm, -⟩ := hplace c0 hc0 ho
            obtain ⟨P0, hP0⟩ := matchLoop_complete rr 0 P R hm
            exact goMatch_none hgm P0 hP0
          | some x =>
            obtain ⟨L1, P1⟩ := x
            refine ⟨fun L' P' h c => ?_, fun h => by cases h⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hL1', hP1'⟩ := h
            obtain ⟨P0, hP0, hL1, hP1⟩ := goMatch_some hgm
            rw [← hL1', ← hP1', hL1, hP1]
            have hsound := matchLoop_sound rr 0 P P0 hP0
            have hP0P : ∀ x ∈ P0, x ∈ P := hsound.sub
            have hlate : ∀ p ∈ P0.map (fun p => (p.1, rr.length)), p.2 = rr.length := by
              intro p hp
              obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
              rfl
            have hPok : PendOk rr (P0.map (fun p => (p.1, rr.length))) := by
              intro p hp
              obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
              exact ⟨(hPO' q (hP0P q hq)).1, Nat.le_refl _⟩
            have hfst : (P0.map (fun p => (p.1, rr.length))).map Prod.fst = P0.map Prod.fst := by
              simp [List.map_map, Function.comp_def]
            rw [rpost c]
            constructor
            · rintro ⟨c0, hc0, ho, hr⟩
              refine cset_reach hPok ?_ hr
              obtain ⟨R, hm, hpd⟩ := hplace c0 hc0 ho
              have hst : c0.st = rr.flatten := by rw [hrr]; exact (congrArg Prod.snd ho).symm
              have hv : (R.map pvA).Perm (P0.map pvA) :=
                (List.perm_append_left_iff rr).1 (hm.vals.symm.trans hsound.vals)
              have hR : (R.map Prod.fst).Perm (P0.map Prod.fst) :=
                perm_fst_of_vals R P0 (fun x hx => (hPO' x (hm.sub x hx)).1)
                  (fun x hx => (hPO' x (hP0P x hx)).1) hv
              refine ⟨rr, P0.map (fun p => (p.1, rr.length)),
                Mt.all (L := rr) _ rr 0 List.drop_zero (Nat.zero_le _), hst, ?_⟩
              rw [hfst]
              exact hpd.trans hR
            · rintro ⟨r', R', hm', hst', hpd'⟩
              obtain ⟨r2, rfl, h2⟩ := hm'.late hlate (Nat.zero_le _)
              refine ⟨⟨rr.flatten, P0.map Prod.fst⟩, ⟨rr, P0, hsound, rfl, .refl _⟩, ?_, ?_⟩
              · exact Prod.ext hft hrr.symm
              · have ht := h2.tail rfl hPok.puts rr.flatten
                rw [hfst] at ht
                rcases c with ⟨st, pd⟩
                simp only at hst' hpd'
                subst hst'
                rw [List.drop_zero, List.flatten_append]
                exact ht.trans (.single (.perm _ _ hpd'))
    · -- a known put: its element at the list's end
      have hg : goStep L P i (.ok o) =
          if o.1 = (false, []) then some (L ++ [pendV i], P) else none := by
        simp [goStep, hput]
      have ppost_put : ∀ c', ppost regB S i (.ok o) c' ↔
          ∃ c, Cset L P c ∧ o.1 = (false, []) ∧ PReach regB ⟨c.st ++ pendV i, c.pend⟩ c' := by
        intro c'
        rw [post_iff hS hPO' i (.ok o) c']
        constructor
        · rintro ⟨c0, c1, hc, hs, hr⟩
          rcases pstep_inv hs with ⟨he, hc1⟩ | ⟨he, -⟩ | ⟨he, -⟩
          · rw [step_put _ hput, bndO_put] at he hc1
            injection he with he
            refine ⟨c0, hc, by rw [he], ?_⟩
            rw [hc1] at hr
            exact hr
          · cases he
          · cases he
        · rintro ⟨c, hc, ho, hr⟩
          have hob : (regB.step i c.st).2 = o := by
            rw [step_put _ hput, bndO_put]
            exact Subtype.ext ho.symm
          have hos : (regB.step i c.st).1 = c.st ++ pendV i := by rw [step_put _ hput]
          have hs := PStep.ok (P := regB) c i rfl
          simp only [hob, hos] at hs
          exact ⟨c, _, hc, hs, hr⟩
      by_cases ho : o.1 = (false, [])
      · rw [hg, if_pos ho]
        refine ⟨fun L' P' h c => ?_, fun h => by cases h⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hPv : PendOk (L ++ [pendV i]) P := by
          intro x hx
          obtain ⟨h1, h2⟩ := hPO' x hx
          exact ⟨h1, by simp; omega⟩
        rw [ppost_put c]
        constructor
        · rintro ⟨c0, ⟨r, R, hm, hst, hpd⟩, -, hr⟩
          refine cset_reach hPv (c := ⟨c0.st ++ pendV i, c0.pend⟩)
            ⟨r ++ [pendV i], R, hm.snoc_log, ?_, hpd⟩ hr
          show c0.st ++ pendV i = _
          rw [hst]
          simp
        · rintro ⟨r', R', hm', hst', hpd'⟩
          obtain ⟨r1, r2, R1, rfl, h1, h2⟩ := hm'.split_put (Nat.zero_le _)
          refine ⟨⟨r1.flatten, R1.map Prod.fst⟩, ⟨r1, R1, h1, rfl, .refl _⟩, ho, ?_⟩
          have ht := h2.tail rfl (fun x hx => (hPO' x (h1.sub x hx)).1) (r1.flatten ++ pendV i)
          rcases c with ⟨st, pd⟩
          simp only at hst' hpd'
          subst hst'
          have e : (r1 ++ pendV i :: r2).flatten = r1.flatten ++ pendV i ++ r2.flatten := by
            simp [List.flatten_append, List.append_assoc]
          rw [e]
          exact ht.trans (.single (.perm _ _ hpd'))
      · rw [hg, if_neg ho]
        refine ⟨(fun _ _ h => by cases h), fun _ c hc => ?_⟩
        obtain ⟨-, -, ho', -⟩ := (ppost_put c).1 hc
        exact ho ho'

/-! ## The bracket's start and step -/

theorem sim_init : Sim [] [] (pInit regB) := by
  intro c
  constructor
  · intro h
    rw [show c = ⟨regB.init, []⟩ from h]
    exact ⟨[], [], .done (.refl _), rfl, .refl _⟩
  · rintro ⟨r, R, hm, hst, hpd⟩
    have hrR : r = [] ∧ R = [] := by
      cases hm with
      | done h => exact ⟨rfl, List.nil_perm.1 h⟩
      | log hx _ => simp at hx
      | fire hP _ _ => exact absurd hP.length_eq (by simp)
    obtain ⟨rfl, rfl⟩ := hrR
    show c = ⟨[], []⟩
    rcases c with ⟨st, pd⟩
    simp only [List.flatten_nil, List.map_nil, List.perm_nil] at hst hpd
    rw [hst, hpd]

/-- **The simulation**: on the Go state's set, the model allows `(i, o)` exactly when the Go step
does, and its next set is the Go step's next state's (after `k` steps, `k + 1 < 2 ^ 60`: the size
premise, see the file header). -/
theorem sim_step {k : Nat} {L : List GoString} {P : List PendA} {S : PSet service.Reg HIn}
    (hS : Sim L P S) (hinv : GoInv k L P) (hk : k + 1 < 2 ^ 60) (i : HIn) (o : Ans HOut) :
    ((pSeq regB).step S (i, o)).isSome = (goStep L P i o).isSome ∧
    ∀ L' P' S', goStep L P i o = some (L', P') → (pSeq regB).step S (i, o) = some S' →
      Sim L' P' S' := by
  obtain ⟨hsome, hnone⟩ := post_eq hS hinv hk i o
  cases hg : goStep L P i o with
  | none =>
    have hn : ¬ ∃ c, ppost regB S i o c := fun ⟨c, hc⟩ => hnone hg c hc
    refine ⟨?_, fun _ _ _ h => by cases h⟩
    simp [pSeq, hn]
  | some x =>
    obtain ⟨L', P'⟩ := x
    have hiff := hsome L' P' hg
    have hex : ∃ c, ppost regB S i o c := ⟨_, (hiff _).2 (cset_nonempty L' P')⟩
    refine ⟨by simp [pSeq, hex], ?_⟩
    intro L'' P'' S' hg' hst
    simp only [Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨rfl, rfl⟩ := hg'
    rw [pSeq_step_some hst]
    exact hiff

/-- **The Go step keeps the invariant**, one step more. -/
theorem goStep_ok {k : Nat} {L : List GoString} {P : List PendA} (h : GoInv k L P)
    {i : HIn} {o : Ans HOut} {L' : List GoString} {P' : List PendA}
    (hg : goStep L P i o = some (L', P')) : GoInv (k + 1) L' P' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases o with
  | err =>
    cases hput : i.1.1
    · simp only [goStep, hput, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨h1, h2, by omega, by omega, by omega⟩
    · simp only [goStep, hput, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      refine ⟨?_, h2, by omega, by simp; omega, by simp; omega⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h1 x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨hput, Nat.le_refl _⟩
  | ok o =>
    cases hput : i.1.1
    · simp only [goStep, hput, Bool.false_eq_true, ↓reduceIte] at hg
      split at hg
      · cases hg
      obtain ⟨rr, hs8, hgm⟩ := Option.bind_eq_some_iff.1 hg
      obtain ⟨-, hrr8⟩ := split8P_some hs8
      obtain ⟨P0, hP0, hL', hP'⟩ := goMatch_some hgm
      rw [hL', hP']
      have hm := matchLoop_sound rr 0 P P0 hP0
      have hlen := hm.length
      refine ⟨?_, hrr8, by omega, by simp; omega, by simp; omega⟩
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact ⟨(h1 q (hm.sub q hq)).1, Nat.le_refl _⟩
    · simp only [goStep, hput, ↓reduceIte] at hg
      split at hg
      · simp only [Option.some.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        refine ⟨?_, ?_, by simp; omega, by omega, by simp; omega⟩
        · intro x hx
          obtain ⟨hx1, hx2⟩ := h1 x hx
          exact ⟨hx1, by simp; omega⟩
        · intro v hv
          rcases List.mem_append.1 hv with hv | hv
          · exact h2 v hv
          · rw [List.mem_singleton] at hv
            subst hv
            exact put_len hput
      · cases hg

end pure

end github_com.hashicorp.raft.examples.hraftnet
end Perennial

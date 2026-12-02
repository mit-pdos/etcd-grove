/-
gryff-star (G1.2, notes/epaxos-optimized-quorum-plan.md §14): totality of the wait (Fig. 5 l. 69-79):
`recoveryLB`, `endWait` (`endWait70`, `endWait74`), `checkWaitingPass`, `checkWaitingF`,
`checkWaiting` and `commitAsLeader`; in particular **the fuel `checkWaiting` gives suffices**.

The measure: `wcnt s`, the entries of `waitingRecoveries` whose copy's bookkeeping is waiting. Inside
`checkWaiting` no flag is set and the list only shrinks (`CW`). A nested `checkWaiting()` (from
`endWait`'s l. 76 commit) runs after the entry it serves was un-waited, so with the list no longer and
one waiting entry fewer; a further pass runs after an entry was dropped, so with the list one shorter.
`|waitingRecoveries| + wcnt + 1` fuel suffices (`cwF_ok`), and `checkWaiting` gives `(L + 1)^2 + 1`.
-/
module

public import GryffStar.Proof.gryff.PureT.EpLeader

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

theorem setInst_self (s : RState) (q i : w32) (c : Copy) : (s.setInst q i c).inst q i = some c := by
  simp

/-! ## Counting -/

/-- The waiting entries of the waiting list. -/
def wcnt (s : RState) : Nat := s.waitingRecoveries.countP (wB s)

theorem countP_mono' {α : Type} {p p' : α → Bool} :
    ∀ {L : List α}, (∀ x ∈ L, p' x = true → p x = true) → L.countP p' ≤ L.countP p
  | [], _ => by simp
  | a :: L, h => by
    have ih := countP_mono' (L := L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    have ha := h a List.mem_cons_self
    cases hp' : p' a <;> cases hp : p a <;> simp_all <;> omega

theorem countP_lt' {α : Type} {p p' : α → Bool} :
    ∀ {L : List α}, (∀ x ∈ L, p' x = true → p x = true) → ∀ e ∈ L, p e = true → p' e = false →
      L.countP p' < L.countP p
  | [], _, e, he, _, _ => by cases he
  | a :: L, h, e, he, hp, hp' => by
    have hm := countP_mono' (L := L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    rcases List.mem_cons.1 he with rfl | he
    · rw [hp, hp']; simp; omega
    · have ih := countP_lt' (L := L) (fun x hx => h x (List.mem_cons_of_mem _ hx)) e he hp hp'
      have ha := h a List.mem_cons_self
      cases hq' : p' a <;> cases hq : p a <;> simp_all <;> omega

/-! ## `recoveryLB` -/

/-- `recoveryLB(q, i, b)` on an instance some replica created: a bookkeeping returned is the copy's,
the state unchanged. -/
theorem recoveryLB_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} (hb : InstB (Pf st) q i) (b : w32) :
    Ok (recoveryLB s q i b) (fun res => Good st r res.1 ∧ CW s res.1 ∧
      ∀ lb, res.2 = some lb → res.1 = s ∧ ∃ c, s.inst q i = some c ∧ c.lb = some lb) := by
  unfold recoveryLB
  rw [hb.inBox hI]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  split
  · next c hc =>
    split
    · next lb hlb =>
      split
      · exact Ok.ret ⟨hG, CW.refl s, fun lb h => by cases h⟩
      · split
        · obtain ⟨-, hcok⟩ := hG.copy hc
          have hLB := hcok.lb lb hlb
          refine Ok.ret ⟨hG.setC hc hcok.cmds rfl rfl (fun l h => ?_) (pl_lb hlb rfl rfl),
            CW.setInst hc (fun h => by simp [cwB] at h), fun lb h => by cases h⟩
          simp only [Option.some.injEq] at h; subst h
          exact LBok.of hLB rfl hLB.cmds rfl rfl
        · exact Ok.ret ⟨hG, CW.refl s, fun lb' h => by
            simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, c, hc, hlb⟩⟩
    · exact Ok.ret ⟨hG, CW.refl s, fun lb h => by cases h⟩
  · exact Ok.ret ⟨hG, CW.refl s, fun lb h => by cases h⟩

/-! ## `endWait` -/

theorem endWait70_ok {s : RState} {q i : w32} :
    ∀ (l : List (w32 × w32 × w32)) (all : Bool), InvOk l → Ok (endWait70 s q i l all) (fun _ => True)
  | [], _, _ => Ok.ret trivial
  | (oq, oi, x) :: rest, all, h => by
    have hb : inBox oq oi = true := h (oq, oi, x) List.mem_cons_self
    have h' : InvOk rest := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [endWait70, hb, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · exact endWait70_ok rest _ h'
    · split
      · exact endWait70_ok rest _ h'
      · split
        · exact Ok.ret trivial
        · exact endWait70_ok rest _ h'

theorem endWait74_ok {s : RState} :
    ∀ (l : List (w32 × w32 × w32)), InvOk l → Ok (endWait74 s l) (fun _ => True)
  | [], _ => Ok.ret trivial
  | (oq, oi, x) :: rest, h => by
    have hb : inBox oq oi = true := h (oq, oi, x) List.mem_cons_self
    have h' : InvOk rest := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [endWait74, hb, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · split
      · exact Ok.ret trivial
      · exact endWait74_ok rest h'
    · exact endWait74_ok rest h'

/-- What `endWait`'s nested `checkWaiting()` is given: run from a valid state after the entry was
un-waited, it is `.ok` with `GO` and keeps `CW`. -/
def CwSpec (st : Fin nR → RState) (r : Fin nR) (s : RState) (q i : w32) (cw : RState → StepRes) :
    Prop :=
  ∀ s', Good st r s' → CW s s' → wB s' (q, i) = false → Ok (cw s') (fun res => GO st r res ∧ CW s' res.1)

/-- `endWait(q, i)` on the leader's copy `c` with its bookkeeping `lb`. -/
theorem endWait_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} {lb : LB} (hc : s.inst q i = some c)
    (hlb : c.lb = some lb) {cw : RState → StepRes} (hcw : CwSpec st r s q i cw) :
    Ok (endWait cw s q i) (fun res => ∀ x, res = some x → GO st r x ∧ CW s x.1) := by
  obtain ⟨hb, hcok⟩ := hG.copy hc
  have hLB := hcok.lb lb hlb
  simp only [endWait, hc, hlb]
  split
  · next x hx =>
    have hxm : x ∈ lb.prepareReplies := List.mem_of_mem_drop (List.mem_of_find?_eq_some hx)
    have hxok := hLB.reps x hxm
    split
    · rw [modLB_of hc]
      have hG1 : Good st r (s.setInst q i { c with lb := c.lb.map (fun lb => { lb with cmds := x.cmds, seq := x.seq, deps := x.deps, base := x.base }) }) :=
        hG.setC hc hcok.cmds rfl rfl (fun l h => by
          simp only [hlb, Option.map_some, Option.some.injEq] at h; subst h
          exact LBok.of hLB rfl hxok.1 rfl rfl) (by simp [pl, hlb])
      have hCW1 := CW.setInst (s := s) (c' := { c with lb := c.lb.map (fun lb => { lb with
          cmds := x.cmds, seq := x.seq, deps := x.deps, base := x.base }) }) hc
        (fun h => by simpa [cwB, hlb] using h)
      apply Ok.bind
      refine (commitAsLeader0_ok hI hG1 (setInst_self _ _ _ _) (by show Option.map _ c.lb = _; rw [hlb]; rfl)).mono ?_
      rintro ⟨s2, o1⟩ ⟨hGO2, hCW2, hw2⟩
      apply Ok.bind
      refine (hcw s2 hGO2.1 (hCW1.trans hCW2) hw2).mono ?_
      rintro ⟨s3, o2⟩ ⟨hGO3, hCW3⟩
      refine Ok.ret (fun y hy => ?_)
      simp only [Option.some.injEq] at hy; subst hy
      exact ⟨GO.append hGO2.2 hGO3, (hCW1.trans hCW2).trans hCW3⟩
    · split
      · apply Ok.bind
        refine (acceptAsLeader_ok hI hG hc hlb hxok.1 _ _ _).mono ?_
        rintro y ⟨hGO, hCW, -⟩
        refine Ok.ret (fun z hz => ?_)
        simp only [Option.some.injEq] at hz; subst hz; exact ⟨hGO, hCW⟩
      · apply Ok.bind
        refine (acceptNop_ok hI hG hc hlb).mono ?_
        rintro y ⟨hGO, hCW, -⟩
        refine Ok.ret (fun z hz => ?_)
        simp only [Option.some.injEq] at hz; subst hz; exact ⟨hGO, hCW⟩
  · apply Ok.bind
    refine (endWait70_ok (s := s) (q := q) (i := i) lb.inv true hLB.inv).mono ?_
    rintro ⟨found, allR⟩ -
    split
    · apply Ok.bind
      refine (acceptNop_ok hI hG hc hlb).mono ?_
      rintro y ⟨hGO, hCW, -⟩
      refine Ok.ret (fun z hz => ?_)
      simp only [Option.some.injEq] at hz; subst hz; exact ⟨hGO, hCW⟩
    · split
      · apply Ok.bind
        refine (acceptAsLeader_ok hI hG hc hlb hLB.cmds _ _ _).mono ?_
        rintro y ⟨hGO, hCW, -⟩
        refine Ok.ret (fun z hz => ?_)
        simp only [Option.some.injEq] at hz; subst hz; exact ⟨hGO, hCW⟩
      · apply Ok.bind
        refine (endWait74_ok (s := s) lb.inv hLB.inv).mono ?_
        rintro b -
        split
        · apply Ok.bind
          refine (acceptNop_ok hI hG hc hlb).mono ?_
          rintro y ⟨hGO, hCW, -⟩
          refine Ok.ret (fun z hz => ?_)
          simp only [Option.some.injEq] at hz; subst hz; exact ⟨hGO, hCW⟩
        · exact Ok.ret (fun z hz => by cases hz)


/-! ## The pass and `checkWaitingF` -/

/-- A pass's postcondition over the rest `rest` of its list, from state `s`. -/
def PassQ (st : Fin nR → RState) (r : Fin nR) (s : RState) (rest : List (w32 × w32))
    (res : RState × List Out × List (w32 × w32) × Bool) : Prop :=
  GO st r (res.1, res.2.1) ∧ CW s res.1 ∧ res.2.2.1.Sublist rest ∧
    (res.2.2.2 = true → res.2.2.1.length < rest.length)

theorem sub_countP_le {α : Type} (p : α → Bool) {l1 l2 : List α} (h : l1.Sublist l2) :
    l1.countP p ≤ l2.countP p := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.countP_cons]; split <;> omega
  | cons_cons a _ ih => simp only [List.countP_cons]; split <;> omega

/-- One pass of `checkWaiting` over the list `L` it captured (`L` = the waiting list of `s0`), from
the rest `rest` of `L` at state `s`. `hcw`: the nested `checkWaiting()`'s fuel `f` suffices for any
valid state within the bound. -/
theorem pass_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {cw : RState → StepRes} {f : Nat}
    {L : List (w32 × w32)} {s0 : RState}
    (hcw : ∀ s', Good st r s' → s'.waitingRecoveries.length + wcnt s' + 1 ≤ f →
      Ok (cw s') (fun res => GO st r res ∧ CW s' res.1))
    (hf : L.length + L.countP (wB s0) ≤ f) (hL : ∀ e ∈ L, (s0.inst e.1 e.2).isSome) :
    ∀ (rest : List (w32 × w32)) (s : RState), (∀ e ∈ rest, e ∈ L) → Good st r s → CW s0 s →
      s.waitingRecoveries.Sublist L → Ok (checkWaitingPass cw s rest) (PassQ st r s rest)
  | [], s, _, hG, _, _ => Ok.ret ⟨⟨hG, by simp⟩, CW.refl s, List.Sublist.slnil, by simp⟩
  | (q, i) :: rest, s, hrest, hG, hCW0, hsub => by
    have hmem : (q, i) ∈ L := hrest _ List.mem_cons_self
    have hrest' : ∀ e ∈ rest, e ∈ L := fun e he => hrest e (List.mem_cons_of_mem _ he)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hCW0.keep q i (hL _ hmem))
    obtain ⟨hb, hcok⟩ := hG.copy hc
    have hnext : ∀ (s' : RState) (o : List Out) (keep pr : Bool), Good st r s' → CW s s' →
        (∀ x ∈ o, OutE (Pf st) x) → (keep = true → pr = false) →
        Ok (do
            let (s2, o2, still, p) ← checkWaitingPass cw s' rest
            return (s2, o ++ o2, (if keep then [(q, i)] else []) ++ still, pr || p))
          (PassQ st r s ((q, i) :: rest)) := by
      intro s' o keep pr hG' hCW' ho hk
      apply Ok.bind
      refine (pass_ok hI hcw hf hL rest s' hrest' hG' (hCW0.trans hCW') (hCW'.sub.trans hsub)).mono ?_
      rintro ⟨s2, o2, still, p⟩ ⟨hGO2, hCW2, hs2, hp2⟩
      simp only [] at hGO2 hCW2 hs2 hp2
      refine Ok.ret ⟨GO.append ho hGO2, hCW'.trans hCW2, ?_, ?_⟩
      · cases keep
        · exact List.Sublist.cons _ hs2
        · exact List.Sublist.cons₂ _ hs2
      · intro hp
        have hl := hs2.length_le
        cases keep
        · simp only [Bool.false_eq_true, if_false, List.nil_append, List.length_cons]; omega
        · have := hk rfl; subst this
          simp only [Bool.false_or] at hp
          have := hp2 hp
          simp only [if_true, List.singleton_append, List.length_cons]; omega
    simp only [checkWaitingPass, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false, hc]
    split
    · exact hnext s [] false true hG (CW.refl s) (by simp) (by simp)
    · next lb hlb =>
      split
      · exact hnext s [] false true hG (CW.refl s) (by simp) (by simp)
      · next hw =>
        have hw' : lb.waiting = true := by simpa using hw
        have hwB : wB s (q, i) = true := by simp [wB, hc, cwB, hlb, hw']
        apply Ok.bind
        refine (recoveryLB_ok hI hG hb lb.ballot).mono ?_
        rintro ⟨s1, r1⟩ ⟨hG1, hCW1, hr1⟩
        split
        · exact hnext s1 [] false true hG1 hCW1 (by simp) (by simp)
        · next lb1 heq =>
          obtain ⟨rfl, c1, hc1, hlb1⟩ := hr1 lb1 heq
          have hspec : CwSpec st r s1 q i cw := by
            intro s' hG' hCW' hw2
            refine hcw s' hG' ?_
            have hsub' : s'.waitingRecoveries.Sublist L := hCW'.sub.trans hsub
            have h1 := hsub'.length_le
            have h2 := sub_countP_le (wB s') hsub'
            have h3 := countP_lt' (p := wB s0) (p' := wB s') (L := L)
              (fun x _ h => (hCW0.trans hCW').wm x h) (q, i) hmem (hCW0.wm _ hwB) hw2
            unfold wcnt; omega
          apply Ok.bind
          refine (endWait_ok hI hG1 hc1 hlb1 hspec).mono ?_
          intro res hres
          split
          · next s2 o =>
            obtain ⟨hGO2, hCW2⟩ := hres _ rfl
            exact hnext s2 o false true hGO2.1 hCW2 hGO2.2 (by simp)
          · exact hnext s1 [] true false hG1 (CW.refl s1) (by simp) (fun _ => rfl)

/-- **`checkWaitingF`'s fuel suffices**: `|waitingRecoveries| + wcnt + 1`. -/
theorem cwF_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) :
    ∀ (f : Nat) (s : RState), Good st r s → s.waitingRecoveries.length + wcnt s + 1 ≤ f →
      Ok (checkWaitingF f s) (fun res => GO st r res ∧ CW s res.1)
  | 0, s, _, h => by omega
  | f + 1, s, hG, hf => by
    simp only [checkWaitingF]
    apply Ok.bind
    refine (pass_ok hI (cw := checkWaitingF f) (f := f) (L := s.waitingRecoveries) (s0 := s)
      (fun s' hG' hb' => cwF_ok hI f s' hG' hb') (by unfold wcnt at hf; omega)
      (fun e he => hG.si.wr e he) s.waitingRecoveries s (fun e he => he) hG (CW.refl s)
      (List.Sublist.refl _)).mono ?_
    rintro ⟨s1, outs, still, progress⟩ ⟨hGO1, hCW1, hst, hpr⟩
    simp only [] at hGO1 hCW1 hst hpr
    have hW : ∀ e ∈ still, (s1.inst e.1 e.2).isSome :=
      fun e he => hCW1.keep _ _ (hG.si.wr e (hst.subset he))
    have hG2 := hGO1.1.setWR hW
    have hCW2 : CW s { s1 with waitingRecoveries := still } :=
      ⟨hCW1.keep, fun e h => hCW1.wm e h, hst⟩
    split
    · next hp =>
      apply Ok.bind
      refine (cwF_ok hI f _ hG2 ?_).mono ?_
      · have h1 := hpr hp
        have h2 := sub_countP_le (wB s1) hst
        have h3 : s.waitingRecoveries.countP (wB s1) ≤ s.waitingRecoveries.countP (wB s) :=
          countP_mono' (fun x _ h => hCW1.wm x h)
        unfold wcnt at hf ⊢
        show still.length + still.countP (wB s1) + 1 ≤ f
        omega
      · rintro ⟨s3, o2⟩ ⟨hGO3, hCW3⟩
        exact Ok.ret ⟨GO.append hGO1.2 hGO3, hCW2.trans hCW3⟩
    · exact Ok.ret ⟨⟨hG2, hGO1.2⟩, hCW2⟩

theorem sq_bound (n w : Nat) (h : w ≤ n) : n + w + 1 ≤ (n + 1) ^ 2 + 1 := by
  have e : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [e]
  generalize n * n = m
  omega

/-- **`checkWaiting()` is total** from any valid state. -/
theorem checkWaiting_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) : Ok (checkWaiting s) (fun res => GO st r res ∧ CW s res.1) := by
  unfold checkWaiting
  refine cwF_ok hI _ s hG ?_
  unfold wcnt
  exact sq_bound _ _ List.countP_le_length

/-- `commitAsLeader(q, i)` on the leader's copy `c` with its bookkeeping `lb`. -/
theorem commitAsLeader_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} {lb : LB} (hc : s.inst q i = some c)
    (hlb : c.lb = some lb) : Ok (commitAsLeader s q i) (fun res => GO st r res ∧ CW s res.1) := by
  unfold commitAsLeader
  apply Ok.bind
  refine (commitAsLeader0_ok hI hG hc hlb).mono ?_
  rintro ⟨s1, o1⟩ ⟨hGO1, hCW1, -⟩
  apply Ok.bind
  refine (checkWaiting_ok hI hGO1.1).mono ?_
  rintro ⟨s2, o2⟩ ⟨hGO2, hCW2⟩
  exact Ok.ret ⟨GO.append hGO1.2 hGO2, hCW1.trans hCW2⟩

end Perennial.gryff.pure.tot

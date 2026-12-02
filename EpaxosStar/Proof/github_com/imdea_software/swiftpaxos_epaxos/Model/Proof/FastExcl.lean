/-
**`FX`** (Safe.lean) of every reachable system: a fast commit of `x` is `x.q`'s commit at its initial
ballot `x.q`, and `x.q` never accepts `x` at `x.q` (the fast and the slow path exclude each other).

`FXI S`: after a fast commit of `x`, `x.q` logged `committed x x.q v`, its bookkeeping of `x` is
One's `Held` at `x.q` (`lastTriedBallot ≥ x.q`, decided if `= x.q`), and it has no own acceptance at
`(x, x.q)`. The step uses One's per-block `OKBu` twice (`keep`): with the pair `(x, x.q)` added to
the replica's own acceptances under two different values, a block that accepted at `(x, x.q)` would
give both values to its acceptance (`Uniq`). A new fast commit finds its bookkeeping PREACCEPTED at
`x.q`, so no own acceptance before it (`Held`), and leaves it COMMITTED at `x.q`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Safe

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace FXP

open _root_.Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.One

/-- Two different values. -/
def v1 : Val C := ⟨[], 0, []⟩
def v2 : Val C := ⟨[], 1, []⟩

theorem v12 : (v1 : Val C) ≠ v2 := by
  intro h
  have := congrArg Val.seq h
  simp [v1, v2] at this

/-- No acceptance at `(x, b)` in `E`. -/
def NoAt (E : List (InstId × Int × Val C)) (x : InstId) (b : Int) : Prop := ∀ w, (x, b, w) ∉ E

/-- **A block keeps a held pair with no acceptance**, and accepts nothing there. -/
theorem keep {U : Prop} {τ : RState C} {p : RState C × List (Out C)} (hk : OKBu U τ p) (hu : U)
    {E : List (InstId × Int × Val C)} (hE : OSt E τ) {x : InstId} {b : Int} (hH : Held τ x b)
    (hn : NoAt E x b) : Held p.1 x b ∧ ∀ w, Out.ev (.accepted x b w) ∈ p.2 → False := by
  have h1 := hk.1 _ (hE.add (v := v1) (fun w hw => hn w hw) hH) hu
  have h2 := hk.1 _ (hE.add (v := v2) (fun w hw => hn w hw) hH) hu
  refine ⟨h1.2.2 x b v1 (by simp), fun w hw => ?_⟩
  have hw' := mem_accs.mpr hw
  have e1 := h1.2.1 x b w v1 (List.mem_append_right _ hw') (by simp)
  have e2 := h2.2.1 x b w v2 (List.mem_append_right _ hw') (by simp)
  exact v12 (e1.symm.trans e2)

/-- The invariant. -/
def FXI (S : Sys C) : Prop :=
  ∀ x v, fastCommitted S x v → evAt S x.q (.committed x (x.q : Int) v) ∧
    Held (S.rs x.q) x x.q ∧ NoAt (ownAccs S x.q) x x.q

theorem ownB_self {q : Nat} (h : q < nR) : ownB q (q : Int) := by
  unfold ownB; exact Int.emod_eq_of_lt (by omega) (by omega)

theorem fx_of {S : Sys C} (hR : Reachable S) (h : FXI S) : Safe.FX S := by
  intro x v hf
  obtain ⟨hc, -, hn⟩ := h x v hf
  exact ⟨hc, fun w hw => hn w (mem_ownAccs.mpr ⟨hw,
    ownB_self (ev_replica_lt (p := x.q) (e := .fastCommit x v) hR hf)⟩)⟩

/-- A step of replica `i` keeps `FXI`, given: an old fast commit of `i`'s stays held with no new
acceptance, and a new one (in the outputs) comes with its commit at `x.q`, held, no acceptance at
`(x, x.q)` in the outputs, none before. -/
theorem FXI.apply {S T : Sys C} (hI : FXI S) (hTe : T.evs = S.evs) (hTr : T.rs = S.rs)
    (i : Nat) (σ : RState C) (os : List (Out C))
    (hold : ∀ x, x.q = i → Held (S.rs x.q) x x.q → NoAt (ownAccs S x.q) x x.q →
      Held σ x x.q ∧ ∀ w, Out.ev (.accepted x (x.q : Int) w) ∈ os → False)
    (hnew : ∀ x v, Out.ev (.fastCommit x v) ∈ os → x.q = i →
      (∃ b, Out.ev (.committed x b v) ∈ os ∧ b = x.q) ∧ Held σ x x.q ∧
      (∀ w, Out.ev (.accepted x (x.q : Int) w) ∈ os → False) ∧ NoAt (ownAccs S x.q) x x.q) :
    FXI (T.apply i σ os) := by
  intro x v hf
  unfold fastCommitted evAt at hf
  have hown : (∀ w, Out.ev (.accepted x (x.q : Int) w) ∈ os → False) →
      NoAt (ownAccs S x.q) x x.q → NoAt (ownAccs (T.apply i σ os) x.q) x x.q := by
    intro hno hN w hw
    rw [mem_ownAccs, apply_evs_mem] at hw
    obtain ⟨hw | ⟨-, hw⟩, hb⟩ := hw
    · rw [hTe] at hw; exact hN w (mem_ownAccs.mpr ⟨hw, hb⟩)
    · exact hno w hw
  have hrs : x.q = i → (T.apply i σ os).rs x.q = σ := fun h => by
    rw [Sys.apply_rs, h, upd_same]
  rcases apply_evs_mem.mp hf with h0 | ⟨hi, ho⟩
  · rw [hTe] at h0
    obtain ⟨hc, hH, hN⟩ := hI x v h0
    refine ⟨apply_evs_mem.mpr (Or.inl (by rw [hTe]; exact hc)), ?_⟩
    by_cases hxi : x.q = i
    · obtain ⟨hH', hno⟩ := hold x hxi hH hN
      exact ⟨by rw [hrs hxi]; exact hH', hown hno hN⟩
    · refine ⟨?_, fun w hw => ?_⟩
      · simp only [Sys.apply_rs, upd_other _ _ _ _ hxi, hTr]; exact hH
      · rw [mem_ownAccs, apply_evs_mem] at hw
        obtain ⟨hw | ⟨hq, -⟩, hb⟩ := hw
        · rw [hTe] at hw; exact hN w (mem_ownAccs.mpr ⟨hw, hb⟩)
        · exact hxi hq
  · obtain ⟨⟨b, hcb, hb⟩, hH, hno, hN⟩ := hnew x v ho hi
    subst hb
    exact ⟨apply_evs_mem.mpr (Or.inr ⟨hi, hcb⟩), by rw [hrs hi]; exact hH, hown hno hN⟩

/-- A step of an `OKB` block with no fast commit. -/
theorem FXI.apply_okb {S T : Sys C} (hI : FXI S) (hO : OneInv S) (hTe : T.evs = S.evs)
    (hTr : T.rs = S.rs) (i : Nat) {p : RState C × List (Out C)} (hk : OKB (S.rs i) p)
    (hnf : NF p.2) : FXI (T.apply i p.1 p.2) :=
  hI.apply hTe hTr i p.1 p.2
    (fun x hxq hH hN => by subst hxq; exact keep hk trivial (hO.st _) hH hN)
    (fun x v ho _ => absurd ho (hnf.not_mem x v))

/-! ## The fast path -/

theorem held_set (σ : RState C) (x : InstId) (r : InstRec C) (lb : LbRec C) (hl : r.lb = some lb)
    (h1 : lb.lastTriedBallot = x.q) (h2 : stACCEPTED ≤ lb.status) : Held (σ.setInst x r) x x.q :=
  ⟨r, lb, by simp [RState.setInst], hl, by rw [h1]; exact Int.le_refl _, fun _ => h2⟩

/-- `committedHere` then `checkWaiting` from a state holding `(x, x.q)`. -/
theorem fast_tail {E : List (InstId × Int × Val C)} {σf : RState C} (hE : OSt E σf) (x : InstId)
    (alive : Nat → Bool) (hH : Held σf x x.q) (hn : NoAt E x x.q) (pre : List (Out C))
    (hpre : ∀ w, Out.ev (.accepted x (x.q : Int) w) ∉ pre) (lb : LbRec C) :
    Held (checkWaiting (committedHere σf x).1 alive).1 x x.q ∧
    ∀ w, Out.ev (.accepted x (x.q : Int) w) ∈ pre ++ (committedHere σf x).2 ++
      (checkWaiting (committedHere σf x).1 alive).2 ++
      bcastCommitOf (checkWaiting (committedHere σf x).1 alive).1 alive x lb → False := by
  have hk : OKB σf (checkWaiting (committedHere σf x).1 alive) :=
    OKBu.ofT (fun E he _ => committedHere_st he x) (checkWaiting_okb _ alive)
  obtain ⟨hH', hno⟩ := keep hk trivial hE hH hn
  refine ⟨hH', fun w hw => ?_⟩
  simp only [List.mem_append] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · exact hpre w hw
  · exact absurd (committedHere_plain _ _ _ hw).acc (by simp [accOf])
  · exact hno w hw
  · exact absurd (plain_bcastCommitOf _ _ _ _ _ hw).acc (by simp [accOf])

/-- What a new fast commit of `x` with `v` in a block's outputs comes with. -/
def FXo (E : List (InstId × Int × Val C)) (x : InstId) (v : Val C) (p : RState C × List (Out C)) :
    Prop :=
  Out.ev (.fastCommit x v) ∈ p.2 →
    (∃ b, Out.ev (.committed x b v) ∈ p.2 ∧ b = x.q) ∧ Held p.1 x x.q ∧
    (∀ w, Out.ev (.accepted x (x.q : Int) w) ∈ p.2 → False) ∧ NoAt E x x.q

theorem hPreAcceptReply_fx (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply)
    {E : List (InstId × Int × Val C)} (hE : OSt E τ) (x : InstId) (v : Val C) :
    FXo E x v (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · intro ho; cases ho
  · rename_i r hr
    split
    · intro ho; cases ho
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by rw [bumpRecv_inst]; exact hr
      dsimp only
      split
      · intro ho; cases ho
      split
      · intro ho; cases ho
      rename_i hg2
      have hβ : lb.lastTriedBallot = (m.x.q : Int) := by simpa [isInitialBallot] using hg2
      split
      · intro ho; cases ho
      split
      · intro ho; cases ho
      split
      · intro ho; cases ho
      rename_i hc5
      have hst : lb.status ≠ stNONE ∧ lb.status < stACCEPTED := by
        simp only [stPREACCEPTED, stPREACCEPTED_EQ, stNONE, stACCEPTED, ne_eq] at hc5 ⊢; omega
      have hN : NoAt E m.x m.x.q := by
        intro w hw
        obtain ⟨r1, lb1, f1, f2, -, f4⟩ := hE.2.2 _ _ _ hw
        rw [hr] at f1; cases f1; rw [hlb] at f2; cases f2
        exact absurd hst.2 (Nat.not_lt.mpr (f4 hβ))
      split
      · intro ho
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        all_goals first
          | (cases ho; done)
          | exact absurd ho (NF.not_mem (committedHere_nf _ _) _ _)
          | exact absurd ho (NF.not_mem (checkWaiting_nf _ _) _ _)
          | exact absurd ho (NF.not_mem (nf_sendAll _ _) _ _)
          | skip
        simp only [Out.ev.injEq, Ev.fastCommit.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        refine ⟨⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_self ..))), hβ⟩, (fast_tail (E := E) ?fo1 m.x alive ?fh1 hN [] (fun _ h => by cases h)
          lb).1, (fast_tail (E := E) ?fo2 m.x alive ?fh2 hN _ (fun w hw => by simp at hw) _).2, hN⟩
        case fo1 | fo2 =>
          exact (hE.bumpRecv _).setInst_lb hr' hlb _ _ (by rfl) (by rfl)
            (fun _ => by exact acc_le_comm) (fun hf => absurd (hE.1 _ _ _ hr hlb (by exact hf)) hst.1)
        case fh1 | fh2 => exact held_set _ _ _ _ rfl hβ acc_le_comm
      split
      · intro ho
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · cases ho
        · exact absurd ho (NF.not_mem (nf_sendAll _ _) _ _)
      · intro ho; cases ho

/-! ## The step -/

theorem fxi_step {S S' : Sys C} (hR : Reachable S) (hI : FXI S) (hs : Step S S') : FXI S' := by
  have hO := oneInv_reachable S hR
  have hN := namesInv_reachable S hR
  have hB := balInv_reachable S hR
  have hBl := ballotInv_reachable S hR
  have hSf := selfInv_reachable S hR
  have hOw := ownInv_reachable S hR
  cases hs with
  | propose i alive props hi _ _ =>
    have hfresh : (S.rs i).inst ⟨(S.rs i).id, ((S.rs i).crtInstance (S.rs i).id + 1).toNat⟩ =
        none := by
      rw [hN.id i]
      have hl := hN.low i i
      exact ownRowFresh_reachable S hR i _ hi (by omega)
    exact hI.apply_okb hO rfl rfl i (hPropose_okb _ alive props hfresh)
      (hPropose_nf (S.rs i) alive props)
  | deliver fr to alive m rest hto hnet =>
    have hsent : (fr, to, m) ∈ S.sent :=
      hBl.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have okb : ∀ {p : RState C × List (Out C)}, OKB (S.rs to) p → NF p.2 →
        FXI (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to p.1 p.2) :=
      fun hk hnf => hI.apply_okb (T := { S with net := upd S.net fr (upd (S.net fr) to rest) })
        hO rfl rfl to hk hnf
    show FXI (({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C).apply to
      (hMsg (S.rs to) alive m).1 (hMsg (S.rs to) alive m).2)
    cases m with
    | prepare pm => exact okb (hPrepare_okb _ pm) (hPrepare_nf _ pm)
    | prepareReply pm => exact okb (hPrepareReply_okb _ alive pm) (hPrepareReply_nf _ alive pm)
    | preAccept pm => exact okb (hPreAccept_okb _ pm) (hPreAccept_nf _ pm)
    | preAcceptReply pm =>
      refine hI.apply (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl rfl to _ _
        (fun x hxq hH hN' => by subst hxq; exact keep (hPreAcceptReply_okb _ alive pm) trivial (hO.st _) hH hN')
        (fun x v ho hxq => by subst hxq; exact hPreAcceptReply_fx _ alive pm (hO.st _) x v ho)
    | accept am =>
      have hob : ownB fr am.ballot := hOw.msg fr to _ am.ballot hsent rfl
      have hne : fr ≠ to := (hSf.msg fr to _ hsent).1
      refine hI.apply (T := { S with net := upd S.net fr (upd (S.net fr) to rest) }) rfl rfl to _ _
        (fun x hxq hH _ => ⟨?_, fun w hw => ?_⟩)
        (fun x v ho _ => absurd ho ((hAccept_nf _ am).not_mem x v))
      · subst hxq
        have h1 : OSt ([] ++ [(x, (x.q : Int), (v1 : Val C))]) (S.rs x.q) :=
          (OSt.sub (hO.st x.q) (fun _ h => by cases h)).add (fun _ h => by cases h) hH
        exact (hAccept_st h1 am).2.2 x x.q v1 (by simp)
      · subst hxq
        rcases hAccept_outs (S.rs x.q) am _ hw with hp | hp
        · exact absurd hp.acc (by simp [accOf])
        · simp only [Out.ev.injEq, Ev.accepted.injEq] at hp
          obtain ⟨-, hb, -⟩ := hp
          rw [← hb] at hob
          exact hne (ownB_unique hob (ownB_self hto))
    | acceptReply am => exact okb (hAcceptReply_okb _ alive am) (hAcceptReply_nf _ alive am)
    | commit am => exact okb (hCommit_okb _ alive am) (hCommit_nf _ alive am)
    | validate am => exact okb (hValidate_okb _ am) (hValidate_nf _ am)
    | validateOK vm => exact okb (hValidateOK_okb _ alive vm) (hValidateOK_nf _ alive vm)
    | waiting w => exact okb (hWaiting_okb _ alive w) (hWaiting_nf _ alive w)
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ =>
    exact hI.apply_okb hO rfl rfl i (hRecover_okb _ (hB.st i) alive x) (hRecover_nf (S.rs i) alive x)
  | beLeader i _ =>
    intro x v hf
    obtain ⟨hc, hH, hn⟩ := hI x v hf
    refine ⟨hc, ?_, hn⟩
    show Held (upd S.rs i { S.rs i with isLeader := true } x.q) x x.q
    rw [upd_apply]
    split
    · rename_i h; subst h; exact hH
    · exact hH

theorem fxi_init (t : Bool) : FXI (Sys.init (C := C) t) := by
  intro x v h
  simp [fastCommitted, Sys.init, evAt] at h

theorem fxi_reachable : ∀ S : Sys C, Reachable S → FXI S :=
  reachable_induction _ fxi_init (fun _ _ hR hI hs => fxi_step hR hI hs)

end FXP

/-- **`FX` of every reachable system** (Safe.lean): a fast commit is `x.q`'s commit at `x.q`, and
`x.q` never accepted `x` at `x.q`. -/
theorem fx_reachable (S : Sys C) (hR : Reachable S) : Safe.FX S :=
  FXP.fx_of hR (FXP.fxi_reachable S hR)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

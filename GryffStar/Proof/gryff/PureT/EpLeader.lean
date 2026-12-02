/-
gryff-star (G1.2, notes/epaxos-optimized-quorum-plan.md §14): totality of the leader's Accept and
Commit (`acceptAsLeader`, `acceptNop`, `commitAsLeader0`, `committedHere`), and the frame that
`checkWaiting`'s fuel argument needs (`CW`: copies persist, no `waiting` flag is set, the waiting list
only shrinks).

`GO st r res`: the postcondition of an EPaxos computation of replica `r` (a valid state, `Good`, and
outputs whose obligations are state-free, `OutE`).
-/
module

public import GryffStar.Proof.gryff.PureT.EpBase

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-- The postcondition of an EPaxos computation of replica `r` from states `st`. -/
def GO (st : Fin nR → RState) (r : Fin nR) (res : RState × List Out) : Prop :=
  Good st r res.1 ∧ ∀ x ∈ res.2, OutE (Pf st) x

theorem GO.post {st : Fin nR → RState} {r : Fin nR} {res : RState × List Out} (h : GO st r res) :
    Post st r res :=
  Good.post h.1 (fun x hx => (h.2 x hx).ok)

theorem GO.append {st : Fin nR → RState} {r : Fin nR} {s' : RState} {o1 o2 : List Out}
    (h1 : ∀ x ∈ o1, OutE (Pf st) x) (h2 : GO st r (s', o2)) : GO st r (s', o1 ++ o2) :=
  ⟨h2.1, fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · exact h2.2 x hx⟩

/-! ## Field lemmas -/

section
variable (s : RState) (q i x : w32) (c : Copy) (cmds : List Cmd) (seq : w32)
@[simp] theorem setInst_waitingRecoveries : (s.setInst q i c).waitingRecoveries = s.waitingRecoveries := rfl
@[simp] theorem setCrt_waitingRecoveries : (s.setCrt q x).waitingRecoveries = s.waitingRecoveries := rfl
@[simp] theorem setCrt_proposeQ : (s.setCrt q x).proposeQ = s.proposeQ := rfl
@[simp] theorem updConf_waitingRecoveries :
    (updateConflicts s cmds q i seq).waitingRecoveries = s.waitingRecoveries := by
  obtain ⟨cf, ms, he, -⟩ := updateConflicts_eq s cmds q i seq; rw [he]
@[simp] theorem raiseCrt_id : (s.raiseCrt q i).id = s.id := by unfold RState.raiseCrt; split <;> rfl
@[simp] theorem raiseCrt_inst : (s.raiseCrt q i).inst = s.inst := by
  unfold RState.raiseCrt; split <;> rfl
@[simp] theorem raiseCrt_waitingRecoveries : (s.raiseCrt q i).waitingRecoveries = s.waitingRecoveries := by
  unfold RState.raiseCrt; split <;> rfl
@[simp] theorem raiseCrt_proposeQ : (s.raiseCrt q i).proposeQ = s.proposeQ := by
  unfold RState.raiseCrt; split <;> rfl
end

theorem modLB_of {s : RState} {q i : w32} {c : Copy} (hc : s.inst q i = some c) (f : LB → LB) :
    s.modLB q i f = s.setInst q i { c with lb := c.lb.map f } := by
  simp [RState.modLB, hc]

theorem Good.raiseCrt' {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (h : Good st r s) {q i : w32} (hb : InstB (Pf st) q i) : Good st r (s.raiseCrt q i) := by
  unfold RState.raiseCrt; exact h.raiseCrt hI hb

theorem Good.updConf'' {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s)
    {q i : w32} (hb : InstB (Pf st) q i) (hi : (s.inst q i).isSome) (cmds : List Cmd) (seq : w32) :
    Good st r (updateConflicts s cmds q i seq) := by
  obtain ⟨q', rfl, -⟩ := hb; exact h.updConf cmds hi seq

theorem LBok.of {lb lb' : LB} (h : LBok lb) (h1 : lb'.clientProposals = lb.clientProposals)
    (h2 : cmdsOk lb'.cmds = true) (h3 : lb'.prepareReplies = lb.prepareReplies)
    (h4 : lb'.inv = lb.inv) : LBok lb' :=
  ⟨h1 ▸ h.props, h2, h3 ▸ h.reps, h4 ▸ h.inv⟩

theorem pl_lb {c c' : Copy} {lb lb' : LB} (h : c.lb = some lb) (h' : c'.lb = some lb')
    (hp : lb'.clientProposals = lb.clientProposals) : pl (some c') ≤ pl (some c) := by
  simp [pl, h, h', hp]

/-! ## The waiting flags and `checkWaiting`'s frame -/

/-- A copy's bookkeeping has its `waiting` flag set. -/
def cwB (c : Copy) : Bool :=
  match c.lb with
  | some lb => lb.waiting
  | none => false

/-- The copy of `e` at `s` is waiting. -/
def wB (s : RState) (e : w32 × w32) : Bool :=
  match s.inst e.1 e.2 with
  | some c => cwB c
  | none => false

/-- What `checkWaiting`'s computations keep: copies persist, no `waiting` flag is set, the waiting
list only shrinks. -/
structure CW (s s' : RState) : Prop where
  keep : ∀ q i, (s.inst q i).isSome → (s'.inst q i).isSome
  wm : ∀ e, wB s' e = true → wB s e = true
  sub : s'.waitingRecoveries.Sublist s.waitingRecoveries

theorem CW.refl (s : RState) : CW s s := ⟨fun _ _ h => h, fun _ h => h, List.Sublist.refl _⟩

theorem CW.trans {a b c : RState} (h1 : CW a b) (h2 : CW b c) : CW a c :=
  ⟨fun q i h => h2.keep q i (h1.keep q i h), fun e h => h1.wm e (h2.wm e h), h2.sub.trans h1.sub⟩

theorem CW.of_inst {s s' : RState} (hi : s'.inst = s.inst)
    (hw : s'.waitingRecoveries = s.waitingRecoveries) : CW s s' :=
  ⟨fun q i h => by rw [hi]; exact h, fun e h => by unfold wB at h ⊢; rw [hi] at h; exact h,
    hw ▸ List.Sublist.refl _⟩

theorem CW.setInst {s : RState} {q i : w32} {c c' : Copy} (hc : s.inst q i = some c)
    (hw : cwB c' = true → cwB c = true) : CW s (s.setInst q i c') := by
  refine ⟨fun q' i' h => ?_, fun e h => ?_, by simp⟩
  · simp only [setInst_inst]; split
    · rfl
    · exact h
  · unfold wB at h ⊢
    by_cases he : e.1 = q ∧ e.2 = i
    · obtain ⟨h1, h2⟩ := he
      simp only [setInst_inst, h1, h2, and_self, if_true] at h
      rw [h1, h2, hc]; exact hw h
    · simp only [setInst_inst, he, if_false] at h; exact h

theorem CW.raiseCrt (s : RState) (q i : w32) : CW s (s.raiseCrt q i) := CW.of_inst (by simp) (by simp)

theorem CW.updConf (s : RState) (cmds : List Cmd) (q i seq : w32) :
    CW s (updateConflicts s cmds q i seq) := CW.of_inst (by simp) (by simp)

theorem wB_setInst_self (s : RState) (q i : w32) (c : Copy) :
    wB (s.setInst q i c) (q, i) = cwB c := by
  simp [wB]

/-! ## `committedHere` -/

theorem updateCommitted_form {s s' : RState} {q : w32} (h : updateCommitted s q = some s') :
    ∃ cu, s' = { s with committedUpTo := cu } := by
  simp only [updateCommitted] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- `committedHere(inst, replica)` on an instance some replica created. -/
theorem committedHere_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} (hb : InstB (Pf st) q i) :
    OkO (committedHere s q i) (fun s' => Good st r s' ∧ CW s s') := by
  obtain ⟨q', rfl, -⟩ := id hb
  obtain ⟨s1, h1, hG1⟩ := hG.updCommitted hI q'
  obtain ⟨cu, rfl⟩ := updateCommitted_form h1
  have hCW1 : CW s { s with committedUpTo := cu } := CW.of_inst rfl rfl
  unfold committedHere
  rw [h1]
  simp only [Option.bind_eq_bind, Option.bind]
  split
  · next c hc =>
    split
    · next lb hlb =>
      split
      · refine OkO.some ⟨hG1.move hc hlb, hCW1.trans ?_⟩
        refine ⟨fun q'' i'' h => ?_, fun e h => ?_, by simp⟩
        · simp only [setInst_inst]; split
          · rfl
          · exact h
        · unfold wB at h ⊢
          by_cases he : e.1 = rid32 q' ∧ e.2 = i
          · obtain ⟨e1, e2⟩ := he
            simp only [setInst_inst, e1, e2, and_self, if_true] at h
            have hc0 : s.inst (rid32 q') i = some c := hc
            rw [e1, e2, hc0]; simpa [cwB, hlb] using h
          · simp only [setInst_inst, he, if_false] at h; exact h
      · exact OkO.some ⟨hG1, hCW1⟩
    · exact OkO.some ⟨hG1, hCW1⟩
  · exact OkO.some ⟨hG1, hCW1⟩

/-! ## The leader's Accept and Commit -/

/-- The Accept broadcast's obligations. -/
theorem accept_outs {st : Fin nR → RState} {r : Fin nR} {q i b seq : w32} {cmds : List Cmd}
    {deps : Deps} {base : ValTag} (hb : InstB (Pf st) q i) (hcm : cmdsOk cmds = true) :
    ∀ x ∈ (peers r).map (fun d => (Out.send d (.accept { leaderId := rid32 r, replica := q, inst := i, ballot := b, seq, deps, cmds, base }) : Out)), OutE (Pf st) x := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  exact ⟨⟨r, (peers_ne hd).symm, rfl⟩, hb, hcm⟩

/-- `acceptAsLeader(q, i, cmds, ...)` on the leader's copy `c` with its bookkeeping `lb`. -/
theorem acceptAsLeader_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} {lb : LB} (hc : s.inst q i = some c)
    (hlb : c.lb = some lb) {cmds : List Cmd} (hcm : cmdsOk cmds = true) (seq : w32) (deps : Deps)
    (base : ValTag) :
    Ok (acceptAsLeader s q i cmds seq deps base)
      (fun res => GO st r res ∧ CW s res.1 ∧ wB res.1 (q, i) = false) := by
  obtain ⟨hb, hcok⟩ := hG.copy hc
  have hLB := hcok.lb lb hlb
  let lb' : LB := { lb with preparing := false, validating := false, waiting := false, status := St.ACCEPTED, acceptOKs := 0, cmds, seq, deps, base }
  let c' : Copy := { c with lb := some lb', cmds, seq, deps, base, ballot := lb'.ballot, vbal := lb'.ballot, status := St.ACCEPTED }
  have hG1 : Good st r (s.setInst q i c') :=
    hG.setC hc hcm rfl rfl (fun l h => by
      simp only [c', Option.some.injEq] at h; subst h
      exact LBok.of hLB rfl hcm rfl rfl) (pl_lb hlb rfl rfl)
  have hG2 := ((hG1.raiseCrt' hI hb).updConf'' hb (by simp) cmds seq)
  have hid : (updateConflicts ((s.setInst q i c').raiseCrt q i) cmds q i seq).id = rid32 r :=
    hG2.si.id
  have hCW : CW s (updateConflicts ((s.setInst q i c').raiseCrt q i) cmds q i seq) :=
    ((CW.setInst hc (fun h => by simp [cwB, c', lb'] at h)).trans (CW.raiseCrt _ _ _)).trans
      (CW.updConf _ _ _ _ _)
  simp only [acceptAsLeader, hc, hlb, bcastAccept]
  rw [bcast_eq hid]
  refine Ok.ret ⟨⟨hG2, ?_⟩, hCW, ?_⟩
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    simp only [updConf_id, raiseCrt_id, setInst_id, hG.si.id]
    exact ⟨⟨r, (peers_ne hd).symm, rfl⟩, hb, hcm⟩
  · simp [wB, cwB, c', lb']

theorem acceptNop_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} {lb : LB} (hc : s.inst q i = some c)
    (hlb : c.lb = some lb) :
    Ok (acceptNop s q i) (fun res => GO st r res ∧ CW s res.1 ∧ wB res.1 (q, i) = false) :=
  acceptAsLeader_ok hI hG hc hlb (by rfl) _ _ _

/-- `commitAsLeader0(q, i)` on the leader's copy `c` with its bookkeeping `lb`. -/
theorem commitAsLeader0_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} {lb : LB} (hc : s.inst q i = some c)
    (hlb : c.lb = some lb) :
    Ok (commitAsLeader0 s q i)
      (fun res => GO st r res ∧ CW s res.1 ∧ wB res.1 (q, i) = false) := by
  obtain ⟨hb, hcok⟩ := hG.copy hc
  have hLB := hcok.lb lb hlb
  let lb' : LB := { lb with preparing := false, validating := false, waiting := false, status := St.COMMITTED }
  let c' : Copy := { c with lb := some lb', cmds := lb'.cmds, seq := lb'.seq, deps := lb'.deps, base := lb'.base, ballot := lb'.ballot, vbal := lb'.ballot, status := St.COMMITTED }
  have hG1 : Good st r (s.setInst q i c') :=
    hG.setC hc hLB.cmds rfl rfl (fun l h => by
      simp only [c', Option.some.injEq] at h; subst h
      exact LBok.of hLB rfl hLB.cmds rfl rfl) (pl_lb hlb rfl rfl)
  have hG2 := ((hG1.raiseCrt' hI hb).updConf'' hb (by simp) c'.cmds c'.seq)
  have hCW2 : CW s (updateConflicts ((s.setInst q i c').raiseCrt q i) c'.cmds q i c'.seq) :=
    ((CW.setInst hc (fun h => by simp [cwB, c', lb'] at h)).trans (CW.raiseCrt _ _ _)).trans
      (CW.updConf _ _ _ _ _)
  have hw2 : wB (updateConflicts ((s.setInst q i c').raiseCrt q i) c'.cmds q i c'.seq) (q, i) = false := by
    simp [wB, cwB, c', lb']
  obtain ⟨s3, h3, hG3, hCW3⟩ := committedHere_ok hI hG2 hb
  have hid : s3.id = rid32 r := hG3.si.id
  simp only [commitAsLeader0, hc, hlb]
  simp only [c', lb'] at h3
  rw [h3]
  simp only [bcastCommit]
  rw [bcast_eq hid]
  refine Ok.ret ⟨⟨hG3, ?_⟩, hCW2.trans hCW3, ?_⟩
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨d, -, rfl⟩ := hx
    exact ⟨hb, hLB.cmds⟩
  · cases h : wB s3 (q, i)
    · rfl
    · have := hCW3.wm _ h; simp [c', lb'] at hw2; rw [hw2] at this; cases this

end Perennial.gryff.pure.tot

/-
gryff-star (G1.2, notes/epaxos-optimized-quorum-plan.md §14): totality of EPaxos*'s recovery
handlers (Fig. 5): the recovery trigger (`startRecoveryForInstance`), `validateHere` and
`handleValidate`, `handleValidateOK` (with `addInvalidating`'s fold); `recoverFromQuorum` and
`handlePrepareReply` are in `EpRecovery3`.
-/
module

public import GryffStar.Proof.gryff.PureT.EpRecovery

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-! ## A write through `inst.lb` -/

/-- `modLB` on the copy `c` with bookkeeping `lb`, the new bookkeeping of the system's shape with
the same proposals. -/
theorem Good.modLB' {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    {c : Copy} {lb : LB} (hc : s.inst q i = some c) (hlb : c.lb = some lb) {f : LB → LB}
    (hok : LBok (f lb)) (hp : (f lb).clientProposals = lb.clientProposals) :
    Good st r (s.modLB q i f) ∧ (s.modLB q i f).inst q i = some { c with lb := some (f lb) } := by
  rw [modLB_of hc, hlb]
  refine ⟨?_, setInst_self _ _ _ _⟩
  obtain ⟨-, hcok⟩ := h.copy hc
  exact h.setC hc hcok.cmds rfl rfl
    (fun l hl => by simp only [Option.map, Option.some.injEq] at hl; subst hl; exact hok)
    (by simp [pl, hlb, hp])

theorem pl_of_lb {c c' : Copy} (h : c'.lb = c.lb) : pl (some c') = pl (some c) := by
  simp [pl, h]

theorem modLB_id (s : RState) (q i : w32) (f : LB → LB) : (s.modLB q i f).id = s.id := by
  unfold RState.modLB; split <;> rfl

/-! ## The recovery trigger (Fig. 5 l. 43-45) -/

theorem stepRecover_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} (hg : (rowOk q && sle 0 i && slt i (s.crt q)) = true) :
    Ok (stepRecover s q i) (GO st r) := by
  have hb := instB_of_guard hI hG.si hg
  have hid := hG.si.id
  obtain ⟨s1, c, he, hG1, hc1, -, hid1, -⟩ := iod_ok hG hb
  have hG2 := hG1.raiseCrt' hI hb
  have hc2 : (s1.raiseCrt q i).inst q i = some c := by simp [hc1]
  have hid2 : (s1.raiseCrt q i).id = rid32 r := by simp [hid1, hid]
  obtain ⟨-, hcok⟩ := hG2.copy hc2
  have hid3 : ∀ c', ((s1.raiseCrt q i).setInst q i c').id = rid32 r := fun _ => hid2
  rcases hcl : c.lb with _ | lb0
  all_goals simp only [stepRecover, hg, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false, he, hcl]
  all_goals try tsimp []
  all_goals repeat' split
  all_goals first
    | exact Ok.ret ⟨hG, by simp⟩
    | (rename_i hx
       try simp only [bcastPrepare] at hx
       exact (OkO.not_none (bcastIds_ok (hid3 _) _) hx).elim)
    | skip
  all_goals
    rename_i outs heq
    try simp only [bcastPrepare] at heq
    have hp := OkO.of_eq (bcastIds_ok (hid3 _) _) heq
    refine Ok.ret ⟨hG2.setC hc2 ?_ ?_ ?_ ?_ ?_, ?_⟩
    · exact hcok.cmds
    · rfl
    · rfl
    · intro l hl
      simp only [Option.some.injEq] at hl; subst hl
      refine ⟨?_, rfl, ?_, ?_⟩
      · intro p hp'
        first
          | exact (hcok.lb _ hcl).props p hp'
          | simp [newLB] at hp'
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        exact ⟨hcok.cmds, r, hid2⟩
      · intro e he'; simp [newLB] at he'
    · simp [pl, hcl, newLB]
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := hp x hx
      exact ⟨⟨r, Ne.symm hd, by simp [hid1, hid]⟩, hb⟩

/-! ## Validation (Fig. 5 l. 81-87) -/

/-- `validateHere(q, i, ...)` on the copy `c`: a valid state and a ValidateOK of the instance whose
set I is in the box. -/
theorem validateHere_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} (hc : s.inst q i = some c) {cmds : List Cmd}
    (hcm : cmdsOk cmds = true) (b seq : w32) (deps : Deps) (base : ValTag) :
    Ok (validateHere s q i b cmds seq deps base)
      (fun res => Good st r res.1 ∧ res.2.replica = q ∧ res.2.inst = i ∧ ZipOk res.2) := by
  obtain ⟨hb, hcok⟩ := hG.copy hc
  simp only [validateHere, hc]
  refine Ok.ret ⟨?_, rfl, rfl, ?_⟩
  · refine (Good.raiseCrt' hI (hG.setC hc ?_ ?_ ?_ ?_ ?_) hb).updConf'' hb (by simp) _ _
    · dsimp only; split
      · exact hcok.cmds
      · exact hcm
    · dsimp only; split <;> rfl
    · dsimp only; split <;> rfl
    · intro l hl
      have : (if isDecided c.status = true then c else { c with cmds }).lb = some l := hl
      split at this
      · exact hcok.lb l this
      · exact hcok.lb l this
    · exact Nat.le_of_eq (pl_of_lb (by dsimp only; split <;> rfl))
  · show InvOk (_)
    rw [zip_maps]
    exact invalidating_ok _ _ _ _ _

theorem stepValidate_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : ValidateM) (hm : MInvE (Pf st) r (.validate m)) :
    Ok (stepValidate s m) (GO st r) := by
  obtain ⟨⟨L, hL, hlid⟩, hb, hcm⟩ := hm
  simp only [stepValidate, hcm, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false]
  try tsimp []
  split
  · next c hc =>
    split
    · exact Ok.ret ⟨hG, by simp⟩
    · apply Ok.bind
      refine (validateHere_ok hI hG hc hcm _ _ _ _).mono ?_
      rintro ⟨s', rep⟩ ⟨hG', h1, h2, hz⟩
      try simp only []
      rw [hlid, sendPeer_L hG'.si.id hL]
      refine Ok.ret ⟨hG', ?_⟩
      simp only [List.mem_singleton, forall_eq]
      refine ⟨?_, hz⟩
      show InstB (Pf st) rep.replica rep.inst
      rw [h1, h2]; exact hb
  · exact Ok.ret ⟨hG, by simp⟩

/-! ## `addInvalidating`'s fold -/

theorem addInv_ok {q i x : w32} (hq : inBox q i = true) :
    ∀ (l : List (w32 × w32 × w32)), InvOk l → InvOk (addInv q i x l)
  | [], _ => by
    intro e he
    simp only [addInv, List.mem_singleton] at he
    subst he; exact hq
  | e :: rest, h => by
    have he : inBox e.1 e.2.1 = true := h e List.mem_cons_self
    have hr : InvOk rest := fun e' h' => h e' (List.mem_cons_of_mem _ h')
    intro e' he'
    simp only [addInv] at he'
    split at he'
    · rcases List.mem_cons.1 he' with rfl | h'
      · split <;> exact he
      · exact hr e' h'
    · rcases List.mem_cons.1 he' with rfl | h'
      · exact he
      · exact addInv_ok hq rest hr e' h'

theorem fold_addInv (L : List (w32 × w32 × w32)) : ∀ (lb : LB), InvOk L → InvOk lb.inv →
    (L.foldl (fun lb e => lb.addInvalidating e.1 e.2.1 e.2.2) lb).clientProposals =
      lb.clientProposals ∧
    (L.foldl (fun lb e => lb.addInvalidating e.1 e.2.1 e.2.2) lb).cmds = lb.cmds ∧
    (L.foldl (fun lb e => lb.addInvalidating e.1 e.2.1 e.2.2) lb).prepareReplies =
      lb.prepareReplies ∧
    InvOk (L.foldl (fun lb e => lb.addInvalidating e.1 e.2.1 e.2.2) lb).inv := by
  induction L with
  | nil => intro lb _ h; exact ⟨rfl, rfl, rfl, h⟩
  | cons e L ih =>
    intro lb hL h
    have := ih (lb.addInvalidating e.1 e.2.1 e.2.2)
      (fun e' h' => hL e' (List.mem_cons_of_mem _ h'))
      (addInv_ok (hL e List.mem_cons_self) _ h)
    simp only [List.foldl_cons]
    exact this

/-! ## `handleValidateOK` (Fig. 5 l. 61-68) -/

/-- An instance with a copy appended to the waiting list. -/
theorem Good.addWR {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    (hq : (s.inst q i).isSome) :
    Good st r { s with waitingRecoveries := s.waitingRecoveries ++ [(q, i)] } := by
  refine h.setWR (fun e he => ?_)
  rcases List.mem_append.1 he with he | he
  · exact h.si.wr e he
  · simp only [List.mem_singleton] at he; subst he; exact hq

theorem stepValidateOK_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : ValidateOKM) (hb : InstB (Pf st) m.replica m.inst) (hz : ZipOk m) :
    Ok (stepValidateOK s m) (GO st r) := by
  unfold stepValidateOK
  apply Ok.bind
  refine (recoveryLB_ok hI hG hb m.ballot).mono ?_
  rintro ⟨s1, _ | lb⟩ ⟨hG1, -, hr1⟩
  · exact Ok.ret ⟨hG1, by simp⟩
  simp only [] at hr1 hG1 ⊢
  obtain ⟨rfl, c, hc, hlb⟩ := hr1 lb rfl
  obtain ⟨-, hcok⟩ := hG1.copy hc
  have hLB := hcok.lb lb hlb
  obtain ⟨f1, f2, f3, f4⟩ := fold_addInv (m.iReplica.zip (m.iInstance.zip m.iStatus))
    { lb with validateOKs := lb.validateOKs.set m.acceptorId.toNat true,
              nValidateOKs := lb.nValidateOKs + 1 } hz hLB.inv
  generalize List.foldl (fun lb e => lb.addInvalidating e.1 e.2.1 e.2.2)
    { lb with validateOKs := lb.validateOKs.set m.acceptorId.toNat true,
              nValidateOKs := lb.nValidateOKs + 1 } (m.iReplica.zip (m.iInstance.zip m.iStatus)) = lb2
    at f1 f2 f3 f4 ⊢
  have hLB2 : LBok lb2 :=
    ⟨fun p hp => by rw [f1] at hp; exact hLB.props p hp, by rw [f2]; exact hLB.cmds,
      fun x hx => by rw [f3] at hx; exact hLB.reps x hx, f4⟩
  split
  · exact Ok.ret ⟨hG1, by simp⟩
  split
  · exact Ok.ret ⟨hG1, by simp⟩
  split
  · exact Ok.ret ⟨(hG1.modLB' (f := fun _ => lb2) hc hlb hLB2 f1).1, by simp⟩
  obtain ⟨hG3, hc3⟩ := hG1.modLB' (f := fun _ => { lb2 with validating := false }) hc hlb
    (LBok.of hLB2 rfl hLB2.cmds rfl rfl) f1
  split
  · exact (acceptAsLeader_ok hI hG3 hc3 rfl hLB2.cmds _ _ _).mono (fun res h => h.1)
  split
  · exact (acceptNop_ok hI hG3 hc3 rfl).mono (fun res h => h.1)
  obtain ⟨hG4, hc4⟩ := hG3.modLB'
    (f := fun _ => { lb2 with validating := false, waiting := true }) hc3 rfl
    (LBok.of hLB2 rfl hLB2.cmds rfl rfl) rfl
  obtain ⟨-, hcok4⟩ := hG4.copy hc4
  split
  rotate_left
  · next hn =>
    exact (hn _ hc4).elim
  next c5 hc5 =>
  rw [hc4] at hc5; cases hc5
  split
  · next outs heq =>
    have hp := OkO.of_eq (bcastIds_ok (r := r) (by split <;> simp [modLB_id, hG1.si.id]) _) heq
    apply Ok.bind
    refine (checkWaiting_ok (r := r) hI (Good.addWR ?G5 ?hq)).mono ?_
    case G5 =>
      split
      · exact hG4.setC hc4 hcok4.cmds rfl rfl hcok4.lb (Nat.le_of_eq (pl_of_lb rfl))
      · exact hG4
    case hq => split <;> simp [hc4]
    rintro ⟨s6, o2⟩ ⟨hGO6, -⟩
    refine Ok.ret (GO.append ?_ hGO6)
    intro x hx
    obtain ⟨d, -, rfl⟩ := hp x hx
    exact hb
  · next hx =>
    exact (OkO.not_none (bcastIds_ok (r := r) (by split <;> simp [modLB_id, hG1.si.id]) _) hx).elim

end Perennial.gryff.pure.tot

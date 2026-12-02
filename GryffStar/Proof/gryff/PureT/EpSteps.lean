/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/EpSteps.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2): the part's own, rewritten for the new handlers (`handlePrepare`, `handlePreAccept`,
`handleAccept`, `handleCommit`), each from any valid state of the replica (`Good`), with `GO`.

Unit A2 (totality): the EPaxos handlers' steps (`Prepare`, `PreAccept`, `Accept`, `Commit`).
-/
module

public import GryffStar.Proof.gryff.PureT.EpWait

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-! ## A copy created or read -/

theorem CW.setInst_none {s : RState} {q i : w32} {c' : Copy} (hc : s.inst q i = none)
    (hw : cwB c' = false) : CW s (s.setInst q i c') := by
  refine ⟨fun q' i' h => ?_, fun e h => ?_, by simp⟩
  · simp only [setInst_inst]; split
    · rfl
    · exact h
  · unfold wB at h ⊢
    by_cases he : e.1 = q ∧ e.2 = i
    · obtain ⟨h1, h2⟩ := he
      simp only [setInst_inst, h1, h2, and_self, if_true, hw] at h
      cases h
    · simp only [setInst_inst, he, if_false] at h; exact h

/-- A new copy without bookkeeping. -/
theorem Good.setNew {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    {c : Copy} (hb : InstB (Pf st) q i) (hcm : cmdsOk c.cmds = true) (hl : c.leader = q)
    (hs : c.slot = i) (hlb : c.lb = none) : Good st r (s.setInst q i c) :=
  h.setInst hb ⟨hcm, hl, hs, fun lb h => by rw [hlb] at h; cases h⟩ (by simp [pl, hlb])

/-- `instOrDefault(q, i)` on an instance some replica created. -/
theorem iod_ok {st : Fin nR → RState} {r : Fin nR} {s : RState} (hG : Good st r s) {q i : w32}
    (hb : InstB (Pf st) q i) : ∃ s1 c, s.instOrDefault q i = (s1, c) ∧ Good st r s1 ∧
      s1.inst q i = some c ∧ CW s s1 ∧ s1.id = s.id ∧ s1.crt = s.crt := by
  unfold RState.instOrDefault
  split
  · next c hc => exact ⟨s, c, rfl, hG, hc, CW.refl s, rfl, rfl⟩
  · next hc =>
    refine ⟨_, _, rfl, hG.setNew hb rfl rfl rfl rfl, by simp, CW.setInst_none hc rfl, rfl, rfl⟩

theorem sendPeer_L {s : RState} {r L : Fin nR} (hs : s.id = rid32 r) (hL : L ≠ r) (m : Msg) :
    sendPeer s (rid32 L) m = some (.send L m) := sendPeer_rid hs hL m

/-! ## Prepare (Fig. 5 l. 46-49) -/

theorem stepPrepare_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : PrepareM) (hm : MInvE (Pf st) r (.prepare m)) :
    Ok (stepPrepare s m) (GO st r) := by
  obtain ⟨⟨L, hL, hlid⟩, hb⟩ := hm
  have hid := hG.si.id
  obtain ⟨s1, c, he, hG1, hc1, -, hid1, -⟩ := iod_ok hG hb
  have hG2 := hG1.raiseCrt' hI hb
  have hc2 : (s1.raiseCrt m.replica m.inst).inst m.replica m.inst = some c := by simp [hc1]
  obtain ⟨-, hcok⟩ := hG2.copy hc2
  simp only [stepPrepare, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false, he]
  try tsimp []
  split
  · exact Ok.ret ⟨hG2, by simp⟩
  · have hG3 := hG2.setC (c' := { c with ballot := m.ballot }) hc2 hcok.cmds rfl rfl hcok.lb
      (Nat.le_refl _)
    rw [hlid, sendPeer_L (by simp [hid1, hid]) hL]
    refine Ok.ret ⟨hG3, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨hb, hcok.cmds, r, by simp [hid1, hid, recoverOK]⟩

/-! ## PreAccept (Fig. 3 l. 11-18) -/

theorem stepPreAccept_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : PreAcceptM) (hm : MInvE (Pf st) r (.preAccept m)) :
    Ok (stepPreAccept s m) (GO st r) := by
  obtain ⟨⟨L, hL, hlid⟩, hb, hcm⟩ := hm
  have hid := hG.si.id
  have hG1 := hG.raiseCrt' hI hb
  obtain ⟨s2, c, he, hG2, hc2, -, hid2, -⟩ := iod_ok hG1 hb
  obtain ⟨-, hcok⟩ := hG2.copy hc2
  simp only [stepPreAccept, hcm, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false, he]
  try tsimp []
  split
  · exact Ok.ret ⟨hG2, by simp⟩
  · obtain ⟨⟨seq, deps, ch⟩, hx, -⟩ := updAttr_ok s2 (confOk hI hG2.si) m.cmds m.seq m.deps m.replica
    rw [hx]
    simp only []
    rw [hlid, sendPeer_L (r := r) ?hid hL]
    case hid => simp [hid2, hid]
    refine Ok.ret ⟨Good.updConf'' (Good.setC hG2 hc2 ?_ ?_ ?_ ?_ ?_) hb ?_ _ _, ?_⟩
    · exact hcm
    · rfl
    · rfl
    · exact hcok.lb
    · exact Nat.le_refl _
    · simp
    · simp only [List.mem_singleton, forall_eq]
      exact hb


/-! ## Accept (Fig. 3 l. 26-36) -/

theorem stepAccept_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : EAcceptM) (hm : MInvE (Pf st) r (.accept m)) :
    Ok (stepAccept s m) (GO st r) := by
  obtain ⟨⟨L, hL, hlid⟩, hb, hcm⟩ := hm
  have hid := hG.si.id
  have hG1 := hG.raiseCrt' hI hb
  obtain ⟨s2, c, he, hG2, hc2, -, hid2, -⟩ := iod_ok hG1 hb
  obtain ⟨-, hcok⟩ := hG2.copy hc2
  have hid2' : s2.id = rid32 r := by simp [hid2, hid]
  simp only [stepAccept, hcm, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false, he]
  try tsimp []
  have cont : Ok (if slt m.ballot c.ballot = true then
        match sendPeer s2 m.leaderId (Msg.acceptReply
          { replica := m.replica, inst := m.inst, ok := FALSE, ballot := c.ballot }) with
        | some o => pure (s2, [o])
        | _ => dead
      else
        match sendPeer (updateConflicts (s2.setInst m.replica m.inst
            { c with status := St.ACCEPTED, ballot := m.ballot, vbal := m.ballot, cmds := m.cmds, seq := m.seq, deps := m.deps, base := m.base })
            m.cmds m.replica m.inst m.seq) m.leaderId
          (Msg.acceptReply { replica := m.replica, inst := m.inst, ok := TRUE, ballot := m.ballot }) with
        | some o => pure (updateConflicts (s2.setInst m.replica m.inst
            { c with status := St.ACCEPTED, ballot := m.ballot, vbal := m.ballot, cmds := m.cmds, seq := m.seq, deps := m.deps, base := m.base })
            m.cmds m.replica m.inst m.seq, [o])
        | _ => dead) (GO st r) := by
    split
    · rw [hlid, sendPeer_L hid2' hL]
      exact Ok.ret ⟨hG2, by simp only [List.mem_singleton, forall_eq]; exact hb⟩
    · rw [hlid, sendPeer_L (r := r) ?hid hL]
      case hid => simp [hid2']
      refine Ok.ret ⟨Good.updConf'' (Good.setC hG2 hc2 ?_ ?_ ?_ ?_ ?_) hb ?_ _ _, ?_⟩
      · exact hcm
      · rfl
      · rfl
      · exact hcok.lb
      · exact Nat.le_refl _
      · simp
      · simp only [List.mem_singleton, forall_eq]; exact hb
  split
  · split
    · exact Ok.ret ⟨hG, by simp⟩
    · exact cont
  · exact cont

/-! ## Commit (Fig. 3 l. 37-42) -/

theorem OkO.of_eq {α : Type} {x : Option α} {P : α → Prop} (h : OkO x P) {a : α} (hx : x = Option.some a) :
    P a := by
  obtain ⟨b, hb, hp⟩ := h; rw [hx] at hb; cases hb; exact hp

theorem OkO.not_none {α : Type} {x : Option α} {P : α → Prop} (h : OkO x P)
    (hx : ∀ a, x = Option.some a → False) : False := by
  obtain ⟨b, hb, _⟩ := h; exact hx b hb

theorem stepCommit_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : ECommitM) (hm : MInvE (Pf st) r (.commit m)) :
    Ok (stepCommit s m) (GO st r) := by
  obtain ⟨hb, hcm⟩ := hm
  have hG1 := hG.raiseCrt' hI hb
  simp only [stepCommit, hcm, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false]
  try tsimp []
  cases hc : (s.raiseCrt m.replica m.inst).inst m.replica m.inst with
  | some c =>
    obtain ⟨-, hcok⟩ := hG1.copy hc
    simp only []
    split
    · exact Ok.ret ⟨hG1, by simp⟩
    · split
      · next s3 heq =>
        have hG3 := OkO.of_eq (committedHere_ok (r := r) hI ?G1 hb) heq
        · exact (checkWaiting_ok hI hG3.1).mono (fun res h => h.1)
        case G1 =>
          refine Good.updConf'' (Good.setC hG1 hc ?_ ?_ ?_ ?_ ?_) hb ?_ _ _
          · exact hcm
          · rfl
          · rfl
          · intro l h
            cases hl : c.lb with
            | none => rw [hl] at h; cases h
            | some l0 =>
              rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              exact LBok.of (hcok.lb _ hl) rfl (hcok.lb _ hl).cmds rfl rfl
          · cases hl : c.lb <;> simp [pl, hl]
          · simp
      · next heq =>
        exfalso
        refine OkO.not_none (committedHere_ok (r := r) hI ?G2 hb) heq
        case G2 =>
          refine Good.updConf'' (Good.setC hG1 hc ?_ ?_ ?_ ?_ ?_) hb ?_ _ _
          · exact hcm
          · rfl
          · rfl
          · intro l h
            cases hl : c.lb with
            | none => rw [hl] at h; cases h
            | some l0 =>
              rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              exact LBok.of (hcok.lb _ hl) rfl (hcok.lb _ hl).cmds rfl rfl
          · cases hl : c.lb <;> simp [pl, hl]
          · simp
  | none =>
    simp only []
    split
    · next s3 heq =>
      have hG3 := OkO.of_eq (committedHere_ok (r := r) hI ?G3 hb) heq
      · exact (checkWaiting_ok hI hG3.1).mono (fun res h => h.1)
      case G3 =>
        exact Good.updConf'' (Good.setNew hG1 hb hcm rfl rfl rfl) hb (by simp) _ _
    · next heq =>
      exfalso
      refine OkO.not_none (committedHere_ok (r := r) hI ?G4 hb) heq
      case G4 =>
        exact Good.updConf'' (Good.setNew hG1 hb hcm rfl rfl rfl) hb (by simp) _ _

end Perennial.gryff.pure.tot

/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/EpExec.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2): the part's own. `handleExecuted` returns when the copy, its bookkeeping or its
proposals are missing, so it needs only its instance's range (the old leader's-own-copy facts are
gone); the executor's `executeOverwrite` carries the instance's range.

Unit A2 (totality): the executor (`exec`), `ExecuteOverwrite`, `Executed`.
-/
module

public import GryffStar.Proof.gryff.PureT.EpRecovery3

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

theorem Good.ofEq {st : Fin nR → RState} {r : Fin nR} {s s' : RState} (h : Good st r s)
    (he : EqE s s') (hg : EqG s s') : Good st r s' :=
  ⟨h.mono.trans (Mono.of_eq he hg), h.si.congr he hg,
    by rw [← h.crt]; simp [RState.crt, he.crtInstance]⟩

/-- `handleExecuted` on an instance some replica created. -/
theorem handleExecuted_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : ExecutedM) (hb : InstB (Pf st) m.replica m.inst) :
    Ok (handleExecuted s m) (GO st r) := by
  simp only [handleExecuted, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false]
  try tsimp []
  split
  · next c hc =>
    split
    · next lb hlb =>
      split
      · exact Ok.ret ⟨hG, by simp⟩
      · next hne =>
        obtain ⟨p0, ps, hps⟩ : ∃ p0 ps, lb.clientProposals = p0 :: ps := by
          cases h : lb.clientProposals with
          | nil => simp [h] at hne
          | cons p0 ps => exact ⟨p0, ps, rfl⟩
        have hh : lb.clientProposals.head? = some p0 := by rw [hps]; rfl
        split
        · simp only [hh]
          exact Ok.ret ⟨Good.setLB hG hc hlb rfl rfl rfl rfl, by
            intro x hx; simp only [List.mem_singleton] at hx; subst hx; trivial⟩
        · exact Ok.ret ⟨Good.setLB hG hc hlb rfl rfl rfl rfl, by simp⟩
    · exact Ok.ret ⟨hG, by simp⟩
  · exact Ok.ret ⟨hG, by simp⟩

theorem stepExecuteOverwrite_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : ExecuteOverwriteM) (hm : MInvE (Pf st) r (.executeOverwrite m)) :
    Ok (stepExecuteOverwrite s m) (GO st r) := by
  have hb : InstB (Pf st) m.leader m.slot := hm
  obtain ⟨L, hL, -⟩ := id hb
  have hid := hG.si.id
  have hG' := hG.ofEq (overwrite_eqE s m.v m.t) (overwrite_eqG s m.v m.t)
  by_cases hLr : L = r
  · subst hLr
    have hle : m.leader = (s.overwrite m.v m.t).id := by rw [ow_id, hid, hL]
    simp only [stepExecuteOverwrite]
    rw [if_pos hle]
    exact handleExecuted_ok hI hG' _ hb
  · have hle : ¬ m.leader = (s.overwrite m.v m.t).id := by
      rw [ow_id, hid, hL]; exact fun h => hLr (rid32_inj h)
    simp only [stepExecuteOverwrite, hle, if_false]
    rw [hL, sendPeer_L (by rw [ow_id, hid]) hLr]
    refine Ok.ret ⟨hG', ?_⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    show InstB (Pf st) (rid32 L) m.slot
    rw [← hL]; exact hb

/-- The execution of a committed instance whose guard holds. -/
theorem stepExec_ok {st : Fin nR → RState} {r : Fin nR} {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} (hbx : inBox q i = true) (hc : s.inst q i = some c)
    (hs : c.status = St.COMMITTED) (hg : execGuard s (sint.Z q, sint.Z i)) :
    Ok (stepExec s q i) (GO st r) := by
  obtain ⟨hb, hcok⟩ := hG.copy hc
  have hid := hG.si.id
  unfold stepExec
  simp only [hbx, hc, hs, hg, Bool.not_true, Bool.false_eq_true, if_false, not_true_eq_false,
    ne_eq]
  split
  · exact Ok.ret ⟨hG.setC hc hcok.cmds rfl rfl hcok.lb (Nat.le_of_eq (pl_of_lb rfl)), by simp⟩
  · rename_i c0 tail hcs
    rw [hid, sendTo_rid]
    simp only
    refine Ok.ret ⟨(hG.ofEq ?e ?g).setC hc hcok.cmds rfl rfl hcok.lb (Nat.le_of_eq (pl_of_lb rfl)), ?_⟩
    case e => exact ⟨hid.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩
    case g => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    show InstB (Pf st) c.leader c.slot
    rw [hcok.leader, hcok.slot]; exact hb

end Perennial.gryff.pure.tot

/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/EpRecovery.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2): the part's own, rewritten for EPaxos*'s recovery (Fig. 5): the trigger
(`startRecoveryForInstance`), `handleWaiting`, `validateHere`/`handleValidate`, and (`EpRecovery2`)
`handleValidateOK`, `recoverFromQuorum`, `handlePrepareReply`.
-/
module

public import GryffStar.Proof.gryff.PureT.EpReplies

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-! ## Sends to every peer in id order -/

theorem bcastIds_ok {s : RState} {r : Fin nR} (hs : s.id = rid32 r) (m : Msg) :
    OkO (bcastIds s m) (fun outs => ∀ x ∈ outs, ∃ d, d ≠ r ∧ x = .send d m) := by
  unfold bcastIds
  rw [replicaIds_eq]
  suffices H : ∀ L : List (Fin nR), OkO (((L.map rid32).filter (fun q => q != s.id)).mapM
      (fun q => sendPeer s q m)) (fun outs => ∀ x ∈ outs, ∃ d, d ≠ r ∧ x = .send d m) from H _
  intro L
  induction L with
  | nil => exact OkO.some (by simp)
  | cons q L ih =>
    by_cases hq : q = r
    · subst hq
      have hf : (rid32 q != s.id) = false := by rw [hs]; simp
      simp only [List.map_cons, List.filter_cons, hf, Bool.false_eq_true, if_false]
      exact ih
    · have hne : (rid32 q != s.id) = true := by
        rw [hs]; simpa using fun h => hq (rid32_inj h)
      simp only [List.map_cons, List.filter_cons, hne, if_true, List.mapM_cons, sendPeer_rid hs hq]
      obtain ⟨o, ho, hp⟩ := ih
      rw [ho]
      refine OkO.some ?_
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨q, hq, rfl⟩
      · exact hp x hx

/-! ## The set I is in the box -/

theorem zip_maps {α β γ : Type} : ∀ l : List (α × β × γ),
    (l.map (·.1)).zip ((l.map (·.2.1)).zip (l.map (·.2.2))) = l
  | [] => rfl
  | (a, b, c) :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_maps l]

theorem sint_ofNat_small (q : Nat) (hq : q < nR) : sint.Z (BitVec.ofNat 32 q) = q := by
  have := nR_le_three
  simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; simp; omega

theorem invalidating_ok (s : RState) (q i : w32) (cmds : List Cmd) (deps : Deps) :
    InvOk (invalidating s q i cmds deps) := by
  intro e he
  simp only [invalidating, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨q', hq', j, hj, hx⟩ := he
  have hq'' : q' < nR := by simpa [replicaNats] using hq'
  split at hx
  · cases hx
  · next hn =>
    split at hx
    · cases hx
    · split at hx
      · cases hx
        simp only [invRange, List.mem_map, List.mem_range] at hj
        obtain ⟨k, hk, rfl⟩ := hj
        have hneg : ¬ (sint.Z (BitVec.ofInt 32 (sint.Z (deps.at q' + 1) + (k : Int))) < 0) := by
          intro h; apply hn; simp only [Bool.or_eq_true]; left; simp only [slt, decide_eq_true_eq]; exact h
        have hlo := BitVec.le_toInt (deps.at q' + 1)
        have hSl : SLOTS = 2097152 := rfl
        have hhi : sint.Z (deps.at q' + 1) + (k : Int) <
            min (sint.Z (s.crt (BitVec.ofNat 32 q'))) SLOTS := by omega
        have hS : min (sint.Z (s.crt (BitVec.ofNat 32 q'))) SLOTS ≤ SLOTS := Int.min_le_right _ _
        have he : sint.Z (BitVec.ofInt 32 (sint.Z (deps.at q' + 1) + (k : Int))) =
            sint.Z (deps.at q' + 1) + (k : Int) :=
          BitVec.toInt_ofInt_eq_self (by decide) (by simp only [sint.Z] at hlo ⊢; omega)
            (by omega)
        rw [he] at hneg
        unfold inBox
        apply decide_eq_true
        rw [sint_ofNat_small q' hq'', he]
        omega
      · cases hx

/-! ## The waiting message (`handleWaiting`) -/

theorem stepWaiting_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : WaitingM) (hm : MInvE (Pf st) r (.waiting m)) :
    Ok (stepWaiting s m) (GO st r) := by
  have hb : InstB (Pf st) m.replica m.inst := hm
  obtain ⟨s1, c, he, hG1, hc1, -, -, -⟩ := iod_ok hG hb
  obtain ⟨-, hcok⟩ := hG1.copy hc1
  simp only [stepWaiting, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false, he]
  try tsimp []
  split
  · exact (checkWaiting_ok hI (hG1.setC (c' := { c with waitingK := m.k }) hc1 hcok.cmds rfl rfl
      hcok.lb (Nat.le_refl _))).mono (fun res h => h.1)
  · exact (checkWaiting_ok hI hG1).mono (fun res h => h.1)

/-! ## The recovery trigger (Fig. 5 l. 43-45) -/

theorem instB_of_guard {st : Fin nR → RState} (hI : InvS st) {r : Fin nR} {s : RState}
    (h : SI (Pf st) r s) {q i : w32} (hg : (rowOk q && sle 0 i && slt i (s.crt q)) = true) :
    InstB (Pf st) q i := by
  simp only [Bool.and_eq_true, rowOk, sle, slt, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hg
  have hq : q.toNat < nR := by
    simp only [sint.Z] at h0 h1; rw [BitVec.toInt_eq_toNat_cond] at h0 h1; split at h0 <;> omega
  have e : q = rid32 ⟨q.toNat, hq⟩ := by apply BitVec.eq_of_toNat_eq; simp [rid32]; try omega
  refine ⟨⟨q.toNat, hq⟩, e, ?_⟩
  have hc := h.crt ⟨q.toNat, hq⟩
  rw [← e] at hc
  have hP := Pf_le hI ⟨q.toNat, hq⟩
  have e1 := toInt_small (x := s.crt q) (by omega)
  simp only [sint.Z] at h2 h3
  rw [e1] at h3
  by_cases hi : i.toNat < 2 ^ 31
  · rw [toInt_small hi] at h3; omega
  · exfalso
    have h2' : 0 ≤ i.toInt := by simpa using h2
    rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)] at h2'; omega

end Perennial.gryff.pure.tot

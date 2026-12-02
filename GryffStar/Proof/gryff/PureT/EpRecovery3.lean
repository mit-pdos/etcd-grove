/-
gryff-star (G1.2, notes/epaxos-optimized-quorum-plan.md §14): totality of the decision over the
recovery quorum (`recoverFromQuorum`, Fig. 5 l. 50-60 and 80) and of `handlePrepareReply`.
-/
module

public import GryffStar.Proof.gryff.PureT.EpRecovery2

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

/-- The Validates to the members of Q other than this replica (Fig. 5 l. 60). -/
theorem sendQ_ok {s : RState} {r : Fin nR} (hs : s.id = rid32 r) (m : Msg) :
    ∀ l : List PrepareReplyM, (∀ x ∈ l, ∃ L : Fin nR, x.acceptorId = rid32 L) →
    OkO ((l.filter (fun x => x.acceptorId != s.id)).mapM (fun x => sendPeer s x.acceptorId m))
      (fun outs => ∀ o ∈ outs, ∃ d, d ≠ r ∧ o = .send d m)
  | [], _ => OkO.some (by simp)
  | x :: l, h => by
    obtain ⟨L, hL⟩ := h x List.mem_cons_self
    have ih := sendQ_ok hs m l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hq : L = r
    · have hf : (x.acceptorId != s.id) = false := by rw [hL, hq, hs]; simp
      simp only [List.filter_cons, hf, Bool.false_eq_true, if_false]
      exact ih
    · have hne : (x.acceptorId != s.id) = true := by
        rw [hL, hs]; simpa using fun h => hq (rid32_inj h)
      rw [List.filter_cons_of_pos (p := fun (x : PrepareReplyM) => x.acceptorId != s.id) hne, List.mapM_cons, hL, sendPeer_rid hs hq]
      obtain ⟨o, ho, hp⟩ := ih
      rw [ho]
      refine OkO.some ?_
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨L, hq, rfl⟩
      · exact hp y hy

/-- `recoverFromQuorum(q, i)` on the coordinator's copy `c` with its bookkeeping `lb`. -/
theorem recoverFromQuorum_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} {c : Copy} {lb : LB} (hc : s.inst q i = some c)
    (hlb : c.lb = some lb) : Ok (recoverFromQuorum s q i) (GO st r) := by
  obtain ⟨hb, hcok⟩ := hG.copy hc
  have hLB := hcok.lb lb hlb
  have hQ : ∀ x ∈ lb.prepareReplies.take lb.qSize.toNat, RepOk x :=
    fun x hx => hLB.reps x (List.mem_of_mem_take hx)
  simp only [recoverFromQuorum, hc, hlb]
  try tsimp []
  split
  · next x heq =>
    have hx := hQ x (List.mem_filter.1 (List.mem_of_find?_eq_some heq)).1
    obtain ⟨hG1, hc1⟩ := hG.modLB'
      (f := fun lb => { lb with cmds := x.cmds, seq := x.seq, deps := x.deps, base := x.base })
      hc hlb (LBok.of hLB rfl hx.1 rfl rfl) rfl
    exact (commitAsLeader_ok hI hG1 hc1 rfl).mono (fun _ h => h.1)
  split
  · next x heq =>
    have hx := hQ x (List.mem_filter.1 (List.mem_of_find?_eq_some heq)).1
    exact (acceptAsLeader_ok hI hG hc hlb hx.1 _ _ _).mono (fun _ h => h.1)
  split
  · exact (acceptNop_ok hI hG hc hlb).mono (fun _ h => h.1)
  split
  · next chosen hch =>
    have hx := hQ chosen (List.mem_filter.1 (List.mem_of_mem_head? hch)).1
    split
    · exact (acceptNop_ok hI hG hc hlb).mono (fun _ h => h.1)
    · apply Ok.bind
      refine (validateHere_ok hI (hG.modLB' hc hlb ?ok rfl).1 (hG.modLB' hc hlb ?ok rfl).2 hx.1
        _ _ _ _).mono ?_
      case ok => exact ⟨hLB.props, hx.1, hLB.reps, by intro e he; simp at he⟩
      rintro ⟨s3, own⟩ ⟨hG3, h1, h2, hz⟩
      have hid3 := hG3.si.id
      simp only [] at hid3 ⊢
      split
      · next outs heq =>
        have hp := OkO.of_eq (sendQ_ok hid3 _ _ (fun y hy => (hQ y hy).2)) heq
        apply Ok.bind
        refine (stepValidateOK_ok hI hG3 own (by rw [h1, h2]; exact hb) hz).mono ?_
        rintro ⟨s4, o2⟩ hGO4
        refine Ok.ret (GO.append ?_ hGO4)
        intro o ho
        obtain ⟨d, hd, rfl⟩ := hp o ho
        exact ⟨⟨r, Ne.symm hd, hid3⟩, hb, hx.1⟩
      · next hn =>
        exact (OkO.not_none (sendQ_ok hid3 _ _ (fun y hy => (hQ y hy).2)) hn).elim
  · exact (acceptNop_ok hI hG hc hlb).mono (fun _ h => h.1)

/-! ## `handlePrepareReply` (Fig. 5 l. 50-51) -/

theorem stepPrepareReply_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) (m : PrepareReplyM) (hm : MInvE (Pf st) r (.prepareReply m)) :
    Ok (stepPrepareReply s m) (GO st r) := by
  obtain ⟨hb, hrep⟩ := hm
  simp only [stepPrepareReply, hrep.1, Bool.not_true, Bool.false_eq_true, if_false]
  try tsimp []
  apply Ok.bind
  refine (recoveryLB_ok hI hG hb m.ballot).mono ?_
  rintro ⟨s1, _ | lb⟩ ⟨hG1, -, hr1⟩
  · exact Ok.ret ⟨hG1, by simp⟩
  simp only [] at hr1 hG1 ⊢
  obtain ⟨rfl, c, hc, hlb⟩ := hr1 lb rfl
  obtain ⟨-, hcok⟩ := hG1.copy hc
  have hLB := hcok.lb lb hlb
  have hLB2 : LBok { lb with prepareReplies := lb.prepareReplies ++ [m] } :=
    ⟨hLB.props, hLB.cmds, fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hLB.reps x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hrep, hLB.inv⟩
  split
  · exact Ok.ret ⟨hG1, by simp⟩
  split
  · exact Ok.ret ⟨hG1, by simp⟩
  split
  · exact Ok.ret ⟨hG1, by simp⟩
  obtain ⟨hG2, hc2⟩ := hG1.modLB'
    (f := fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] }) hc hlb hLB2 rfl
  split
  · exact (checkWaiting_ok hI hG2).mono (fun _ h => h.1)
  split
  · exact Ok.ret ⟨hG2, by simp⟩
  obtain ⟨hG3, hc3⟩ := hG2.modLB'
    (f := fun lb => { lb with preparing := false, qSize := iw lb.prepareReplies.length }) hc2 rfl
    (LBok.of hLB2 rfl hLB2.cmds rfl rfl) rfl
  apply Ok.bind
  refine (recoverFromQuorum_ok hI hG3 hc3 rfl).mono ?_
  rintro ⟨s4, o1⟩ hGO4
  apply Ok.bind
  refine (checkWaiting_ok (r := r) hI hGO4.1).mono ?_
  rintro ⟨s5, o2⟩ ⟨hGO5, -⟩
  exact Ok.ret (GO.append hGO4.2 hGO5)

end Perennial.gryff.pure.tot

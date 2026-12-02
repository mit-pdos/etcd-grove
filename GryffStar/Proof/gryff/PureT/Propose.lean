/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/Propose.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2): the part's own. A client's RMW (`HandleRMW` → `handlePropose` → `startPhase1`):
the leader creates instance `crtInstance[r]` (the budget bounds it), its batch from `ProposeChan`.
`handlePropose`'s two `dead` guards: H2b-R2 (the new slot is decided) from `SI.inst` (no copy of row
`r` at `crtInstance[r]`), H2b-R3 (`len(ProposeChan) + 1` overflows) from `SI.pq`; the new copy's
proposals are `pq`'s one increase (with `nReqs + 1`).
-/
module

public import GryffStar.Proof.gryff.PureT.EpExec

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

theorem Post.trans {st : Fin nR → RState} {r : Fin nR} {S : RState} (hM : Mono r (st r) S)
    {res : RState × List Out} (h : Post (upd st r S) r res) : Post st r res := by
  have he : upd (upd st r S) r res.1 = upd st r res.1 := by
    funext j; simp only [upd]; split <;> rfl
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hM.trans (by simpa [upd_self] using h1), ?_, ?_⟩
  · rw [← he]; exact h2
  · rw [← he]; exact h3

theorem Good.refl' {st : Fin nR → RState} {r : Fin nR} {s : RState} (hI : InvS (upd st r s)) :
    Good (upd st r s) r s := by
  have h := Good.refl (r := r) hI; rwa [upd_self] at h

/-- `Good.setInst` with `ProposeChan`'s conservation given for the new state (the new copy may
hold more proposals than the old one). -/
theorem Good.setInstQ {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s)
    {q i : w32} {c : Copy} (hb : InstB (Pf st) q i) (hc : CopyOK q i c)
    (hpq : PQ (s.setInst q i c)) : Good st r (s.setInst q i c) := by
  refine ⟨h.mono.trans ?_, ?_, h.crt⟩
  · refine ⟨rfl, fun _ h => h, Nat.le_refl _, ?_, fun _ _ _ h => h⟩
    intro q' i' h0
    simp only [setInst_inst]
    split
    · rfl
    · exact h0
  · have hs := h.si
    exact {
      id := hs.id, lcrt := hs.lcrt, lcut := hs.lcut, lconf := hs.lconf, nreq := hs.nreq,
      budget := hs.budget, crt := hs.crt
      inst := by
        intro q' i' c' hc'
        simp only [setInst_inst] at hc'
        split at hc'
        · next he => obtain ⟨rfl, rfl⟩ := he; cases hc'; exact ⟨hb, hc⟩
        · exact hs.inst q' i' c' hc'
      cut := hs.cut
      conf := by
        intro q' hi hh
        simp only [setInst_inst]
        split
        · rfl
        · exact hs.conf q' hi hh
      propQ := hs.propQ, usedPos := hs.usedPos, coord := hs.coord
      wr := by
        intro e he
        simp only [setInst_inst]
        split
        · rfl
        · exact hs.wr e he
      pq := hpq }

theorem Good.modLB {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    {c : Copy} {lb : LB} (hc : s.inst q i = some c) (hlb : c.lb = some lb) {f : LB → LB}
    (hok : LBok (f lb)) (hp : (f lb).clientProposals = lb.clientProposals) :
    Good st r (s.modLB q i f) := (h.modLB' hc hlb hok hp).1

/-- The PreAccept broadcast's obligations. -/
theorem preAccept_out {st : Fin nR → RState} {r : Fin nR} {s : RState} (hs : s.id = rid32 r)
    {q i : w32} (hb : InstB (Pf st) q i) (b : w32) {cmds : List Cmd} (hcm : cmdsOk cmds = true)
    (seq : w32) (deps : Deps) (base : ValTag) :
    OkO (bcastPreAccept s q i b cmds seq deps base) (fun outs => ∀ x ∈ outs, OutE (Pf st) x) := by
  unfold bcastPreAccept
  rw [bcast_eq hs]
  refine OkO.some ?_
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  exact ⟨⟨r, (peers_ne hd).symm, hs⟩, hb, hcm⟩

/-- `startPhase1` of a batch of proposals (non-empty, of the system's shape) on a free slot of
the leader's row, given room in `ProposeChan`'s conservation for the batch. -/
theorem startPhase1_ok {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (hG : Good st r s) {q i : w32} (hq : q = rid32 r) (hb : InstB (Pf st) q i) (b : w32)
    (proposals : List Proposal) (hpok : ∀ p ∈ proposals, p.cmd.ok = true) (hne : proposals ≠ [])
    (hpq : ∀ c : Copy, pl (some c) = proposals.length → PQ (s.setInst q i c)) :
    Ok (startPhase1 s q i b proposals (proposals.map Proposal.cmd)) (GO st r) := by
  subst hq
  have hid := hG.si.id
  have hcm : cmdsOk (proposals.map Proposal.cmd) = true := by
    simp only [cmdsOk, List.all_eq_true, List.mem_map]
    rintro x ⟨p, hp, rfl⟩; exact hpok p hp
  obtain ⟨p0, ps, hps⟩ := List.exists_cons_of_ne_nil hne
  have hh : (proposals.map Proposal.cmd).head? = some p0.cmd := by rw [hps]; rfl
  obtain ⟨⟨seq, deps, ch⟩, hx, -⟩ :=
    updAttr_ok s (confOk hI hG.si) (proposals.map Proposal.cmd) 0 nilDeps (rid32 r)
  simp only [startPhase1, hx, hh, hb.inBox hI, Bool.not_true, Bool.false_eq_true, if_false]
  try tsimp []
  split
  · next outs heq =>
    have hp := OkO.of_eq (preAccept_out (st := st) (r := r) (by simp [hid]) hb b hcm _ _ _) heq
    refine Ok.ret ⟨Good.modLB (f := fun lb => { lb with preAcceptsSent := iw outs.length })
      (c := ?c) (lb := ?lb) ?G2 ?hc ?hlb ?hok rfl, hp⟩
    case hc => rw [updConf_inst]; exact setInst_self _ _ _ _
    case hlb => rfl
    case hok => exact ⟨hpok, hcm, by simp [newLB], by simp [newLB, InvOk]⟩
    case G2 =>
      refine Good.updConf'' (hG.setInstQ hb ?cok (hpq _ (by simp [pl, newLB]))) hb (by simp) _ _
      exact ⟨hcm, rfl, rfl, fun l hl => by
        simp only [Option.some.injEq] at hl; subst hl
        exact ⟨hpok, hcm, by simp [newLB], by simp [newLB, InvOk]⟩⟩
  · next hx =>
    exact (OkO.not_none (preAccept_out (st := st) (r := r) (by simp [hid]) hb b hcm _ _ _) hx).elim

/-! ## `handlePropose` -/

/-- The leader's state after `handlePropose`'s first lines: the request counted (`nReqs`, `used`),
`crtInstance[r] + 1`, the batch's `K` later proposals taken from `ProposeChan`. -/
def propS (s : RState) (cid rid : w32) (K : Nat) : RState :=
  { ({ s with nReqs := s.nReqs + 1, used := (cid, rid) :: s.used }.setCrt s.id (s.crt s.id + 1)) with
    proposeQ := s.proposeQ.drop K }

theorem propS_crt {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) (cid rid : w32) (K : Nat)
    (q : Fin nR) : (propS (st r) cid rid K).crt (rid32 q) =
      if q = r then (st r).crt (rid32 r) + 1 else (st r).crt (rid32 q) := by
  have hid0 := (hI r).id
  have hl := (hI r).lcrt
  simp only [propS, RState.crt, RState.setCrt, hid0, rid32_toNat]
  rw [getD_set_of_lt _ _ _ _ (by rw [hl]; exact r.isLt)]
  by_cases hq : q = r
  · subst hq; simp
  · simp [hq, Fin.val_ne_of_ne hq]

theorem propS_Pf {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {cid rid : w32}
    (hn : (st r).nReqs < 1048576) (K : Nat) :
    Pf (upd st r (propS (st r) cid rid K)) r = ((st r).crt (rid32 r)).toNat + 1 := by
  have hb0 := (hI r).budget
  have hinc : ((st r).crt (rid32 r) + 1).toNat = ((st r).crt (rid32 r)).toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  simp only [Pf, upd_self]; rw [propS_crt hI cid rid K r, if_pos rfl, hinc]

/-- `propS` is a valid state of the leader for the configuration where it replaced the leader's
(row `r` one instance longer). -/
theorem propose_SI {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {cid rid : w32}
    (hn : (st r).nReqs < 1048576) (hcpos : 0 ≤ cid.toInt) (K : Nat) :
    Mono r (st r) (propS (st r) cid rid K) ∧ InvS (upd st r (propS (st r) cid rid K)) := by
  have hs := hI r
  have hid0 := hs.id
  have hl := hs.lcrt
  have hb0 := hs.budget
  have hN : ((st r).crt (rid32 r)).toNat + 1 ≤ 1048576 := by omega
  have hinc : ((st r).crt (rid32 r) + 1).toNat = ((st r).crt (rid32 r)).toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  have hcrt := propS_crt (r := r) hI cid rid K
  have hM : Mono r (st r) (propS (st r) cid rid K) := by
    refine ⟨rfl, fun p h => List.mem_cons_of_mem _ h, ?_, fun q i h => h, fun _ _ _ h => h⟩
    rw [hcrt r, if_pos rfl, hinc]; omega
  have hP := Pf_upd_le hM
  have hPr : Pf (upd st r (propS (st r) cid rid K)) r = ((st r).crt (rid32 r)).toNat + 1 := by
    simp only [Pf, upd_self]; rw [hcrt r, if_pos rfl, hinc]
  have hPq : ∀ q, q ≠ r → Pf (upd st r (propS (st r) cid rid K)) q = Pf st q := by
    intro q hq; simp [Pf, upd_ne _ _ hq]
  have hSI : SI (Pf (upd st r (propS (st r) cid rid K))) r (propS (st r) cid rid K) := {
    id := hid0
    lcrt := by simp [propS, RState.setCrt, hl]
    lcut := hs.lcut
    lconf := hs.lconf
    nreq := by show (st r).nReqs + 1 ≤ _; omega
    budget := by
      rw [hcrt r, if_pos rfl, hinc]; show (st r).maxN.toNat + _ ≤ (st r).nReqs + 1; omega
    crt := by
      intro q; rw [hcrt q]; split
      · next h => subst h; rw [hPr, hinc]; exact Nat.le_refl _
      · next h => rw [hPq q h]; exact hs.crt q
    inst := fun q i c hc => ⟨(hs.inst q i c hc).1.mono hP, (hs.inst q i c hc).2⟩
    cut := hs.cut
    conf := hs.conf
    propQ := fun p hp => hs.propQ p (List.mem_of_mem_drop hp)
    usedPos := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hcpos
      · exact hs.usedPos p hp
    coord := hs.coord.mono_used (fun p hp => List.mem_cons_of_mem _ hp)
    wr := hs.wr
    pq := by
      obtain ⟨L, hc, hl'⟩ := hs.pq
      refine ⟨L, hc, ?_⟩
      show (List.drop K (st r).proposeQ).length + SumOn L (st r) ≤ (st r).nReqs + 1
      simp only [List.length_drop]; omega }
  refine ⟨hM, fun q => ?_⟩
  by_cases hq : q = r
  · subst hq; rw [upd_self]; exact hSI
  · rw [upd_ne _ _ hq]; exact (hI q).mono hP

/-- The new copy's proposals are `ProposeChan`'s one increase, with `nReqs + 1`. -/
theorem propose_room {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) (cid rid : w32) (K : Nat)
    {q i : w32} (hnone : (st r).inst q i = none) (p : Proposal) :
    ∀ c : Copy, pl (some c) = (p :: (st r).proposeQ.take K).length →
      PQ ((propS (st r) cid rid K).setInst q i c) := by
  intro c hc
  obtain ⟨L, hcov, hl⟩ := (hI r).pq
  have hcov' : CovL L (propS (st r) cid rid K) := hcov
  obtain ⟨L', hc', he⟩ := setInst_sum hcov' q i c
  refine ⟨L', hc', ?_⟩
  have h0 : pl ((propS (st r) cid rid K).inst q i) = 0 := by
    show pl ((st r).inst q i) = 0; rw [hnone]; rfl
  have e1 : SumOn L (propS (st r) cid rid K) = SumOn L (st r) := rfl
  rw [h0, e1, hc] at he
  show (List.drop K (st r).proposeQ).length + SumOn L' _ ≤ (st r).nReqs + 1
  simp only [List.length_cons, List.length_take, List.length_drop] at he ⊢
  omega

theorem stepClientRMW_ok (st : Fin nR → RState) (r : Fin nR) (hI : InvS st) (rid cid : w32)
    (k : w64) (d : Dep) (oldV newV : w64) (hk : k = 0) (hd : slt d.key 0 = true)
    (hc : sge cid 0 = true) (hn : (st r).nReqs < 1048576) (hu : (cid, rid) ∉ (st r).used) :
    Ok (stepClientRMW (st r) rid cid k d oldV newV) (Post st r) := by
  have hn' : ¬ (1048576 ≤ (st r).nReqs) := by omega
  have hcpos : 0 ≤ cid.toInt := by simpa [sge, sle] using hc
  tsimp [stepClientRMW, hk, hd, hc, hn', hu, beq_self_eq_true, Bool.and_self]
  have hid0 := (hI r).id
  -- H2b-R2's guard: the slot `(r, crt[r])` is free
  have hnone0 : (st r).inst (rid32 r) ((st r).crt (rid32 r)) = none := by
    cases hc : (st r).inst (rid32 r) ((st r).crt (rid32 r)) with
    | none => rfl
    | some c0 =>
      obtain ⟨⟨q', hq', hlt⟩, -⟩ := (hI r).inst _ _ c0 hc
      have := rid32_inj hq'; subst this
      simp only [Pf] at hlt; omega
  have hsd : slotDecided (st r) (st r).id ((st r).crt (st r).id) = false := by
    unfold slotDecided; rw [hid0, hnone0]
  -- H2b-R3: `ProposeChan` holds at most `nReqs < 2^20` proposals (`SI.pq`)
  have hpql : (st r).proposeQ.length ≤ (st r).nReqs := by
    obtain ⟨L, -, hl⟩ := (hI r).pq; omega
  have hq : ¬ ((st r).proposeQ.length + 1 ≥ 2 ^ 63) := by omega
  unfold handlePropose
  simp only []
  simp only [hq, ite_false]
  rw [if_neg (fun h' => absurd (h'.symm.trans hsd) (by decide))]
  unfold handleProposeBody
  simp only []
  refine Ok.mono (startPhase1_ok (propose_SI hI hn hcpos (cid := cid) (rid := rid) _).2
    (Good.refl' (propose_SI hI hn hcpos _).2) ?hq ?hb _ _ ?hpok ?hne ?hpq)
    (fun res h => Post.trans (propose_SI hI hn hcpos _).1 (GO.post h))
  case hq => simp [RState.setCrt, hid0]
  case hb =>
    refine ⟨r, by simp [RState.setCrt, hid0], ?_⟩
    rw [propS_Pf hI hn]
    show ((st r).crt (st r).id).toNat < _
    rw [hid0]; omega
  case hpok =>
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact (hI r).propQ p (List.mem_of_mem_take (by simpa [RState.setCrt] using hp))
  case hne => simp
  case hpq =>
    refine propose_room hI cid rid _ ?_ _
    simpa [RState.setCrt, RState.crt, hid0] using hnone0

end Perennial.gryff.pure.tot

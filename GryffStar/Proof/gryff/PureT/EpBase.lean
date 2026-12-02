/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/PureT/EpBase.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).
gryff-star (G1.2): the part's own (`SI`'s new fields: a copy's replacement keeps its bookkeeping's
proposals or fewer, `pl`; `committedHere`'s resubmission is a move, `Good.move`; the waiting list).

Unit A2 (totality): the EPaxos updates of a replica's state (`setInst`, `setCrt`,
`updateConflicts`, `updateCommitted`, `updateAttributes`, the broadcasts) against the invariant.
`Good st r s'`: the replica's new state `s'` keeps `Mono`, `SI` and its own `crtInstance[r]`.
-/
module

public import GryffStar.Proof.gryff.PureT.StepCoord

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.pure.tot

open model kahn

variable [GrN]

theorem getD_set_of_lt {α : Type} (l : List α) {n : Nat} (m : Nat) (d x : α) (hn : n < l.length) :
    (l.set n x).getD m d = if m = n then x else l.getD m d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : n = m
  · subst h; simp [hn]
  · simp [h, Ne.symm h]

theorem Pf_le {st : Fin nR → RState} (hI : InvS st) (q : Fin nR) : Pf st q ≤ 1048576 := by
  have := (hI q).budget; have := (hI q).nreq; simp only [Pf]; omega

theorem InstB.lt24 {st : Fin nR → RState} (hI : InvS st) {q i : w32} (h : InstB (Pf st) q i) :
    i.toNat < 1048576 := by
  obtain ⟨q', -, h⟩ := h; have := Pf_le hI q'; omega

theorem InstB.inBox {st : Fin nR → RState} (hI : InvS st) {q i : w32} (h : InstB (Pf st) q i) :
    inBox q i = true := by
  have h24 := h.lt24 hI
  obtain ⟨q', rfl, -⟩ := h
  have hq := rid32_toInt q'
  have hi := toInt_small (x := i) (by omega)
  unfold model.inBox
  simp only [SLOTS, sint.Z]
  apply decide_eq_true
  have := q'.isLt; have := nR_le_three
  omega

/-! ## `setInst`, `setCrt` -/

section
variable (s : RState) (q i : w32) (c : Copy)
@[simp] theorem setInst_inst (q' i' : w32) :
    (s.setInst q i c).inst q' i' = if q' = q ∧ i' = i then some c else s.inst q' i' := rfl
@[simp] theorem setInst_id : (s.setInst q i c).id = s.id := rfl
@[simp] theorem setInst_crtInstance : (s.setInst q i c).crtInstance = s.crtInstance := rfl
@[simp] theorem setInst_committedUpTo : (s.setInst q i c).committedUpTo = s.committedUpTo := rfl
@[simp] theorem setInst_conf : (s.setInst q i c).conf = s.conf := rfl
@[simp] theorem setInst_proposeQ : (s.setInst q i c).proposeQ = s.proposeQ := rfl
@[simp] theorem setInst_crt (x : w32) : (s.setInst q i c).crt x = s.crt x := rfl
@[simp] theorem setInst_tag : (s.setInst q i c).tag = s.tag := rfl
@[simp] theorem setInst_val : (s.setInst q i c).val = s.val := rfl
@[simp] theorem setInst_storeVT : (s.setInst q i c).storeVT = s.storeVT := rfl
@[simp] theorem setCrt_id (x : w32) : (s.setCrt q x).id = s.id := rfl
@[simp] theorem setCrt_inst (x : w32) : (s.setCrt q x).inst = s.inst := rfl
@[simp] theorem setCrt_tag (x : w32) : (s.setCrt q x).tag = s.tag := rfl
@[simp] theorem setCrt_storeVT (x : w32) : (s.setCrt q x).storeVT = s.storeVT := rfl
@[simp] theorem setCrt_committedUpTo (x : w32) : (s.setCrt q x).committedUpTo = s.committedUpTo := rfl
end

/-! ## `ProposeChan`'s conservation under an update (unit P's `PropQ`) -/

theorem sum_agree {L : List (w32 × w32)} {f g : w32 × w32 → Nat} (h : ∀ x ∈ L, f x = g x) :
    (L.map f).sum = (L.map g).sum := by
  rw [List.map_congr_left h]

theorem sum_update {L : List (w32 × w32)} (hn : L.Nodup) {a : w32 × w32} (ha : a ∈ L)
    {f g : w32 × w32 → Nat} (h : ∀ x, x ≠ a → f x = g x) :
    (L.map g).sum + f a = (L.map f).sum + g a := by
  induction L with
  | nil => cases ha
  | cons y L ih =>
    obtain ⟨hy, hn⟩ := List.nodup_cons.1 hn
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · have : (L.map f).sum = (L.map g).sum := sum_agree fun x hx => h x (fun e => hy (e ▸ hx))
      omega
    · have := ih hn ha
      have e : f y = g y := h y (fun e => hy (e ▸ ha))
      omega

theorem setInst_sum {t : RState} {L : List (w32 × w32)} (hc : CovL L t) (q i : w32) (c : Copy) :
    ∃ L', CovL L' (t.setInst q i c) ∧
      SumOn L' (t.setInst q i c) + pl (t.inst q i) = SumOn L t + pl (some c) := by
  have hf : ∀ x : w32 × w32, x ≠ (q, i) →
      pl ((t.setInst q i c).inst x.1 x.2) = pl (t.inst x.1 x.2) := by
    intro x hx
    rw [setInst_inst, if_neg (fun e => hx (Prod.ext e.1 e.2))]
  have hnew : pl ((t.setInst q i c).inst q i) = pl (some c) := by rw [setInst_inst, if_pos ⟨rfl, rfl⟩]
  by_cases ha : (q, i) ∈ L
  · refine ⟨L, ⟨hc.1, fun x hx => ?_⟩, ?_⟩
    · rw [hf x (fun e => hx (e ▸ ha))]; exact hc.2 x hx
    · unfold SumOn
      have := sum_update hc.1 ha (f := fun x => pl (t.inst x.1 x.2))
        (g := fun x => pl ((t.setInst q i c).inst x.1 x.2)) (fun x hx => (hf x hx).symm)
      simp only at this
      rw [hnew] at this; exact this
  · refine ⟨(q, i) :: L, ⟨List.nodup_cons.2 ⟨ha, hc.1⟩, fun x hx => ?_⟩, ?_⟩
    · have hx1 : x ≠ (q, i) := fun e => hx (e ▸ List.mem_cons_self)
      rw [hf x hx1]; exact hc.2 x (fun h => hx (List.mem_cons_of_mem _ h))
    · have h0 : pl (t.inst q i) = 0 := hc.2 (q, i) ha
      unfold SumOn
      simp only [List.map_cons, List.sum_cons]
      rw [hnew, h0, sum_agree (g := fun x => pl (t.inst x.1 x.2))
        (fun x hx => hf x (fun e => ha (e ▸ hx)))]
      omega

theorem PQ.setInst {s : RState} (h : PQ s) {q i : w32} {c : Copy} (hpl : pl (some c) ≤ pl (s.inst q i)) :
    PQ (s.setInst q i c) := by
  obtain ⟨L, hc, hl⟩ := h
  obtain ⟨L', hc', he⟩ := setInst_sum hc q i c
  exact ⟨L', hc', by simp only [setInst_proposeQ]; simp only [RState.setInst] at *; omega⟩

/-- A move of a copy's proposals to `ProposeChan` (its bookkeeping's emptied). -/
theorem PQ.move {s : RState} (h : PQ s) {q i : w32} {c : Copy} {X : List Proposal}
    (hx : X.length ≤ pl (s.inst q i)) (hc : pl (some c) = 0) :
    PQ ({ s with proposeQ := s.proposeQ ++ X }.setInst q i c) := by
  obtain ⟨L, hc1, hl⟩ := h
  have hc1' : CovL L { s with proposeQ := s.proposeQ ++ X } := hc1
  obtain ⟨L2, hc2, h2⟩ := setInst_sum hc1' q i c
  refine ⟨L2, hc2, ?_⟩
  have e1 : SumOn L { s with proposeQ := s.proposeQ ++ X } = SumOn L s := rfl
  have e4 : ({ s with proposeQ := s.proposeQ ++ X }).inst q i = s.inst q i := rfl
  rw [e1, e4, hc] at h2
  simp only [RState.setInst, List.length_append]
  simp only [RState.setInst] at h2
  omega

/-- Replica `r`'s new state keeps the invariant (and its own `crtInstance[r]`). -/
structure Good (st : Fin nR → RState) (r : Fin nR) (s' : RState) : Prop where
  mono : Mono r (st r) s'
  si : SI (Pf st) r s'
  crt : s'.crt (rid32 r) = (st r).crt (rid32 r)

theorem Good.refl {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) : Good st r (st r) :=
  ⟨Mono.refl _ _, hI r, rfl⟩

theorem Good.post {st : Fin nR → RState} {r : Fin nR} {s' : RState} {o : List Out}
    (h : Good st r s') (ho : ∀ x ∈ o, OutOk (Pf st) (upd st r s') x) : Post st r (s', o) :=
  Post.of h.mono h.crt h.si ho

theorem Good.setInst {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s)
    {q i : w32} {c : Copy} (hb : InstB (Pf st) q i) (hc : CopyOK q i c)
    (hpl : pl (some c) ≤ pl (s.inst q i)) : Good st r (s.setInst q i c) := by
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
      pq := hs.pq.setInst hpl }

/-- A copy at `r` replaced by one of the same instance, with its bookkeeping's shape and at most its
proposals. -/
theorem Good.setC {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s)
    {q i : w32} {c c' : Copy} (hc : s.inst q i = some c) (hcm : cmdsOk c'.cmds = true)
    (hl : c'.leader = c.leader) (hs : c'.slot = c.slot) (hlb : ∀ lb, c'.lb = some lb → LBok lb)
    (hpl : pl (some c') ≤ pl (some c)) : Good st r (s.setInst q i c') := by
  obtain ⟨hb, hcok⟩ := h.si.inst q i c hc
  exact h.setInst hb ⟨hcm, hl.trans hcok.leader, hs.trans hcok.slot, hlb⟩ (by rw [hc]; exact hpl)

/-- `waitingRecoveries` replaced by a list of instances with copies. -/
theorem Good.setWR {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s)
    {W : List (w32 × w32)} (hW : ∀ e ∈ W, (s.inst e.1 e.2).isSome) :
    Good st r { s with waitingRecoveries := W } := by
  refine ⟨h.mono.trans ⟨rfl, fun _ h => h, Nat.le_refl _, fun _ _ h => h, fun _ _ _ h => h⟩, ?_, h.crt⟩
  have hs := h.si
  exact {
    id := hs.id, lcrt := hs.lcrt, lcut := hs.lcut, lconf := hs.lconf, nreq := hs.nreq,
    budget := hs.budget, crt := hs.crt, inst := hs.inst, cut := hs.cut, conf := hs.conf,
    propQ := hs.propQ, usedPos := hs.usedPos, coord := hs.coord, wr := hW, pq := hs.pq }

theorem crt_setCrt {s : RState} (hl : s.crtInstance.length = nR) (q q' : Fin nR) (x : w32) :
    (s.setCrt (rid32 q') x).crt (rid32 q) = if q = q' then x else s.crt (rid32 q) := by
  simp only [RState.crt, RState.setCrt, rid32_toNat]
  rw [getD_set_of_lt _ _ _ _ (by rw [hl]; exact q'.isLt)]
  by_cases h : q = q'
  · subst h; simp
  · simp [h, Fin.val_ne_of_ne h]

theorem Good.setCrt {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s)
    {q' : Fin nR} (hq : q' ≠ r) {x : w32} (hx : x.toNat ≤ Pf st q') :
    Good st r (s.setCrt (rid32 q') x) := by
  have hl := h.si.lcrt
  have hown : (s.setCrt (rid32 q') x).crt (rid32 r) = s.crt (rid32 r) := by
    rw [crt_setCrt hl, if_neg (Ne.symm hq)]
  refine ⟨h.mono.trans ?_, ?_, hown.trans h.crt⟩
  · exact ⟨rfl, fun _ h => h, by rw [hown]; exact Nat.le_refl _,
      fun _ _ h => h, fun _ _ _ h => h⟩
  · have hs := h.si
    exact {
      id := hs.id, lcrt := by simp [RState.setCrt, hl], lcut := hs.lcut, lconf := hs.lconf,
      nreq := hs.nreq, budget := by rw [hown]; exact hs.budget
      crt := by
        intro q; rw [crt_setCrt hl]; split
        · next he => subst he; exact hx
        · exact hs.crt q
      inst := hs.inst, cut := hs.cut, conf := hs.conf, propQ := hs.propQ, usedPos := hs.usedPos,
      coord := hs.coord, wr := hs.wr, pq := hs.pq }

/-- The code's `if instance >= crtInstance[replica] { crtInstance[replica] = instance + 1 }` for an
instance some replica created (at the leader's own row it never fires). -/
theorem Good.raiseCrt {st : Fin nR → RState} {r : Fin nR} (hI : InvS st) {s : RState}
    (h : Good st r s) {q i : w32} (hb : InstB (Pf st) q i) :
    Good st r (if sge i (s.crt q) = true then s.setCrt q (i + 1) else s) := by
  split
  · next hge =>
    obtain ⟨q', rfl, hlt⟩ := hb
    have h24 := Pf_le hI q'
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    by_cases hq : q' = r
    · exfalso
      subst hq
      have hc : (s.crt (rid32 q')).toNat = Pf st q' := by rw [h.crt]; rfl
      have hcl : (s.crt (rid32 q')).toNat ≤ 1048576 := by omega
      have e1 := toInt_small (x := i) (by omega)
      have e2 := toInt_small (x := s.crt (rid32 q')) (by omega)
      simp only [sge, sle, decide_eq_true_eq, sint.Z] at hge
      omega
    · exact h.setCrt hq (by rw [hi1]; omega)
  · exact h

/-! ## `updateConflicts` -/

/-- One iteration of `updateConflicts`' loop. -/
def ucStep (s : RState) (q i seq : w32) : RState :=
  { s with
    conf := s.conf.set q.toNat (some (match s.confAt q.toNat with
        | some hi => if slt hi i then i else hi
        | none => i))
    maxSeqK0 := some (match s.maxSeqK0 with
        | some ms => if slt ms seq then seq else ms
        | none => seq) }

theorem uc_nil (s : RState) (q i seq : w32) : updateConflicts s [] q i seq = s := rfl

theorem uc_cons (s : RState) (c : Cmd) (cs : List Cmd) (q i seq : w32) :
    updateConflicts s (c :: cs) q i seq = updateConflicts (ucStep s q i seq) cs q i seq := by
  simp only [updateConflicts, List.forIn_cons]; rfl

theorem ucStep_conf (s : RState) (q i seq : w32) (n : Nat) (hi : w32)
    (h : (ucStep s q i seq).conf.getD n none = some hi) :
    s.conf.getD n none = some hi ∨ (n = q.toNat ∧ hi = i) := by
  simp only [ucStep] at h
  by_cases hlt : q.toNat < s.conf.length
  · rw [getD_set_of_lt _ _ _ _ hlt] at h
    split at h
    · next hn =>
      subst hn
      cases h
      cases hc : s.confAt q.toNat with
      | none => right; simp [hc]
      | some hh =>
        simp only [hc]
        split
        · right; simp
        · left; simpa [RState.confAt] using hc
    · left; exact h
  · have : s.conf.set q.toNat (some (match s.confAt q.toNat with
        | some hi => if slt hi i = true then i else hi
        | none => i)) = s.conf := List.set_eq_of_length_le (by omega)
    rw [this] at h
    left; exact h

theorem updateConflicts_eq (s : RState) (cmds : List Cmd) (q i seq : w32) :
    ∃ cf ms, updateConflicts s cmds q i seq = { s with conf := cf, maxSeqK0 := ms } ∧
      cf.length = s.conf.length ∧
      ∀ n hi, cf.getD n none = some hi → s.conf.getD n none = some hi ∨ (n = q.toNat ∧ hi = i) := by
  induction cmds generalizing s with
  | nil => exact ⟨s.conf, s.maxSeqK0, rfl, rfl, fun n hi h => Or.inl h⟩
  | cons c cs ih =>
    obtain ⟨cf, ms, he, hl, hcf⟩ := ih (ucStep s q i seq)
    refine ⟨cf, ms, by rw [uc_cons, he]; rfl, by rw [hl]; simp [ucStep], ?_⟩
    intro n hi hn
    rcases hcf n hi hn with h1 | h1
    · exact ucStep_conf s q i seq n hi h1
    · exact Or.inr h1

theorem Good.updConf {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s)
    (cmds : List Cmd) {q' : Fin nR} {i : w32} (hi : (s.inst (rid32 q') i).isSome) (seq : w32) :
    Good st r (updateConflicts s cmds (rid32 q') i seq) := by
  obtain ⟨cf, ms, he, hl, hcf⟩ := updateConflicts_eq s cmds (rid32 q') i seq
  rw [he]
  refine ⟨h.mono.trans ⟨rfl, fun _ h => h, Nat.le_refl _,
    fun _ _ h => h, fun _ _ _ h => h⟩, ?_, h.crt⟩
  have hs := h.si
  exact {
    id := hs.id, lcrt := hs.lcrt, lcut := hs.lcut, lconf := by simp [hl, hs.lconf], nreq := hs.nreq,
    budget := hs.budget, crt := hs.crt, inst := hs.inst,
    cut := hs.cut
    conf := by
      intro q hh hc
      simp only [RState.confAt] at hc
      rcases hcf q.val hh hc with h1 | ⟨h2, h3⟩
      · exact hs.conf q hh (by simp only [RState.confAt]; exact h1)
      · subst h3
        rw [rid32_toNat] at h2
        have : q = q' := Fin.ext h2
        subst this; exact hi
    propQ := hs.propQ, usedPos := hs.usedPos, coord := hs.coord, wr := hs.wr
    pq := by
      obtain ⟨L, hc, hl⟩ := hs.pq
      exact ⟨L, hc, by simpa [SumOn] using hl⟩ }

@[simp] theorem updConf_id (s : RState) (cmds : List Cmd) (q i seq : w32) :
    (updateConflicts s cmds q i seq).id = s.id := by
  obtain ⟨cf, ms, he, -⟩ := updateConflicts_eq s cmds q i seq; rw [he]
@[simp] theorem updConf_inst (s : RState) (cmds : List Cmd) (q i seq : w32) :
    (updateConflicts s cmds q i seq).inst = s.inst := by
  obtain ⟨cf, ms, he, -⟩ := updateConflicts_eq s cmds q i seq; rw [he]
@[simp] theorem updConf_proposeQ (s : RState) (cmds : List Cmd) (q i seq : w32) :
    (updateConflicts s cmds q i seq).proposeQ = s.proposeQ := by
  obtain ⟨cf, ms, he, -⟩ := updateConflicts_eq s cmds q i seq; rw [he]

/-! ## `updateAttributes`, `updateCommitted` -/

theorem updAttr_ok (s : RState)
    (hconf : ∀ q : Nat, q < nR → ∀ hi, s.confAt q = some hi →
      inBox (BitVec.ofNat 32 q) hi = true ∧ (s.inst (BitVec.ofNat 32 q) hi).isSome)
    (cmds : List Cmd) (seq : w32) (deps : Deps) (rep : w32) :
    OkO (updateAttributes s cmds seq deps rep) (fun _ => True) := by
  simp only [updateAttributes]
  apply OkO.bind
  refine (OkO.loop _ _ _ (fun _ _ => True) trivial ?_).mono (fun _ _ => ?_)
  · intro pre q post b hl _
    have hq : q < nR := by
      have : q ∈ replicaNats := by rw [hl]; simp
      simpa [replicaNats] using this
    split
    · exact OkO.some trivial
    · apply OkO.bind
      refine (OkO.loop _ _ _ (fun _ _ => True) trivial ?_).mono (fun _ _ => OkO.some trivial)
      intro pre' c post' b' _ _
      split
      · next hi hc =>
        split
        · obtain ⟨h1, h2⟩ := hconf q hq hi hc
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
          simp only [h1, if_true, hw]
          split <;> exact OkO.some trivial
        · exact OkO.some trivial
      · exact OkO.some trivial
  · apply OkO.bind
    refine (OkO.loop _ _ _ (fun _ _ => True) trivial ?_).mono (fun _ _ => OkO.some trivial)
    intro pre' c post' b' _ _
    split
    · split <;> exact OkO.some trivial
    · exact OkO.some trivial

theorem confOk {st : Fin nR → RState} (hI : InvS st) {r : Fin nR} {s : RState} (h : SI (Pf st) r s) :
    ∀ q : Nat, q < nR → ∀ hi, s.confAt q = some hi →
      inBox (BitVec.ofNat 32 q) hi = true ∧ (s.inst (BitVec.ofNat 32 q) hi).isSome := by
  intro q hq hi hc
  have h1 := h.conf ⟨q, hq⟩ hi hc
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 h1
  exact ⟨(h.inst _ _ c hc').1.inBox hI, h1⟩

theorem advanceCut_ok (s : RState) (q : w32) (hq : ∃ q' : Fin nR, q = rid32 q')
    (hc : ∀ j : w32, (s.inst q j).isSome → j.toNat < 1048576) :
    ∀ f (k : w32), (k = -1 ∨ k.toNat < 1048576) →
      1048576 - (if k = -1 then 0 else k.toNat + 1) < f →
      ∃ k', advanceCut s q f k = some k' ∧ (k' = -1 ∨ k'.toNat < 1048576) := by
  intro f
  induction f with
  | zero => intro k _ h; omega
  | succ f ih =>
    intro k hk hf
    have hj : (k + 1).toNat = if k = -1 then 0 else k.toNat + 1 := by
      split
      · next h => subst h; rfl
      · rcases hk with hk | hk
        · contradiction
        · rw [BitVec.toNat_add]; simp; omega
    have hb : inBox q (k + 1) = true := by
      obtain ⟨q', rfl⟩ := hq
      have hq2 := rid32_toInt q'
      have hj24 : (k + 1).toNat ≤ 1048576 := by
        rw [hj]; split
        · omega
        · rcases hk with hk | hk
          · contradiction
          · omega
      have hi := toInt_small (x := k + 1) (by omega)
      unfold inBox
      simp only [SLOTS, sint.Z]
      apply decide_eq_true
      have := q'.isLt
      omega
    simp only [advanceCut, hb, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · next c hcs =>
      split
      · have hlt := hc (k + 1) (by rw [hcs]; rfl)
        have hne : k + 1 ≠ -1 := by
          intro h; rw [h] at hlt; simp at hlt
        apply ih (k + 1) (Or.inr hlt)
        rw [if_neg hne]; rw [hj] at hlt ⊢
        generalize (if k = -1 then 0 else k.toNat + 1) = a at hf hlt ⊢
        omega
      · exact ⟨k, rfl, hk⟩
    · exact ⟨k, rfl, hk⟩

theorem Good.updCommitted {st : Fin nR → RState} (hI : InvS st) {r : Fin nR} {s : RState}
    (h : Good st r s) (q' : Fin nR) : OkO (updateCommitted s (rid32 q')) (Good st r) := by
  have hc : ∀ j : w32, (s.inst (rid32 q') j).isSome → j.toNat < 1048576 := by
    intro j hj
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
    exact (h.si.inst _ _ c hc).1.lt24 hI
  obtain ⟨k', hk', hk'b⟩ := advanceCut_ok s (rid32 q') ⟨q', rfl⟩ hc (SLOTS.toNat + 1)
    (s.cut (rid32 q')) (h.si.cut q') (by simp only [SLOTS]; split <;> omega)
  simp only [updateCommitted, hk']
  refine OkO.some ⟨h.mono.trans ⟨rfl, fun _ h => h, Nat.le_refl _,
    fun _ _ h => h, fun _ _ _ h => h⟩, ?_, h.crt⟩
  have hs := h.si
  have hl := hs.lcut
  exact {
    id := hs.id, lcrt := hs.lcrt, lcut := by simp [Deps.setAt, hl], lconf := hs.lconf,
    nreq := hs.nreq, budget := hs.budget, crt := hs.crt, inst := hs.inst
    cut := by
      intro q
      simp only [RState.cut, Deps.at, Deps.setAt, rid32_toNat]
      rw [getD_set_of_lt _ _ _ _ (by rw [hl]; have := q'.isLt; have := nR_le_three; omega)]
      split
      · exact hk'b
      · have := hs.cut q; simpa [RState.cut, Deps.at, rid32_toNat] using this
    conf := hs.conf, propQ := hs.propQ, usedPos := hs.usedPos, coord := hs.coord, wr := hs.wr
    pq := hs.pq }

/-- `committedHere`'s resubmission: the copy's proposals moved to `ProposeChan`. -/
theorem Good.move {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    {c : Copy} {lb : LB} (hc : s.inst q i = some c) (hlb : c.lb = some lb) :
    Good st r ({ s with proposeQ := s.proposeQ ++ lb.clientProposals }.setInst q i
      { c with lb := some { lb with clientProposals := [] } }) := by
  obtain ⟨hb, hcok⟩ := h.si.inst q i c hc
  have hLB := hcok.lb lb hlb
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
        · next he =>
          obtain ⟨rfl, rfl⟩ := he; cases hc'
          exact ⟨hb, hcok.cmds, hcok.leader, hcok.slot, fun lb' h' => by
            simp only [Option.some.injEq] at h'; subst h'
            exact ⟨by simp, hLB.cmds, hLB.reps, hLB.inv⟩⟩
        · exact hs.inst q' i' c' hc'
      cut := hs.cut
      conf := by
        intro q' hi hh
        simp only [setInst_inst]
        split
        · rfl
        · exact hs.conf q' hi hh
      propQ := by
        intro p hp
        simp only [setInst_proposeQ, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hs.propQ p hp
        · exact hLB.props p hp
      usedPos := hs.usedPos, coord := hs.coord
      wr := by
        intro e he
        simp only [setInst_inst]
        split
        · rfl
        · exact hs.wr e he
      pq := hs.pq.move (by rw [hc]; simp [pl, hlb]) (by simp [pl]) }

/-- Any copy at replica `r` (with the given state) is of an instance some replica created. -/
theorem Good.copy {st : Fin nR → RState} {r : Fin nR} {s : RState} (h : Good st r s) {q i : w32}
    {c : Copy} (hc : s.inst q i = some c) : InstB (Pf st) q i ∧ CopyOK q i c :=
  h.si.inst q i c hc

end Perennial.gryff.pure.tot

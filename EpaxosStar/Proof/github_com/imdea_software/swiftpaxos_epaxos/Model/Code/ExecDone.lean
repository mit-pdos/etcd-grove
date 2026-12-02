/-
The executor ends an instance (`CSys.instDone`; after `Epaxos/`'s `Model/Proof/ExecDone.lean`): the
instance moves from the component to the log (the code's `Status = EXECUTED`, which is not a
protocol status: the core is unchanged). The execution sequence (log, then component) is
unchanged, so are the executed slots (`lexec`) and the global sequences.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecCmd

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs

namespace ExecOrd

theorem invExec_instDone {S : CSys} (h0 : PH S) (hX : InvExec S) {i : Nat} {x : InstId}
    {rest : List InstId} {w : InstRec WCmd} (hi : i < nR) (hcur : S.execCur i = x :: rest)
    (hw : (S.core.rs i).inst x = some w) (hidx : S.execIdx i = (w.cmds.getD []).length) :
    InvExec (S.instDone i x rest) := by
  have hcne : S.execCur i ≠ [] := by rw [hcur]; simp
  obtain ⟨done, C, hsort, hCn, hdone, hready, hclosed, hscc, -⟩ := (hX.cursor i hi).2 hcne
  obtain ⟨w0, hw0, hst, hcm, hxl⟩ := hready x (by rw [hcur]; simp)
  rw [hw] at hw0; cases hw0
  have hcvx : S.committedVal x (valOf w) := committedVal_of_rec h0.reach hw hst
  have elog : (S.instDone i x rest).execLog = upd S.execLog i (S.execLog i ++ [x]) := rfl
  have ecur : (S.instDone i x rest).execCur = upd S.execCur i rest := rfl
  have eidx : (S.instDone i x rest).execIdx = upd S.execIdx i 0 := rfl
  have ecore : (S.instDone i x rest).core = S.core := rfl
  -- the sorted component: `done`, then `x`, then `rest`
  have hsn : (done ++ x :: rest).Nodup := by
    rw [← hcur, ← hsort]; exact (List.mergeSort_perm C _).nodup_iff.mpr hCn
  have hmemC : ∀ y, y ∈ C ↔ y ∈ done ++ x :: rest := by
    intro y; rw [← hcur, ← hsort]; exact (mem_sccSort _ C y).symm
  have hxrest : x ∉ rest := (List.nodup_cons.mp (List.nodup_append.mp hsn).2.1).1
  have hes : ∀ r, (S.instDone i x rest).eseq r = S.eseq r := by
    intro r; simp only [CSys.eseq, elog, ecur, upd_apply]
    split
    · rename_i h; subst h; rw [hcur]; simp
    · rfl
  have hlx : ∀ r k, (S.instDone i x rest).lexec r k = S.lexec r k := by
    intro r k
    unfold CSys.lexec CSys.curSlots
    simp only [elog, ecur, eidx, ecore, upd_apply]
    split
    · rename_i h; subst h
      rw [hcur]
      have hall : (blk (S.core.rs r) k x).filter (fun e => decide (e.1.2 < S.execIdx r)) =
          blk (S.core.rs r) k x := by
        rw [List.filter_eq_self]
        intro e he
        obtain ⟨h0e, h1, -⟩ := (mem_blk _ _ _ e).mp he
        simp only [cmdsAt, hw, Option.bind_some] at h1
        simp only [decide_eq_true_eq]; omega
      have hz : ∀ y, (blk (S.core.rs r) k y).filter (fun e => decide (e.1.2 < 0)) = [] := by
        intro y; rw [List.filter_eq_nil_iff]; intro a _; simp
      cases rest with
      | nil => simp only [slotsOn_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hall]
      | cons y ys => simp only [slotsOn_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hall, hz, upd_same]
    · rfl
  have hready' : ∀ r y, S.ready r y → y ≠ x ∨ r ≠ i → (S.instDone i x rest).ready r y := by
    intro r y ⟨w1, h1, h2, h3, h4⟩ hne
    refine ⟨w1, h1, h2, h3, ?_⟩
    rw [elog, upd_apply]; split
    · rename_i h; subst h
      intro hm; rcases List.mem_append.mp hm with hm | hm
      · exact h4 hm
      · simp only [List.mem_singleton] at hm; subst hm; simp at hne
    · exact h4
  refine
    { hX with
      logNodup := fun r hr => ?_
      logCommitted := fun r hr y hy => ?_
      logClosed := fun r hr y hy z hz => ?_
      cursor := fun r hr => ?_
      wPrefix := fun r hr k => by rw [hlx]; exact hX.wPrefix r hr k
      storeOk := fun r hr k => by rw [hlx]; exact hX.storeOk r hr k
      inGlobal := fun r hr k pre e post h => by rw [hlx] at h; exact hX.inGlobal r hr k pre e post h
      reach := fun r hr a b ha hab => by rw [hes] at ha ⊢; exact hX.reach r hr a b ha hab
      ord := fun r hr l1 l2 a b he => by rw [hes] at he; exact hX.ord r hr l1 l2 a b he
      gloc := fun k e he => by
        obtain ⟨r, hr, h⟩ := hX.gloc k e he; exact ⟨r, hr, by rw [hlx]; exact h⟩
      exeUpTo := fun r hr q hq n hn => by
        rw [elog, upd_apply]; split
        · rename_i h; subst h; exact List.mem_append_left _ (hX.exeUpTo r hr q hq n hn)
        · exact hX.exeUpTo r hr q hq n hn }
  · -- logNodup
    rw [elog, upd_apply]; split
    · rename_i h; subst h
      exact List.nodup_append.mpr ⟨hX.logNodup r hr, by simp, fun a ha b hb e => by
        simp only [List.mem_singleton] at hb; subst hb; subst e; exact hxl ha⟩
    · exact hX.logNodup r hr
  · -- logCommitted
    rw [elog, upd_apply] at hy; split at hy
    · rename_i h; subst h
      rcases List.mem_append.mp hy with hy | hy
      · exact hX.logCommitted r hr y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact ⟨w, hw, hst, hcm, hcvx⟩
    · exact hX.logCommitted r hr y hy
  · -- logClosed
    rw [elog, ecur]
    by_cases h : r = i
    · subst h
      rw [upd_same, upd_same]
      rw [elog, upd_same] at hy
      have hclog : ∀ z, z ∈ S.execLog r ∨ z ∈ x :: rest →
          z ∈ S.execLog r ++ [x] ∨ z ∈ rest := by
        rintro z (hz | hz)
        · exact Or.inl (List.mem_append_left _ hz)
        · rcases List.mem_cons.mp hz with hz | hz
          · subst hz; exact Or.inl (by simp)
          · exact Or.inr hz
      rcases List.mem_append.mp hy with hy | hy
      · exact hclog z (by rw [← hcur]; exact hX.logClosed r hr y hy z hz)
      · simp only [List.mem_singleton] at hy; subst hy
        rcases hclosed y ((hmemC y).mpr (by simp)) z hz with h1 | h1
        · exact Or.inl (List.mem_append_left _ h1)
        · rcases List.mem_append.mp ((hmemC z).mp h1) with h2 | h2
          · exact Or.inl (List.mem_append_left _ (hdone z h2))
          · exact hclog z (Or.inr h2)
    · rw [upd_other _ _ _ _ h, upd_other _ _ _ _ h]
      rw [elog, upd_other _ _ _ _ h] at hy
      exact hX.logClosed r hr y hy z hz
  · -- cursor
    rw [ecur, eidx, ecore, elog]
    by_cases h : r = i
    · subst h
      rw [upd_same, upd_same, upd_same]
      refine ⟨fun _ => rfl, fun hne => ⟨done ++ [x], C, by rw [hsort, hcur]; simp, hCn,
        fun y hy => ?_, fun y hy => ?_, fun y hy z hz => ?_, hscc, fun y w' _ _ => Nat.zero_le _⟩⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (hdone y hy)
        · exact List.mem_append_right _ hy
      · have hyx : y ≠ x := fun e => hxrest (e ▸ hy)
        have := hready' r y (hready y (by rw [hcur]; exact List.mem_cons_of_mem _ hy)) (Or.inl hyx)
        simpa [CSys.ready, elog] using this
      · rcases hclosed y hy z hz with h1 | h1
        · exact Or.inl (List.mem_append_left _ h1)
        · exact Or.inr h1
    · rw [upd_other _ _ _ _ h, upd_other _ _ _ _ h, upd_other _ _ _ _ h]
      obtain ⟨c1, c2⟩ := hX.cursor r hr
      refine ⟨c1, fun hne => ?_⟩
      obtain ⟨d, C', a1, a2, a3, a4, a5, a6, a7⟩ := c2 hne
      refine ⟨d, C', a1, a2, a3, fun y hy => ?_, a5, a6, a7⟩
      have := hready' r y (a4 y hy) (Or.inr h)
      simpa [CSys.ready, elog] using this

end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

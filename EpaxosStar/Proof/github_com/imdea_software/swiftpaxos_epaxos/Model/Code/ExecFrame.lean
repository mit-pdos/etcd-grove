/-
`InvExec` under the steps that change the protocol system (`core`) but not the executor
(notes/epaxos-optimized-quorum-plan.md §12.4; ported from `Epaxos/`'s `Model/Proof/ExecFrame.lean`).

Along a protocol run from a reachable core, a record held committed stays committed with its value
(`reach_ck`, `ComKeep.lean`) and decided values only accumulate (`committedVal_mono`): so the
executed instances, the component being executed (its sort: `sccSort_congr`), the executed
sequences (`lexec_congr`) and the decided graph out of the execution sequences are kept
(`invExec_core`). What a handler step adds (its sends, re-proposals, a new owner, the proposals its
bookkeeping holds) is in `HPart`, proved per step.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecCore

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

open github_com.imdea_software.swiftpaxos_epaxos.kvs

namespace ExecOrd

/-! ## The protocol facts as hypotheses -/

/-- M2's Agreement and Visibility of every reachable core (hypotheses of the preservation). -/
def PHyp : Prop :=
  (∀ T : Sys WCmd, Reachable T → agreement T) ∧ (∀ T : Sys WCmd, Reachable T → visibility T)

theorem PH.of {S : CSys} (hP : PHyp) (hR : Reachable S.core) : PH S := ⟨hR, hP.1 _ hR, hP.2 _ hR⟩

theorem reachable_of_reach {S S' : Sys WCmd} (hR : Reachable S) (h : Reach S S') : Reachable S' := by
  obtain ⟨t, h0⟩ := hR
  exact ⟨t, reach_trans h0 h⟩

/-! ## The component order under a change of the records -/

theorem sccSort_congr {σ σ' : RState WCmd} {C : List InstId}
    (h : ∀ x ∈ C, (σ'.inst x).map (·.seq) = (σ.inst x).map (·.seq)) : sccSort σ' C = sccSort σ C := by
  have hle : ∀ a ∈ C, ∀ b ∈ C, sccLe σ' a b = sccLe σ a b := by
    intro a ha b hb; simp only [sccLe, h a ha, h b hb]
  unfold sccSort
  refine List.Perm.eq_of_pairwise (le := fun a b => sccLe σ a b = true) ?_ ?_ ?_ ?_
  · intro a b _ _ h1 h2; exact sccLe_antisymm σ a b h1 h2
  · have hp := List.pairwise_mergeSort (le := sccLe σ') (fun a b c => sccLe_trans σ' a b c)
      (sccLe_total σ') C
    refine hp.imp_of_mem (fun {a b} ha hb hab => ?_)
    rw [← hle a (List.mem_mergeSort.mp ha) b (List.mem_mergeSort.mp hb)]; exact hab
  · exact List.pairwise_mergeSort (fun a b c => sccLe_trans σ a b c) (sccLe_total σ) C
  · exact (List.mergeSort_perm C _).trans (List.mergeSort_perm C _).symm

/-! ## Committed records kept -/

section
variable {σ σ' : RState WCmd} (hck : CK σ σ') {x : InstId} {w : InstRec WCmd}
  (hw : σ.inst x = some w) (hs : stCOMMITTED ≤ w.status)
include hck hw hs

theorem cmdsAt_keep : cmdsAt σ' x = cmdsAt σ x := by
  obtain ⟨w', hw', _, hc, _, _⟩ := hck x w hw hs
  simp [cmdsAt, hw, hw', hc]

theorem seq_keep : (σ'.inst x).map (·.seq) = (σ.inst x).map (·.seq) := by
  obtain ⟨w', hw', _, _, hq, _⟩ := hck x w hw hs
  simp [hw, hw', hq]

theorem depEdge_keep (y : InstId) : depEdge σ' x y ↔ depEdge σ x y := by
  obtain ⟨w', hw', _, _, _, hd⟩ := hck x w hw hs
  constructor
  · rintro ⟨w2, h2, h3, h4⟩
    rw [hw'] at h2; cases h2
    exact ⟨w, hw, h3, by rw [← hd]; exact h4⟩
  · rintro ⟨w2, h2, h3, h4⟩
    rw [hw] at h2; cases h2
    exact ⟨w', hw', h3, by rw [hd]; exact h4⟩

end

theorem mem_of_head {α : Type} {l : List α} {x : α} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => cases h
  | cons a t => simp only [List.head?_cons, Option.some.injEq] at h; simp [h]

/-! ## The executed sequences -/

theorem blk_congr {σ σ' : RState WCmd} {k : w64} {y : InstId} (h : cmdsAt σ' y = cmdsAt σ y) :
    blk σ' k y = blk σ k y := by
  simp only [blk, h]

theorem slotsOn_congr_cmds (σ σ' : RState WCmd) (k : w64) :
    ∀ (xs : List InstId), (∀ y ∈ xs, cmdsAt σ' y = cmdsAt σ y) →
      CSys.slotsOn σ' xs k = CSys.slotsOn σ xs k
  | [], _ => rfl
  | y :: ys, h => by
    rw [slotsOn_eq, slotsOn_eq, List.flatMap_cons, List.flatMap_cons, ← slotsOn_eq,
      ← slotsOn_eq, blk_congr (h y (by simp)),
      slotsOn_congr_cmds σ σ' k ys (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- `lexec` is kept when the executor's state is and the records of the logged instances and of
the head are. -/
theorem lexec_congr (S S' : CSys) (r : Nat) (hlog : S'.execLog r = S.execLog r)
    (hcur : S'.execCur r = S.execCur r) (hidx : S'.execIdx r = S.execIdx r)
    (hin : ∀ y ∈ S.execLog r ++ (S.execCur r).take 1,
      cmdsAt (S'.core.rs r) y = cmdsAt (S.core.rs r) y)
    (k : w64) : S'.lexec r k = S.lexec r k := by
  unfold CSys.lexec CSys.curSlots
  rw [hlog, hcur, hidx, slotsOn_congr_cmds _ _ k _ (fun y hy => hin y (List.mem_append_left _ hy))]
  cases hc : S.execCur r with
  | nil => rfl
  | cons x rest =>
    dsimp only
    rw [slotsOn_congr_cmds _ _ k [x] (fun y hy => hin y (List.mem_append_right _ (by
      rw [hc]; simpa using hy)))]

/-! ## The decided graph -/

theorem tg_mono' {R R' : InstId → InstId → Prop} (hR : ∀ a b, R a b → R' a b) {a b : InstId}
    (h : Relation.TransGen R a b) : Relation.TransGen R' a b := by
  induction h with
  | single h => exact .single (hR _ _ h)
  | tail _ h ih => exact .tail ih (hR _ _ h)

section
variable {S S' : CSys} (hcv : ∀ x v, S.committedVal x v → S'.committedVal x v)
include hcv

theorem tg_mono {a b : InstId} (h : Relation.TransGen S.dEdge a b) :
    Relation.TransGen S'.dEdge a b := by
  refine tg_mono' (fun c d h => ?_) h
  obtain ⟨v, hv, h1, h2⟩ := h; exact ⟨v, hcv _ _ hv, h1, h2⟩

theorem sccOrd_mono {a b : InstId} (h : S.sccOrd a b) : S'.sccOrd a b := by
  obtain ⟨va, vb, h1, h2, h3⟩ := h; exact ⟨va, vb, hcv _ _ h1, hcv _ _ h2, h3⟩

variable (h0 : PH S) (hX : InvExec S) (h0' : PH S')
include h0 hX h0'

/-- Decided edges out of an execution sequence are kept when decided values are only added. -/
theorem dEdge_keep {r : Nat} (hr : r < nR) {a b : InstId} (ha : a ∈ S.eseq r) :
    S'.dEdge a b ↔ S.dEdge a b := by
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    obtain ⟨w, -, -, -, hc, -⟩ := eseq_info h0 hX hr ha
    have := h0'.uniq hv (hcv _ _ hc)
    subst this
    exact ⟨_, hc, h1, h2⟩
  · rintro ⟨v, hv, h1, h2⟩
    exact ⟨v, hcv _ _ hv, h1, h2⟩

theorem tg_keep {r : Nat} (hr : r < nR) {a b : InstId} (ha : a ∈ S.eseq r)
    (h : Relation.TransGen S'.dEdge a b) : Relation.TransGen S.dEdge a b := by
  induction h with
  | single h => exact .single ((dEdge_keep hcv h0 hX h0' hr ha).mp h)
  | tail h1 h2 ih =>
    exact .tail ih ((dEdge_keep hcv h0 hX h0' hr (reach_tg h0 hX hr ha ih)).mp h2)

end

/-! ## What a handler step must show -/

/-- The conjuncts of `InvExec` on the outbox, the proposals, the owners and the bookkeeping: what
a handler step changes besides the core. -/
structure HPart (S : CSys) : Prop where
  outboxSuffix : ∀ fr to, ∃ W, S.core.net fr to = W ++ S.outbox fr to
  slotsVal : ∀ x v, S.committedVal x v → v.cmds = noop ∨
    ∃ ps, S.owner x = some ps ∧ v.cmds = ps.map (·.cmd)
  ownerInit : ∀ x c s d, OwnInit S.core x c s d → ∃ ps, S.owner x = some ps ∧ c = ps.map (·.cmd)
  ownerOps : ∀ x ps, S.owner x = some ps → ∀ p ∈ ps, (x.q, p) ∈ S.ops
  tokSlot : ∀ (s s' : Slot) (p p' : Proposal WCmd), s ≠ s' → S.slotOp s = some p →
    S.slotOp s' = some p' → p.cid = p'.cid → S.propDead s.1 ∨ S.propDead s'.1
  tokChan : ∀ (i : Nat) (p : Proposal WCmd) (s : Slot) (p' : Proposal WCmd), p ∈ S.proposeChan i →
    S.slotOp s = some p' → p'.cid = p.cid → S.propDead s.1
  chanOnce : ∀ (i j n m : Nat) (p p' : Proposal WCmd), (S.proposeChan i)[n]? = some p →
    (S.proposeChan j)[m]? = some p' → p.cid = p'.cid → i = j ∧ n = m
  chanOps : ∀ (i : Nat) (p : Proposal WCmd), p ∈ S.proposeChan i → (i, p) ∈ S.ops
  ownerLb : ∀ r x w lb ps, (S.core.rs r).inst x = some w → w.lb = some lb →
    lb.clientProposals = some ps → r = x.q ∧ S.owner x = some ps
  ownerName : ∀ x ps, S.owner x = some ps → (x.i : Int) ≤ (S.core.rs x.q).crtInstance x.q

theorem InvExec.hpart {S : CSys} (hX : InvExec S) : HPart S :=
  ⟨hX.outboxSuffix, hX.slotsVal, hX.ownerInit, hX.ownerOps, hX.tokSlot, hX.tokChan, hX.chanOnce, hX.chanOps,
    hX.ownerLb, hX.ownerName⟩

/-! ## The frame -/

/-- **Frame for the protocol steps.** The core moves along a protocol run, the executors' state,
the store, the global sequences, the outputs and the ops are kept, the ops of the executed slots
are kept, and the handler's part holds. -/
theorem invExec_core {S S' : CSys} (h0 : PH S) (h0' : PH S') (hX : InvExec S)
    (hRc : Reach S.core S'.core)
    (hlog : S'.execLog = S.execLog) (hcur : S'.execCur = S.execCur) (hidx : S'.execIdx = S.execIdx)
    (hst : S'.store = S.store) (heu : S'.execedUpTo = S.execedUpTo) (hg : S'.gexec = S.gexec)
    (hf : S'.fired = S.fired) (hops : S'.ops = S.ops)
    (hso : ∀ k e, e ∈ S.gexec k → S'.slotOp e.1 = S.slotOp e.1)
    (hH : HPart S') : InvExec S' := by
  have hck : ∀ p, CK (S.core.rs p) (S'.core.rs p) := reach_ck h0.reach hRc
  have hcv : ∀ x v, S.committedVal x v → S'.committedVal x v :=
    fun x v h => committedVal_mono hRc h
  have hes : ∀ r, S'.eseq r = S.eseq r := by intro r; simp only [CSys.eseq, hlog, hcur]
  have hlx : ∀ r < nR, ∀ k, S'.lexec r k = S.lexec r k := by
    intro r hr k
    refine lexec_congr S S' r (by rw [hlog]) (by rw [hcur]) (by rw [hidx]) (fun y hy => ?_) k
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨w, hw, hs, -⟩ := hX.logCommitted r hr y h
      exact cmdsAt_keep (hck r) hw hs
    · have hne : S.execCur r ≠ [] := by intro e; rw [e] at h; simp at h
      obtain ⟨-, -, -, -, -, hrd, -⟩ := (hX.cursor r hr).2 hne
      obtain ⟨w, hw, hs, -⟩ := hrd y (List.mem_of_mem_take h)
      exact cmdsAt_keep (hck r) hw hs
  have hready : ∀ r x, S.ready r x → S'.ready r x := by
    intro r x h
    obtain ⟨w, hw, hs, hc, hn⟩ := h
    obtain ⟨w', hw', hs', hc', -⟩ := hck r x w hw hs
    exact ⟨w', hw', hs', by rw [hc']; exact hc, by rw [hlog]; exact hn⟩
  refine
    { outboxSuffix := hH.outboxSuffix
      logNodup := fun r hr => by rw [hlog]; exact hX.logNodup r hr
      logCommitted := fun r hr x hx => ?_
      logClosed := fun r hr x hx y hy => ?_
      cursor := fun r hr => ?_
      wPrefix := fun r hr k => by rw [hlx r hr, hg]; exact hX.wPrefix r hr k
      storeOk := fun r hr k => by rw [hlx r hr, hst]; exact hX.storeOk r hr k
      inGlobal := fun r hr k pre e post h => by
        rw [hlx r hr] at h; rw [hg]; exact hX.inGlobal r hr k pre e post h
      slotsVal := hH.slotsVal
      ownerInit := hH.ownerInit
      ownerOps := hH.ownerOps
      opsOk := fun i p h => by rw [hops] at h; exact hX.opsOk i p h
      opsNodup := by rw [hops]; exact hX.opsNodup
      opSlot := fun k k' e e' p p' he he' h1 h2 h3 => ?_
      gNodup := fun k => by rw [hg]; exact hX.gNodup k
      gEntry := fun k e he => ?_
      firedOk := fun cid o => ?_
      reach := fun r hr a b ha hab => ?_
      ord := fun r hr l1 l2 a b he h1 h2 ht => ?_
      gloc := fun k e he => ?_
      tokSlot := hH.tokSlot
      tokChan := hH.tokChan
      chanOnce := hH.chanOnce
      chanOps := hH.chanOps
      execLo := fun r hr q hq => by rw [heu]; exact hX.execLo r hr q hq
      exeUpTo := fun r hr q hq n hn => by
        rw [heu] at hn; rw [hlog]; exact hX.exeUpTo r hr q hq n hn
      ownerLb := hH.ownerLb
      ownerName := hH.ownerName }
  · -- logCommitted
    rw [hlog] at hx
    obtain ⟨w, hw, hs, hc, hv⟩ := hX.logCommitted r hr x hx
    obtain ⟨w', hw', hs', hc', hq', hd'⟩ := hck r x w hw hs
    refine ⟨w', hw', hs', by rw [hc']; exact hc, ?_⟩
    have : valOf w' = valOf w := by simp only [valOf, hc', hq', hd']
    rw [this]; exact hcv _ _ hv
  · -- logClosed
    rw [hlog] at hx
    obtain ⟨w, hw, hs, -⟩ := hX.logCommitted r hr x hx
    rw [hlog, hcur]
    exact hX.logClosed r hr x hx y ((depEdge_keep (hck r) hw hs y).mp hy)
  · -- cursor
    refine ⟨fun h => by rw [hcur] at h; rw [hidx]; exact (hX.cursor r hr).1 h, fun hne => ?_⟩
    rw [hcur] at hne
    obtain ⟨done, C, h1, h2, h3, h4, h5, h6, h7⟩ := (hX.cursor r hr).2 hne
    have hcom : ∀ x ∈ C, ∃ w, (S.core.rs r).inst x = some w ∧ stCOMMITTED ≤ w.status := by
      intro x hx
      have hx' : x ∈ done ++ S.execCur r := by rw [← h1]; exact List.mem_mergeSort.mpr hx
      rcases List.mem_append.mp hx' with h | h
      · obtain ⟨w, hw, hs, -⟩ := hX.logCommitted r hr x (h3 x h); exact ⟨w, hw, hs⟩
      · obtain ⟨w, hw, hs, -⟩ := h4 x h; exact ⟨w, hw, hs⟩
    refine ⟨done, C, ?_, h2, fun x hx => by rw [hlog]; exact h3 x hx,
      fun x hx => by rw [hcur] at hx; exact hready r x (h4 x hx), fun x hx y hy => ?_,
      fun x hx y hy => ?_, fun x w' hx hw' => ?_⟩
    · rw [hcur, sccSort_congr (fun x hx => ?_)]
      · exact h1
      · obtain ⟨w, hw, hs⟩ := hcom x hx
        exact seq_keep (hck r) hw hs
    · obtain ⟨w, hw, hs⟩ := hcom x hx
      rw [hlog]
      exact h5 x hx y ((depEdge_keep (hck r) hw hs y).mp hy)
    · rcases h6 x hx y hy with e | ht
      · exact Or.inl e
      · refine Or.inr (tg_mono' (fun a b h => ?_) ht)
        obtain ⟨hab, ha, hb⟩ := h
        obtain ⟨w, hw, hs⟩ := hcom a ha
        exact ⟨(depEdge_keep (hck r) hw hs b).mpr hab, ha, hb⟩
    · rw [hcur] at hx
      obtain ⟨w, hw, hs, -, -⟩ := h4 x (mem_of_head hx)
      obtain ⟨w2, hw2, -, hc, -⟩ := hck r x w hw hs
      rw [hw'] at hw2; cases hw2
      rw [hidx, hc]
      exact h7 x w hx hw
  · -- opSlot
    rw [hg] at he he'
    rw [hso _ _ he] at h1; rw [hso _ _ he'] at h2
    exact hX.opSlot k k' e e' p p' he he' h1 h2 h3
  · -- gEntry
    rw [hg] at he
    obtain ⟨d1, d2, d0, ⟨p, hp, hpc⟩, v, hv, hv'⟩ := hX.gEntry k e he
    exact ⟨d1, d2, fun k' hk' => by rw [hg]; exact d0 k' hk', ⟨p, by rw [hso _ _ he]; exact hp, hpc⟩,
      v, hcv _ _ hv, hv'⟩
  · -- firedOk
    rw [hf, hg, hX.firedOk cid o]
    constructor
    · rintro ⟨e, p, h1, h2, h3, h4⟩
      exact ⟨e, p, h1, by rw [hso _ _ h1]; exact h2, h3, h4⟩
    · rintro ⟨e, p, h1, h2, h3, h4⟩
      exact ⟨e, p, h1, by rw [← hso _ _ h1]; exact h2, h3, h4⟩
  · -- reach
    rw [hes] at ha ⊢
    exact hX.reach r hr a b ha ((dEdge_keep hcv h0 hX h0' hr ha).mp hab)
  · -- ord
    rw [hes] at he
    have ha : a ∈ S.eseq r := by rw [he]; exact List.mem_append_left _ h1
    obtain ⟨c1, c2⟩ := hX.ord r hr l1 l2 a b he h1 h2 (tg_keep hcv h0 hX h0' hr ha ht)
    exact ⟨tg_mono hcv c1, sccOrd_mono hcv c2⟩
  · -- gloc
    rw [hg] at he
    obtain ⟨r, hr, h⟩ := hX.gloc k e he
    exact ⟨r, hr, by rw [hlx r hr]; exact h⟩

/-! ## Released instances -/

/-- Released instances stay released when decided values are only added and every bookkeeping
holding proposals had them before. -/
theorem propDead_keep {S S' : CSys} (hcv : ∀ x v, S.committedVal x v → S'.committedVal x v)
    (hcp : ∀ x w' lb' ps, (S'.core.rs x.q).inst x = some w' → w'.lb = some lb' →
      lb'.clientProposals = some ps →
      ∃ w lb, (S.core.rs x.q).inst x = some w ∧ w.lb = some lb ∧ lb.clientProposals = some ps)
    (x : InstId) (h : S.propDead x) : S'.propDead x := by
  obtain ⟨⟨v, h1, h2⟩, h4⟩ := h
  refine ⟨⟨v, hcv _ _ h1, h2⟩, fun w' lb' hw' hlb' => ?_⟩
  cases hc : lb'.clientProposals with
  | none => rfl
  | some ps =>
    obtain ⟨w, lb, hw, hlb, hps⟩ := hcp x w' lb' ps hw' hlb' hc
    rw [h4 w lb hw hlb] at hps; cases hps

end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

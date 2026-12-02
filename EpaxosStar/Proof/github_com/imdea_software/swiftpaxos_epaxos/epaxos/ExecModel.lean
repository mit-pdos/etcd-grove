/-
The executor's pure side over the code-level system (the part `EpaxosStar/`'s own; `Epaxos/`'s
`ExecModel.lean` ported to `CSys`, plan §12.12): the replica's graph as a `tarjan.Gr` over the
executor's view `(σ, log)` (replica state from `repFrag`, executed log from `exFrag`), the relation
between the views before and after executed instances (`ExRel`: the state is unchanged, the log
grows; the executor no longer writes the protocol state, `CStep.instDone`), the bridge from
`tarjan.pop_ready` to `sccReadyAt` (what `ep_execSCC` takes), and the sort: `sort.Sort(nodeArray(list))`'s
result is `sccSort` (`sort_eq_sccSort`, over the model's `Int` seqs: the code's `int32` seqs read by
`sint.Z`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.Tarjan
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostExec

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos

open tarjan model

variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

/-- `x` is held committed with commands (what `strongconnect` requires of a node besides "not
executed"). -/
def rdAt (σ : RS) (x : InstId) : Prop :=
  ∃ w, σ.inst x = some w ∧ stCOMMITTED ≤ w.status ∧ w.cmds ≠ none

/-- The replica's graph, read off the executor's view (edges: `deps`; executed: in the log; ready:
committed with commands). -/
def gr (σ : RS) (log : List InstId) : Gr InstId := ⟨depEdge σ, (· ∈ log), rdAt σ⟩

theorem readyAt_iff (σ : RS) (log : List InstId) (x : InstId) :
    readyAt σ log x ↔ (gr σ log).rd x ∧ ¬ (gr σ log).ex x := by
  unfold readyAt gr rdAt
  constructor
  · rintro ⟨w, h1, h2, h3, h4⟩; exact ⟨⟨w, h1, h2, h3⟩, h4⟩
  · rintro ⟨⟨w, h1, h2, h3⟩, h4⟩; exact ⟨w, h1, h2, h3, h4⟩

/-- **A component Tarjan pops is one the executor may start** (`pop_ready`'s conclusion, read
over `gr σ log`, is `sccReadyAt σ log`). -/
theorem sccReadyAt_of_pop (σ : RS) (log C : List InstId) (hne : C ≠ [])
    (h : C.Nodup ∧ (∀ x ∈ C, (gr σ log).rd x ∧ ¬ (gr σ log).ex x) ∧
      (∀ x ∈ C, ∀ y, (gr σ log).E x y → (gr σ log).ex y ∨ y ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ C, x = y ∨
        Relation.TransGen (fun a b => (gr σ log).E a b ∧ a ∈ C ∧ b ∈ C) x y)) :
    sccReadyAt σ log C := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨hne, h1, fun x hx => (readyAt_iff σ log x).2 (h2 x hx), h3, h4⟩

/-- The executor's view after some instances were executed: the same replica state, a longer
log. -/
def ExRel (v v' : RS × List InstId) : Prop := v'.1 = v.1 ∧ ∃ l, v'.2 = v.2 ++ l

theorem ExRel.refl (v : RS × List InstId) : ExRel v v := ⟨rfl, [], by simp⟩

theorem ExRel.trans {v1 v2 v3 : RS × List InstId} (h1 : ExRel v1 v2) (h2 : ExRel v2 v3) :
    ExRel v1 v3 := by
  obtain ⟨e1, l1, f1⟩ := h1
  obtain ⟨e2, l2, f2⟩ := h2
  exact ⟨e2.trans e1, l1 ++ l2, by rw [f2, f1, List.append_assoc]⟩

/-- `instDone` (`ep_instDone`): the log grows by one. -/
theorem ExRel.done (σ : RS) (log : List InstId) (x : InstId) : ExRel (σ, log) (σ, log ++ [x]) :=
  ⟨rfl, [x], rfl⟩

theorem ExRel.gE {v v' : RS × List InstId} (h : ExRel v v') :
    (gr v'.1 v'.2).E = (gr v.1 v.2).E := by
  show depEdge v'.1 = depEdge v.1; rw [h.1]

theorem ExRel.grd {v v' : RS × List InstId} (h : ExRel v v') :
    (gr v'.1 v'.2).rd = (gr v.1 v.2).rd := by
  show rdAt v'.1 = rdAt v.1; rw [h.1]

theorem ExRel.executed {v v' : RS × List InstId} (h : ExRel v v') {x : InstId}
    (hx : (gr v.1 v.2).ex x) : (gr v'.1 v'.2).ex x := by
  obtain ⟨-, l, e⟩ := h
  show x ∈ v'.2
  rw [e]; exact List.mem_append_left _ hx

/-- After executing the instances `l`, the executed set is the old one and `l`. -/
theorem ExRel.ex_iff (σ : RS) (log l : List InstId) (z : InstId) :
    (gr σ (log ++ l)).ex z ↔ (gr σ log).ex z ∨ z ∈ l := by
  show z ∈ log ++ l ↔ z ∈ log ∨ z ∈ l
  exact List.mem_append

/-! ## The sort -/

/-- **The sort.** A permutation `ys` of the component in which no element is `keyLt`-below an
earlier one (`sort.Sort`'s result, `nodeArray.Less` on the instances' ids and seqs) is the
model's `sccSort`. -/
theorem sort_eq_sccSort (σ : RS) (C ys : List InstId) (hp : ys.Perm C)
    (hs : ∀ (i j : Nat) (xi xj : InstId), ys[i]? = some xi → ys[j]? = some xj → i < j →
      ¬ ExecOrd.keyLt σ xj xi) :
    ys = sccSort σ C := by
  have hys : ys.Pairwise (fun a b => sccLe σ a b = true) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [ExecOrd.sccLe_iff]
    exact hs i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  exact List.Perm.eq_of_pairwise (le := fun a b => sccLe σ a b = true)
    (fun a b _ _ h1 h2 => ExecOrd.sccLe_antisymm σ a b h1 h2) hys
    (List.pairwise_mergeSort (ExecOrd.sccLe_trans σ) (ExecOrd.sccLe_total σ) C)
    (hp.trans (List.mergeSort_perm C (sccLe σ)).symm)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos

/-
Lean-first (no Rocq counterpart).

# Parity B2: the disk's log at least as long as the boot log (`BootLen`)

`NodeFactsD`'s and `UndoFacts`' last conjuncts (#33 parity B2, Sim round 29, lead-approved): in a
bootstrapped run, a node's disk log, and the disk an unmade write's undo record reverts to, are at least
as long as the boot log. A write truncates the log at its first entry's index and appends its (nonempty)
entries, a `Ready` without entries or snapshot leaves the log the disk's, and a restart's disk is a disk
or an undo record's. What the harness's restart reads (`simPreD_bootLen`, `simPreD_undoBootLen`): raft's
`restartAtApiSpec` takes `γ.bootLen ≤ σ.last`, and `node.start` must not redo the boot write on a killed
node's disk.

(The prefix form `bootLog R <+: _` is not kept: at a `Ready` whose entries start at index 1, its conflict
with the disk's boot entry is excluded only by raft's own `reBoot <+:` invariant, which its API does not
export and `RaftLaws`' log matching does not give.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.StmtsB2

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace AntSim

open GMap go_etcd_io.raft.v3

section bootLen
variable [GooseExts]

/-- The boot log has at most one entry. -/
theorem bootLog_length_le_one (R : RunCfg) : (bootLog R).length ≤ 1 := by
  unfold bootLog; split <;> simp

/-- The boot-log bound of a log. -/
def BootLen (R : RunCfg) (l : List EntryM) : Prop := R.boot = true → (bootLog R).length ≤ l.length

/-- A nonempty log is long enough. -/
theorem bootLen_of_ne_nil {R : RunCfg} {l : List EntryM} (h : l ≠ []) : BootLen R l := fun _ => by
  have := bootLog_length_le_one R
  have : 0 < l.length := List.length_pos_iff.mpr h
  omega

/-- A write keeps the bound. -/
theorem bootLen_write {R : RunCfg} {d : DurW} (m : MemRec) (h : BootLen R d.log) :
    BootLen R (d.write m).log := by
  unfold DurW.write
  cases he : m.ents.head? with
  | none => exact h
  | some e0 =>
    apply bootLen_of_ne_nil
    have hne : m.ents ≠ [] := fun h' => by rw [h'] at he; cases he
    simp [hne]

/-- Writes in order keep the bound. -/
theorem bootLen_foldl {R : RunCfg} (ms : List MemRec) {d : DurW} (h : BootLen R d.log) :
    BootLen R (ms.foldl DurW.write d).log := by
  induction ms generalizing d with
  | nil => exact h
  | cons m ms ih => exact ih (bootLen_write m h)

/-- A `Ready` without a snapshot keeps the bound on raft's full log (its entries appended after the
disk's prefix, or none and the full log the disk's). -/
theorem bootLen_ready {R : RunCfg} {n : Fin R.N} {v : NodeView} {r : RState} {rd : ReadyD}
    (hro : ReadyOutP R n v r rd) (hsn : rd.snap = none) (h : BootLen R v.dur.log) :
    BootLen R r.full := by
  obtain ⟨-, -, -, -, -, hne, hents, -⟩ := hro
  cases he : rd.ents with
  | nil => rw [hne hsn he]; exact h
  | cons e0 es =>
    have h0 := (hents e0 (by rw [he]; rfl)).1
    rw [h0, he]
    exact bootLen_of_ne_nil (by simp)

/-- `NodeFactsD`'s boot-log bound. -/
theorem NodeFactsD.bootLen {R : RunCfg} {n : Fin R.N} {v : NodeView} (h : NodeFactsD R n v) :
    BootLen R v.dur.log :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- `NodeFactsD`'s `SelfMatchLe`. -/
theorem NodeFactsD.selfMatch {R : RunCfg} {n : Fin R.N} {v : NodeView} (h : NodeFactsD R n v) :
    SelfMatchLe (nodeId n) v.ps v.qs :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The disk's boot-log bound**, from `AntSimD`. -/
theorem antSimD_bootLen {R : RunCfg} {dec : CCDec} {S : AntCheck.State} {V : Fin R.N → NodeView}
    {net : List Msg} {xnet : List XMsg} (h : AntSimD R dec S V net xnet) (n : Fin R.N) :
    R.boot = true → (bootLog R).length ≤ (V n).dur.log.length :=
  (h.2.2.2.2 n).2.2.2.2.2.2.2.1.bootLen

/-- **An undo record's disk's boot-log bound**, from `AntSimD`. -/
theorem antSimD_undoBootLen {R : RunCfg} {dec : CCDec} {S : AntCheck.State} {V : Fin R.N → NodeView}
    {net : List Msg} {xnet : List XMsg} (h : AntSimD R dec S V net xnet) (n : Fin R.N) (d : DurW)
    (hd : (V n).undo = some d) : R.boot = true → (bootLog R).length ≤ d.log.length :=
  ((h.2.2.2.2 n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd).2.2.2

/-- **The disk's boot-log bound**, from `SimPreD` (what the harness's restart reads). -/
theorem simPreD_bootLen {R : RunCfg} {dec : CCDec} {S : AntCheck.State} {V : Fin R.N → NodeView}
    {net : List Msg} {xnet : List XMsg} {evs : List AntCheck.Event} {G : RaftFacts}
    (h : SimPreD R dec S V net xnet evs G) (n : Fin R.N) :
    R.boot = true → (bootLog R).length ≤ (V n).dur.log.length :=
  antSimD_bootLen h.2.1 n

/-- **An (unmade) undo record's disk's boot-log bound**, from `SimPreD`. -/
theorem simPreD_undoBootLen {R : RunCfg} {dec : CCDec} {S : AntCheck.State} {V : Fin R.N → NodeView}
    {net : List Msg} {xnet : List XMsg} {evs : List AntCheck.Event} {G : RaftFacts}
    (h : SimPreD R dec S V net xnet evs G) (n : Fin R.N) (d : DurW) (hd : (V n).undo = some d) :
    R.boot = true → (bootLog R).length ≤ d.log.length :=
  antSimD_undoBootLen h.2.1 n d hd

end bootLen

end AntSim
end EtcdGrove
end Perennial

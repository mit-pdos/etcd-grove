/-
Lean-first (no Rocq counterpart). #33 parity B1: **a node taking an input** (`node.tick`,
`node.campaign`, `node.propose`, `node.step`, `node.unreachable`, ...: the `RawNode` call, then
`input`'s drain), the steps their proofs share, over `HarnessRun.lean`'s `nodeOwn` at `Fin R.N`
(S4's `HarnessRunLaws.lean`, generalized):
- `nodeRaft_open`, `nodeOwn_idle_open`: node `j` between inputs opened into its `RawNode` and the
  rest, with what makes a drain's loop head of it after the input (`nodeOwn … (.loop …)`);
- `view_input`: the view notes the input (`Quiet.input`, `antSim_quiet`), in an update of the run's
  invariant, with lower bounds of the sent lists that have the input's message;
- `causeOwn_noRecv`: the cause cell after an input not a message's (`nil`);
- `nodeOwn_drained_idle`: after a drain not caused by a message, node `j` is between inputs again.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessPersist
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.Scope

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `lcpLen` is at most its left list's length. -/
theorem lcpLen_le_left : ∀ (l l' : List EntryM), lcpLen l l' ≤ l.length
  | [], _ => by simp [lcpLen]
  | _ :: _, [] => by simp [lcpLen]
  | a :: l, b :: l' => by
    unfold lcpLen
    split
    · have := lcpLen_le_left l l'; simp only [List.length_cons]; omega
    · simp

/-- Noting an input keeps the view's entries normal, given the input's message's. -/
theorem viewNormal_noteInput {v : AntSim.NodeView} {inp : AntSim.Input} (hN : ViewNormal v)
    (hm : ∀ m, inp.cause = some m → AllNormal m.entries ∧ uint.Z m.index < 2 ^ 61 ∧
      uint.Z m.logterm < 2 ^ 61 ∧ m.ty ≠ .propose) :
    ViewNormal (v.noteInput inp) :=
  ⟨hN.1, fun m h => hm m h⟩

/-- `RsView` reads none of the term, the ceiling, `psnap`, the node constant; nor the view's input
fields (`noteInput`). (The reported role, which no input moves, by `rfl` by default.) -/
theorem rsView_noteInput {rs rs' : RNState} {v : AntSim.NodeView} (inp : AntSim.Input)
    (h : RsView rs v)
    (hphs : rs'.phs = rs.phs) (hdur : rs'.dur = rs.dur) (hdel : rs'.delivered = rs.delivered)
    (hsteps : rs'.steps = rs.steps) (hun : rs'.unpersisted = rs.unpersisted) (hflw : rs'.flw = rs.flw)
    (hrole : rs'.role = rs.role := by rfl) :
    RsView rs' (v.noteInput inp) := by
  unfold RsView at h ⊢
  rw [hphs, hdur, hdel, hsteps, hun, hflw, hrole]
  exact h

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-! ## The invariant is timeless -/

instance raftFactsOwn_timeless (γ : RaftNames) (G : AntSim.RaftFacts) :
    Timeless (raftFactsOwn (GF := GF) γ G) := by
  unfold raftFactsOwn; infer_instance

/-- **The cause cell after an input not a message's**: `nil`. -/
theorem causeOwn_noRecv (γ : AntNames) (j : Fin γ.R.N) (v : AntSim.NodeView) (inp : AntSim.Input)
    (h : inp.byE ≠ go!"recv") :
    ⊢ causeOwn (GF := GF) γ j (v.noteInput inp) null := by
  unfold causeOwn
  simp only [AntSim.NodeView.noteInput, h, false_and, ↓reduceIte]
  iunfold pendingCause
  ileft
  ipureintro; exact ⟨rfl, rfl⟩

/-! ## The input noted in the view -/

end laws

end AntHarness
end EtcdGrove
end Perennial

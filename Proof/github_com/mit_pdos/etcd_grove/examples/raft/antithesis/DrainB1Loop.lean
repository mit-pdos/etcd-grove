/-
Lean-first (no Rocq counterpart). #33 parity B1, driver group E (`node.drain`): **the drain's loop
head and its silent steps** (S4's `DrainLoop`, over the parity `nodeOwn`):
- `view_quiet`: a step that reports nothing (`QuietIn`: the loop's exit at `HasReady` false, a
  `Ready` the driver does not report) moves node `j`'s view in the run's invariant (as
  `HarnessInput.view_input` for an input);
- `nodeOwn_loop_open` / `nodeOwn_loop_close`: the `.loop` phase opened to the `RawNode` and the rest;
- `drain_exit`: `HasReady` false at the loop head, the view moved to the node's state
  (`QuietIn.noReady`), the node drained.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainSteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessInput

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The Sim's reported role string determines the pre-candidate flag and the protocol role (a
pre-candidate's protocol role a follower). -/
theorem roleStr_inj {p p' : Bool} {r r' : Role} (h : AntSim.roleStr p r = AntSim.roleStr p' r')
    (hp : p = true → r = .follower) (hp' : p' = true → r' = .follower) : p = p' ∧ r = r' := by
  cases p <;> cases p' <;> cases r <;> cases r' <;>
    simp_all [AntSim.roleStr, AntSim.roleOf] <;> revert h <;> decide

/-- **Go's role string of the last reported role, against the view's** (`RsView`'s role clause):
the view's pre-candidate flag is Go's, its protocol role `roleProto`'s. -/
theorem rsView_role {rs : RNState} {v : AntSim.NodeView} (hrv : RsView rs v)
    (hpre : v.pre = true → v.ps.role = .follower) :
    decide (rs.role = StatePreCandidate) = v.pre ∧ roleProto rs.role = v.ps.role := by
  have h := hrv.2.2.2.2.2.2.1
  rw [roleStr_go] at h
  refine roleStr_inj h ?_ hpre
  intro hp
  simp only [decide_eq_true_eq] at hp
  rw [hp]
  simp [roleProto, StatePreCandidate, StateCandidate, StateLeader]

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- The run's initial voters' ids (`nodeOwn`'s storage and configuration). -/
abbrev votersW (γ : AntNames) : List w64 := (List.range γ.R.K).map fun (i : Nat) => W64 ((i : Int) + 1)

/-- **The loop head but the `RawNode`** (`nodeOwn`'s `.loop` phase at the client's record `rs`). -/
def loopRest (γ : AntNames) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView) (net₀ : List Msg)
    (xnet₀ : List XMsg) (rs : RNState) : IProp GF :=
  iprop(∃ (d ms hsl cl csl : Loc) (role : GoString) (applied : w64) (si : Loc),
    n.[H.node, go!"disk"] ↦□ d ∗ nodeMemB1 n ∗
    n.[H.node, go!"store"] ↦ ms ∗ n.[H.node, go!"role"] ↦ role ∗
    n.[H.node, go!"hs"] ↦ hsl ∗ n.[H.node, go!"cause"] ↦ cl ∗ n.[H.node, go!"applied"] ↦ applied ∗
    n.[H.node, go!"conf"] ↦ csl ∗ viewFrag γ j v ∗ nodeLive γ j ∗ diskOwn d v.dur ∗
    nodeStor si ms (votersW γ) (HardStateM.mk v.dur.term v.dur.vote v.dur.commit) ∗
    ⌜rs.storage = interface.ok ⟨go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.bootStorage.ty, #si⟩⌝ ∗
    nodeRaft γ j rs ∗
    ⌜v.alive = true ∧ role = AntSim.roleS v ∧ uint.nat applied = v.delivered.length⌝ ∗
    hsRO hsl (HardStateM.mk v.dur.term v.dur.vote v.dur.commit) ∗
    csPts csl DFrac.discard (ConfStateM.mk (votersW γ) [] [] [] false) false ∗ readsOwn γ v ∗
    ⌜v.conf = γ.R.c0⌝ ∗ sentLb γ net₀ ∗ xsentLb γ xnet₀ ∗ causeOwn γ j v cl)

end laws

end AntHarness
end EtcdGrove
end Perennial

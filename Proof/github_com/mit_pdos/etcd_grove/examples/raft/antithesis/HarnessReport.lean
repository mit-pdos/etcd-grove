/-
Lean-first (no Rocq counterpart). #33 parity B1: **a report through the run's invariant** (S4's
`DrainReports.report_au`, generalized to `Fin R.N`, the extra-network `xnet` and the Sim's `SimStep`),
shared by every report a node makes (`node.start`'s `boot`, the drain's):

- `factsExt`: raft's facts grown at the invariant's mask (what a report's caller supplies;
  `factsExt_none`: nothing grown);
- `antRun_snoc`: the run's pure facts after a report (the stream's bounds from the receipts' fit);
- `report_upd`: from the report's Sim step (`hstep`, the report's `.stmt`), its receipt, the node's
  view fragment and `live` token, `reports γ.strm [ev] Φ` (`node.emit`'s premise): the invariant
  opened, raft's facts grown, the stream's half given to the recorder; at the commit the report
  appended, the view moved to `v'`, the messages `add`, `xadd` sent.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessPersist
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessInput

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! ## The run after a report -/

section pure
variable [GooseExts]

theorem weight_sum' (evs : List AntCheck.Event) :
    (evs.map AntCheck.Event.weight).sum = (evs.map AntCheck.Event.size).sum + 2 * evs.length := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, AntCheck.Event.weight, ih]
    omega

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- **Raft's facts grown, related to the old by `Q`** (persistent; what a report's caller
supplies): any lawful facts `G0`, owned, extend at the invariant's mask to facts `G` with `Q G0 G`.
(`factsExt_none`: `G = G0`.) -/
def factsExt (γ : AntNames) (Q : AntSim.RaftFacts → AntSim.RaftFacts → Prop) : IProp GF :=
  iprop(∀ G0 : AntSim.RaftFacts, ⌜AntSim.RaftLaws G0⌝ -∗ raftFactsOwn γ.raft.raftNames G0 ={⊤ \ ↑antN}=∗
    ∃ G : AntSim.RaftFacts, raftFactsOwn γ.raft.raftNames G ∗ ⌜Q G0 G⌝)

theorem factsExt_none (γ : AntNames) : ⊢ factsExt (GF := GF) γ (fun G0 G => G = G0) := by
  unfold factsExt
  iintro %G0 %_ #HF
  imodintro
  iexists G0
  iframe HF
  ipureintro; rfl

end proof

end AntHarness
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*node).tick()`, `node.tick.specB2`.
(Until 2026-11-28 it was in `SpecsB2.lean`, beside B1's spec of this file, removed with B1's proofs.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessDur

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- **`(*node).tick()` under B2** (the shape of every input call's, `campaign`, `propose`,
`readIndex`, `unreachable`, `transferLeader`, `step`: B1's text over the B2 vocabulary, `DrainB2` for
`DrainB1`; the others' below are stated with their B1 premises the same way). The node is alive
(`nodeOwnB2HD … false`: `run`'s loop calls the input functions only while `!n.dead`; a dead node's
view may be frozen mid-drain and its `RawNode` record unconstrained; #33 parity B2 callee round 1,
lead-approved). -/
abbrev node.tick.specB2 : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 31)] (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (v : AntSim.NodeView) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ nodeOwnB2HD c γ j n v .idle none false ∗ nodeExitB2 c γ q ∗ threadTok ∗ ⌜DrainB2 γ.scope γ.mode⌝ }}
    (App (Val (n @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.ty @!! go!"tick")) (Val #()))
  {{ (v' : AntSim.NodeView), RET #(); nodeOwnB2 c γ j n v' .drained ∗ nodeExitB2 c γ q ∗ threadTok ∗
      ⌜v'.byE = go!"tick"⌝ }}

end spec

end AntHarness
end EtcdGrove
end Perennial

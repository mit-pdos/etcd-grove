/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*Cluster).run(n)`, `Cluster.run.specB2`.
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

/-- **`(*Cluster).run(n)` under B2**: node `j`'s goroutine from `down` (fresh, or killed: a restart);
it ends at the stop, or dead: then its `RawNode` vacated (raft's vacate law), its state deposited in
the `mu` lock (`down[j] = true`, `downInvB2`); either way `nodesWg.Done()` with its shares
(`nodeDoneB2`). -/
abbrev Cluster.run.specB2 : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 31)] (c : Loc) (γ : AntNamesB2) (n : Loc) (j : Fin γ.R.N) (ns : List Loc)
    (v : AntSim.NodeView) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      antClusterB2 c γ ∗ nodeROB2 c γ n j ∗ clusterRO c ns γ.mode ∗ ⌜ns[j.val]? = some n⌝ ∗ nodeOwnB2 c γ j n v .down ∗
      netAdder c γ.toAntNames q ∗ runLive γ q ∗ threadTok ∗ nodeDoneB2 c γ q ∗ ⌜DrainB2 γ.scope γ.mode⌝ }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster.ty @!! go!"run")) (Val #n))
  {{ RET #(); threadTok }}

end spec

end AntHarness
end EtcdGrove
end Perennial

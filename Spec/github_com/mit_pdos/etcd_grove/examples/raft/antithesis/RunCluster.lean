/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `RunCluster(cfg, mode)`, `RunCluster.specB2`.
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
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- **`RunCluster(cfg, mode)` under B2's mask** (`RunCluster.spec`'s text at `b2Scope`; the thread
bound leaves room for the `nodesWg` slots the node goroutines lend out, at most `R.N ≤ 5` (`InScope`:
`Nodes ∈ {3, 5}`): `sync.tokJoin.lendLawCtr_of_bound` at `K = 5`; #33 parity B2, harness rounds 31-32,
lead-approved, interim). -/
abbrev RunCluster.specB2 : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 31 - 5)], antRunFits GF →
  ∀ (cfg : H.Config) (mode : H.Mode), CfgOk cfg → InScope b2Scope mode →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      threadTok }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunCluster)) (Val #cfg)) (Val #mode))
  {{ (c : Loc), RET #c; runOver c b2Scope ∗ threadTok }}

end spec

end AntHarness
end EtcdGrove
end Perennial

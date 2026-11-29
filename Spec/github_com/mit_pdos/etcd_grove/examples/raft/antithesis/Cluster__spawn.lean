/-
Lean-first (no Rocq counterpart). #33 parity B2 (`notes/antithesis-parity-design.md` §3.5, §4; the
vocabulary is `HarnessDur.lean`'s): the spec of `(*Cluster).spawn(f)`, `Cluster.spawn.specB2`.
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

/-- **`(*Cluster).spawn(f)` with a resource back** (`Cluster.spawn.spec`'s, the goroutine's `Q`
given back through `behWg.Done`: the restarter returns its `restarterOwn`). -/
abbrev Cluster.spawn.specB2 : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 31)] (c : Loc) (f : GoFunc) (k : w32) (P Q : IProp GF), sint.Z k < 2 ^ 31 - 1 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.antithesis ∗
      sync.join.ownAdder (c.[H.Cluster, go!"behWg"]) k P ∗ threadTok ∗
      (threadTok -∗ WP (App (Val #f) (Val #())) {{ v, ⌜v = #()⌝ ∗ threadTok ∗ Q }}) }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Cluster.ty @!! go!"spawn")) (Val #f))
  {{ RET #(); sync.join.ownAdder (c.[H.Cluster, go!"behWg"]) (k + W32 1) iprop(P ∗ Q) ∗ threadTok }}

end spec

end AntHarness
end EtcdGrove
end Perennial

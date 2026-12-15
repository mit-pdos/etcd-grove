/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `antithesis.OrchRun`'s spec (the traced
deployment's orchestrator).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.OrchDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Defs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft.examples.hraftnet (HCluster)
open github_com.hashicorp.raft.examples.antithesis (orchShare)

/-- `OrchRun(d, ops, warmMs, adminMs)` (`1 ≤ ops ≤ MaxOps`, `adminMs + 1` no overflow), `d` the Go value
of the deployment `D`, on the orchestrator's machine (net/rpc's codec unregistered): if `D` is well
formed, from the machine's share of the start (`orchShare K γp`, `K` the start's, its kit `D.cluster`): the
deployment's codec registered, the restricted admin on a goroutine of its own, then remote's `Check` of
`ops` operations per client (`hraftnet.RemoteCheck`); it returns (porcupine accepts the history).
Otherwise it returns at once. -/
abbrev github_com.hashicorp.raft.examples.antithesis.OrchRun.spec : Prop :=
  ∀ (dv : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : hraft_ant.Deployment)
    (ops warmMs adminMs : w64),
    1 ≤ uint.Z ops → uint.Z ops ≤ 2 ^ 20 → uint.Z adminMs + 1 < 2 ^ 64 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        isPkgInit (PROP := IProp GF) pkg_id.sync ∗
        (∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset ∗
        hraft_ant.deployRepr dv D ∗
        (⌜hraft_ant.wellFormed D⌝ -∗ ∃ (K : HCluster GF) (γp : github_com.mit_pdos.etcd_grove.examples.lib.remote.PendNames),
          ⌜D.cluster = K.D⌝ ∗ orchShare K γp) }}
      (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.OrchRun)) (Val #dv)) (Val #ops))
        (Val #warmMs)) (Val #adminMs))
    {{ RET #(); True }}

end spec

end Perennial

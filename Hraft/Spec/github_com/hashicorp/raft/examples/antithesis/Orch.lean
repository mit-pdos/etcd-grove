/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `antithesis.Orch`'s spec (the traced
deployment's orchestrator machine's program).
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

/-- `Orch(d)`, `d` the Go value of the deployment `D`, on the orchestrator's machine (net/rpc's codec
unregistered): `OrchRun(d, ops, 0, AdminMs)` (`OrchRun.spec`) for a random `ops` from 1 to `MaxOps`: if
`D` is well formed, from the machine's share of the start, the restricted admin and remote's `Check`
of the clients' operations; it returns (porcupine accepts the history). Otherwise it returns at once. -/
abbrev github_com.hashicorp.raft.examples.antithesis.Orch.spec : Prop :=
  ∀ (dv : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : hraft_ant.Deployment),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        isPkgInit (PROP := IProp GF) pkg_id.sync ∗
        (∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset ∗
        hraft_ant.deployRepr dv D ∗
        (⌜hraft_ant.wellFormed D⌝ -∗ ∃ (K : HCluster GF) (γp : github_com.mit_pdos.etcd_grove.examples.lib.remote.PendNames),
          ⌜D.cluster = K.D⌝ ∗ orchShare K γp) }}
      (App (Val (@! github_com.hashicorp.raft.examples.antithesis.Orch)) (Val #dv))
    {{ RET #(); True }}

end spec

end Perennial

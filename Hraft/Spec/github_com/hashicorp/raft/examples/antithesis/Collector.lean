/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `antithesis.Collector`'s spec (the collector machine's program:
`Collect(d, nil)`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.CollDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]
variable [π : Net.NetProtoGS]

open EtcdGrove.HraftCollect github_com.hashicorp.raft.examples.antithesis

/-- `Collector(d)`: `Collect(d, nil)` (`Collect.spec`): if `D` is well formed, from the machine's share
of the start, the report service at `D`'s collector address, forever; otherwise it returns at once. -/
abbrev github_com.hashicorp.raft.examples.antithesis.Collector.spec : Prop :=
  ∀ (P : ReportProto GF) (W : net.rpc.RpcWorld GF) (dv : github_com.hashicorp.raft.examples.antithesis.Deployment)
    (D : hraft_ant.Deployment),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.log ∗
        (∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset ∗
        net.rpc.srvEnv ∗ hraft_ant.deployRepr dv D ∗ ⌜threadBound GF ≤ 2 ^ 31⌝ ∗
        (⌜hraft_ant.wellFormed D⌝ -∗ collShare P W D) }}
      (App (Val (@! github_com.hashicorp.raft.examples.antithesis.Collector)) (Val #dv))
    {{ RET #(); ⌜¬ hraft_ant.wellFormed D⌝ }}

end spec

end Perennial

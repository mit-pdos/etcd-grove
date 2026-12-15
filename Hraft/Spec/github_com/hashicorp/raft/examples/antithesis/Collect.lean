/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `antithesis.Collect`'s spec (the collector machine:
`WellFormed(d)`, then the report service at `d.Collector`, forever).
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

/-- `Collect(d, dump)`, `dump` nil (the verified program's), `d` the Go value of the deployment `D`, on
the collector's machine (net/rpc's codec unregistered, its server's package variables, `log`'s
initialization): if `D` is well formed, from the machine's share of the start (`collShare P W D`: the
report protocol `P` with its laws, the report service `collSvc P` at `D`'s collector address in the
rpc world `W`, its claim on the draw for `P`'s ghost at the start), the collector `collector.New(n, CheckConfig(d), nil)` of
`D`'s `n` servers served there (`Register`, `rpc.NewServer`, `srv.Register`, `Accept` on a goroutine
of its own) and the idle loop: it never returns; otherwise it returns at once. -/
abbrev github_com.hashicorp.raft.examples.antithesis.Collect.spec : Prop :=
  ∀ (P : ReportProto GF) (W : net.rpc.RpcWorld GF) (dv : github_com.hashicorp.raft.examples.antithesis.Deployment)
    (D : hraft_ant.Deployment) (dump : github_com.hashicorp.raft.examples.antithesis.collector.Dump),
    dump = interface.nil →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.log ∗
        (∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset ∗
        net.rpc.srvEnv ∗ hraft_ant.deployRepr dv D ∗ ⌜threadBound GF ≤ 2 ^ 31⌝ ∗
        (⌜hraft_ant.wellFormed D⌝ -∗ collShare P W D) }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.Collect)) (Val #dv)) (Val #dump))
    {{ RET #(); ⌜¬ hraft_ant.wellFormed D⌝ }}

end spec

end Perennial

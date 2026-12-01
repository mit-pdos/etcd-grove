/-
Lean-first (no Rocq counterpart). #68 H2b (helper sv, 2026-11-30): `antithesis.server`'s spec (the traced
deployment's server machine, `server.go`, in a well-formed deployment).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.ServerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.Threads.QTok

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
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]

open github_com.hashicorp.raft.examples.antithesis (SrvT antSrvShare)
open github_com.hashicorp.raft.examples.hraftnet (srvBoot)

/-- `server(d, j)`, `1 ≤ j ≤ n`, `d` the Go value of the well-formed traced deployment `D`, on server
machine `j` (net/rpc's codec unregistered, its server's package variables, `log`'s initialization: the kit's
`srvBoot`), from its share of the start (`antSrvShare T D j`: the world's services, the run's protocol, the
hypotheses on the start's choices, its claim on the draw) and a thread token: raft over in-memory stores,
bootstrapped with every server as a voter, no snapshot store, the kit's store as its state machine, over the
kit's transport, every step at raft's stores, state machine, transport and role reported to the collector
(package `tracer`), its raft RPCs and its API served at its address; then the idle loop. -/
abbrev github_com.hashicorp.raft.examples.antithesis.server.spec : Prop :=
  ThreadBoundLe GF (2 ^ 28) →
  ∀ (T : SrvT GF) (dv : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : hraft_ant.Deployment)
    (j : Nat), 1 ≤ j → j ≤ T.K.D.ns → hraft_ant.wellFormed D →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        hraft_ant.deployRepr dv D ∗ antSrvShare T D j ∗ srvBoot ∗
        ⌜receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31⌝ ∗ threadTok }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.server)) (Val #dv)) (Val #(W64 (j : Int))))
    {{ RET #(); True }}

end spec

end Perennial

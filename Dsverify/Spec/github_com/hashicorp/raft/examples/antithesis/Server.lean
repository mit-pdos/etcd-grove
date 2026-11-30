/-
Lean-first (no Rocq counterpart). #68 H2b (helper sv, 2026-11-30): `antithesis.Server`'s spec (the traced
deployment's server machines' program: `WellFormed(d)` and `i` a server's index, then `server(d, i + 1)`).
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

/-- `Server(d, i)`, `d` the Go value of the deployment `D`, on a server machine (the kit's `srvBoot`): if
`D` is well formed and `i` is a server's index, from the machine's share of the start (`antSrvShare T D
(i + 1)`, `T` the start's choices), `server(d, i + 1)` (`server.spec`); otherwise it returns at once. -/
abbrev github_com.hashicorp.raft.examples.antithesis.Server.spec : Prop :=
  ThreadBoundLe GF (2 ^ 28) →
  ∀ (dv : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : hraft_ant.Deployment) (i : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        hraft_ant.deployRepr dv D ∗ srvBoot ∗
        ⌜receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31⌝ ∗ threadTok ∗
        (⌜hraft_ant.wellFormed D ∧ uint.nat i < D.kit.ns⌝ -∗ ∃ T : SrvT GF, antSrvShare T D (uint.nat i + 1)) }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.Server)) (Val #dv)) (Val #i))
    {{ RET #(); True }}

end spec

end Perennial

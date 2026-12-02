/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `antithesis.admin`'s spec (the traced deployment's
restricted admin).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.OrchDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.CodecDefs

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

open github_com.hashicorp.raft.examples.hraftnet (HCluster adminCtxT)

/-- `admin(d, adminMs)` (`adminMs + 1` no overflow), `d` the Go value of the kit's deployment `K.D`, with
the deployment's codec registered (`antCodec`) and what a transfer-and-status admin knows (`adminCtxT`): forever, a
random sleep, then a leadership transfer (to the server raft picks, or to a random server) asked of a
random server or of the leader one names (`hraftnet.AdminTarget`); its answer is dropped. It never
returns. (`tracer.ScopeSnapshots` is false: the snapshot request is never made.) -/
abbrev github_com.hashicorp.raft.examples.antithesis.admin.spec : Prop :=
  ∀ (K : HCluster GF) (dv : github_com.hashicorp.raft.examples.hraftnet.Deployment) (adminMs : w64),
    uint.Z adminMs + 1 < 2 ^ 64 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗
        net.rpc.codecSet (github_com.hashicorp.raft.examples.antithesis.antCodec (GF := GF)) ∗
        hraft_dist.deployRepr dv K.D ∗ adminCtxT K ∗ ⌜receiptBound GF ≤ 2 ^ 64⌝ }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.admin)) (Val #dv)) (Val #adminMs))
    {{ RET #(); False }}

end spec

end Perennial

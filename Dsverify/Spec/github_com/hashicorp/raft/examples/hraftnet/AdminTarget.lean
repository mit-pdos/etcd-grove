/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.AdminTarget`'s spec (`export.go`: the exported
wrapper of `adminTarget`, for the traced deployment `examples/antithesis`): `adminTarget`'s. -/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.OrchDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

/-- `AdminTarget(conns)`: the server the admin asks, `1 ≤ j ≤ n` for the deployment's `n` servers (a
`Status` call to a random server, through its connection `conns[j-1]`, with what the admin knows,
`adminCtx`). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.AdminTarget.spec : Prop :=
  ∀ (K : HK GF) (sl : GoSlice) (ps : List Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport ∗
        net.rpc.codecSet (hraftCodec (GF := GF)) ∗ adminCtx K ∗ sl ↦*□ ps ∗ ⌜ps.length = K.D.ns⌝ ∗
        [∗list] k ↦ p ∈ ps, rpctransport.isConn p K.W (K.D.srvA.getD k go!"") }}
      (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.AdminTarget)) (Val #sl))
    {{ (j : w64), RET #j; ⌜1 ≤ uint.Z j ∧ uint.Z j ≤ K.D.ns⌝ }}

end spec

end Perennial

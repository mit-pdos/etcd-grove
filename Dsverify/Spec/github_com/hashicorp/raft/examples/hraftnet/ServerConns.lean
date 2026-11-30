/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.ServerConns`'s spec (`export.go`: the exported
wrapper of `serverConns`, for the traced deployment `examples/antithesis`): `serverConns`'s. -/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.DeployDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rpctransport.Conn

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [π : Net.NetProtoGS]

open github_com.hashicorp.raft.examples.hraftnet

/-- `ServerConns(d)`: a connection to every server's net/rpc address in the deployment `D` (`D.srvA`,
index `id - 1`). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.ServerConns.spec : Prop :=
  ∀ (W : net.rpc.RpcWorld GF) (dv : github_com.hashicorp.raft.examples.hraftnet.Deployment)
    (D : hraft_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rpctransport ∗
      hraft_dist.deployRepr dv D ∗
      ([∗list] a ∈ D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) W a) ∗
      ⌜receiptBound GF ≤ 2 ^ 64⌝ }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.ServerConns)) (Val #dv))
  {{ (sl : GoSlice), RET #sl; ∃ ps : List Loc, sl ↦* ps ∗ ⌜ps.length = D.ns⌝ ∗
      [∗list] k ↦ p ∈ ps, rpctransport.isConn p W (D.srvA.getD k go!"") }}

end spec

end Perennial

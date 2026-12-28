/-
Lean-first (no Rocq counterpart).

# `quotaRefused` of `examples/etcd/dist/client/quota.go` (#102 item 16)

Every write through every member is refused while the alarm is on: the token `g.t` is the workload's until it recovers.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaClient
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- `quotaRefused(clis)`, the alarm listed and the workload not recovering: it returns (no write succeeds). -/
abbrev quotaRefused.spec (R : Loc → GoString → IProp GF) : Prop :=
  ∀ [π : NetProtoGS] (Γ : DistView) (csl : GoSlice) (cs : List Loc) (addrs : List GoString) (dq : DFrac)
    (g : QuNames) (σ₀ : KVState),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ csl ↦*{dq} cs ∗ ([∗list] c;a ∈ cs;addrs, quMem R Γ c a) ∗ quInv Γ.kv g σ₀ ∗
      ghostVar g.t 1 () ∗ monoNatLbOwn g.p 1 }}
    (App (Val (@! client.quotaRefused)) (Val #csl))
  {{ (n : w64), RET #n; levelTok 0 ∗ csl ↦*{dq} cs ∗ ghostVar g.t 1 () }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

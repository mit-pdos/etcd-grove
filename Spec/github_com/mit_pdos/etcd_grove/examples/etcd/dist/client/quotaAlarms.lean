/-
Lean-first (no Rocq counterpart).

# `quotaAlarms` of `examples/etcd/dist/client/quota.go` (#102 item 16)

The NOSPACE alarms listed: if there is one, it was on at a log of the cluster.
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

open Iris Iris.BI Iris.ProofMode Net client EtcdPb go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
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

/-- `quotaAlarms(cli)`: the listed alarms; if there is one, `alarmListed`. -/
abbrev quotaAlarms.spec : Prop :=
  ∀ [π : NetProtoGS] (Γ : DistView) (cl : Loc) (eps : List GoString),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗ levelTok 0 ∗ quCl Γ cl eps }}
    (App (Val (@! client.quotaAlarms)) (Val #cl))
  {{ (sl : GoSlice), RET #sl; levelTok 0 ∗ ∃ (ps : List Loc) (ms : List AlarmMemC), sl ↦* ps ∗
      ([∗list] m;p ∈ ms;ps, alarmMemberAt p m) ∗ ⌜∀ m ∈ ms, m.alarm = alarmTyNoSpace⌝ ∗
      (⌜ps ≠ []⌝ → ∃ r : Nat, alarmListed Γ.kv r) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

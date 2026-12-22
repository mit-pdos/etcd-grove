/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

`RunMirror(eps)`, the mirror workload: with the workload's share at the endpoints (`mirrorShare`: the prefix `mi/` of the
cluster's KV) it does not panic: every copy it compares is the prefix's key-values at the copy's revision. What it
returns says nothing.

**The pure premises** are `RunCompact`'s (a watch environment, the logic's thread bound, plain endpoints, `errors.As`'s
target).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MirrorWorkDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev RunMirror.spec : Prop :=
  ∀ [π : NetProtoGS] (eps : GoSlice) (addrs : List GoString),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗ mirrorShare (Gg := hG.goose_globalGS) addrs }}
    (App (Val (@! client.RunMirror)) (Val #eps))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

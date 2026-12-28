/-
The leasing workload (`examples/etcd/dist/client/leasing.go`, #102 item 14): two clients, each with a leasing KV over
one prefix, `loops` concurrent loops of `rounds` rounds. It gets the right to update the initial KV state
(`locksShare`) and no invariant: its proof chooses the invariant of the keys and their lease records.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

abbrev RunLeasing.spec : Prop :=
  ∀ [_π : NetProtoGS] (eps : GoSlice) (addrs : List GoString) (loops rounds : w64),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 29 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  sint.Z loops < 2 ^ 31 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ eps ↦*□ addrs ∗ locksShare (Gg := hG.goose_globalGS) addrs }}
    (App (App (App (Val (@! client.RunLeasing)) (Val #eps)) (Val #loops)) (Val #rounds))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec
end etcd_dist_client
end EtcdGrove
end Perennial

/- The Recipes driver gets the client half of the initial KV state. -/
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

abbrev RunRecipes.spec : Prop :=
  ∀ [_π : NetProtoGS] (eps : GoSlice) (addrs : List GoString),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ eps ↦*□ addrs ∗ locksShare (Gg := hG.goose_globalGS) addrs }}
    (App (Val (@! client.RunRecipes)) (Val #eps))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec
end etcd_dist_client
end EtcdGrove
end Perennial

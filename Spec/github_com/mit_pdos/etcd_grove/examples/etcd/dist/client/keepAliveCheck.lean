/-
`keepAliveCheck(cli, g)`: the granted lease `g` renewed through `cli`, once (`KeepAliveOnce`) and by a stream
(`KeepAlive`), panicking if a successful answer names another lease (`examples/etcd/dist/client/lease.go`; #101 item 2,
2026-12-21). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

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

/-- `keepAliveCheck(cli, g)` by a client of member `mid` of an auth-off, revocable-mode view, `g`'s `ID` the
granted lease's `id`: it does not panic (every successful renewal names `id`) and returns whether the
`KeepAliveOnce` and the stream answered. -/
abbrev keepAliveCheck.spec : Prop :=
  ∀ [π : NetProtoGS] (cl : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid : w64) (g : Loc) (id : w64),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  Γ.auth = false →
  Γ.kv.lm = .revocable →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ memberCli cl ep V Γ mid ∗
      structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" g ↦□ id }}
    (App (App (Val (@! client.keepAliveCheck)) (Val #cl)) (Val #g))
  {{ (o st : Bool), RET (PairV #o #st); levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

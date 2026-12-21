/-
`(*lessor).KeepAliveOnce(ctx, id)`, revocable lease mode, by a client of members' endpoints at another machine, at the
cluster view (#101 item 2, 2026-12-21). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KeepAliveTable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace view

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Lease_KeepAliveOnce_dist`: `(*lessor).KeepAliveOnce(ctx, id)` by a client of the endpoints `eps`, each
serving a member of `Γ` admitted by `M`, auth off, revocable lease mode** (`lessor.KeepAliveOnce.spec` at every
endpoint's keep-alive entry, `etcdKaSpecV Γ.kv`, the same at every member: `ka_streams_at`). A response, if any,
answers the request (`r.1 = id`) and, unless its TTL is `0`, carries the view's renewal fact `kaKtV Γ.kv id r.2`;
`err` is nil exactly when the TTL is positive. -/
abbrev Lease_KeepAliveOnce_dist.spec : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64),
  Γ.kv.lm = .revocable →
  Γ.auth = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗
      _root_.Perennial.context.isContext ctx cd ∗ client.eofOk }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"KeepAliveOnce"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜resp ≠ null⌝ ∗ ∃ r : w64 × w64, keepAliveRespAt resp r ∗ ⌜r.1 = id⌝ ∗
          (⌜r.2 = W64 0⌝ ∨ kaKtV Γ.kv r.1 r.2) ∗
          ⌜(err = GoInterface.nil ∧ 0 < sint.Z r.2) ∨ (err ≠ GoInterface.nil ∧ sint.Z r.2 ≤ 0)⌝) ∨
       ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end view
end etcd_dist
end EtcdGrove
end Perennial

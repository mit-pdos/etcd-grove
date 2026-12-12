/-
`(*lessor).Revoke(ctx, id)`, revocable lease mode, auth off, by a client of members' endpoints at another machine, at
the cluster view (#90 D3 (2b), 2026-12-11; ledger "2026-12-11 D3"; a theorem:
`Proof/.../etcd/dist/LeaseRevokeLiveDist.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientViewDist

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

/-- **`Lease_RevokeLive_dist`: `(*lessor).Revoke(ctx, id)` by a client of the endpoints `eps`, each serving a member
of `Γ` admitted by `M`, revocable lease mode, auth off** (mirrors `lessor.Revoke.spec` at every endpoint's registration,
`etcdLeaseRevokeSpecV Γ.kv`, the same at every member). The caller hands in its update of the KV by the revocation
(`kvAu1`, boxed: grpc may send the request more than once), (#90 keepAliveOnce N (2b), coordinator-E #84 7641444073)
and its revoke right of the lease, which the revocation spends (`revokeTokK`); a success gives the update's result at
the state it fired at. The premises are `Lease_GrantLive_dist.spec`'s. -/
abbrev Lease_RevokeLive_dist.spec : Prop :=
  ∀ [π : NetProtoGS] (cl lp : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (M : w64 → Prop)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (Q : KVState → IProp GF),
  Γ.kv.lm = .revocable → Γ.auth = false → (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      leaseClientAtL cl lp eps V Γ M ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ revokeTokK Γ.kv id ∗
      □ kvAu1 Γ.kv (kvOpStep (.leaseRevoke id)) Q }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty @!! go!"Revoke"))
      (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ m : LeaseRevokeRespM, leaseRevokeRespMsg resp m ∗ ∃ σ : KVState, Q σ) ∨
      ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end view
end etcd_dist
end EtcdGrove
end Perennial

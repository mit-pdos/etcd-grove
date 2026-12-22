/-
`c.refreshToken(ctx)` (`client/v3/retry_interceptor.go`; unit P3a). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvRetry
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (statusErrOk backoffOk)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `c.refreshToken(ctx)` on the retry interceptor's client, ready (`clientReady`, as
`getToken`'s), returns `nil` (no bundle) or
`getToken`'s answer: `nil` or a client error grpc's `status` accepts (`clientErrOk`). -/
abbrev Client.refreshToken.spec : Prop :=
  ∀ (c conn : Loc) (eps : List GoString) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryClientOk c ∗
      -- (C1) as `getToken`'s
      clientReady c conn eps ∗ ▷ isEtcdConn conn eps ∗ ctxOk ctx cd) }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
      go!"refreshToken")) (Val #(GoInterface.ok ctx)))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (clientErrOk err ∗
      -- (#101 item 6, 2026-12-21) as `getToken`'s
      notRefreshDesc err) }}

end spec

end EtcdGrove
end Perennial

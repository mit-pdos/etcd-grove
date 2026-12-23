/-
`serverVersionAdapter.LinearizableReadNotify` (`server/etcdserver/interface.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvDowngrade

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`va.LinearizableReadNotify(ctx)`** on a `*serverVersionAdapter` `va` whose embedded server is `s` (read-only): the
server's, promoted, with a reader slot of the read loop's lock, given back: `nil`, or an error the request path reports.
Margin: that the applied index has then reached the committed one (`EtcdServer.LinearizableReadNotify.spec`) is not stated: the
manager's callers use no fact about how recent the version and the record are. -/
abbrev serverVersionAdapter.LinearizableReadNotify.spec : Prop :=
  ∀ (va s : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗
      (∃ rd : Loc, srvReadAddr s ↦□ rd ∗ isReadNotify rd γr) ∗ srvReadReader s γr ∗ mvcc.txnCtx ctx cd }}
    (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"LinearizableReadNotify"))
      (Val #(GoInterface.ok ctx)))
  {{ (err : GoInterface), RET #err; srvReadReader s γr ∗ applyErrIs err }}

end spec

end EtcdGrove
end Perennial

/-
`EtcdServer.Downgrade` (`server/etcdserver/v3_server.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`s.Downgrade(ctx, r)`** (`v3_server.go:1221`), any goroutine, at a context the request path passes, of a request `c` under
the clients' contract (`srvDgReqOk`: an `ENABLE` does not name a version the cluster may be downgraded to), with a reader slot
of the logger's lock and one of the read loop's, given back. Success means (`srvDgOk`) that a `VALIDATE` named a version the
cluster may be downgraded to, or that the request was a `CANCEL`; an `ENABLE` always fails, and so does an action etcd does not
know (`ErrUnknownMethod`). Nothing is proposed, whatever the request. -/
abbrev EtcdServer.Downgrade.spec : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (c : DowngradeReqC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvDgView s γr ∗
      mvcc.txnCtx ctx cd ∗ srvDgTok s γr ∗ downgradeReqRoC r c ∗ ⌜srvDgReqOk c⌝ }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Downgrade"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvDgTok s γr ∗ srvDgOut (srvDgOk c) resp err }}

end spec

end EtcdGrove
end Perennial

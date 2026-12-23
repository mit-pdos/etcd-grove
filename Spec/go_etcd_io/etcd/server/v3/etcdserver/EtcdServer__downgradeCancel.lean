/-
`EtcdServer.downgradeCancel` (`server/etcdserver/v3_server.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`s.downgradeCancel(ctx)`** (`v3_server.go:1275`): `ErrClusterVersionUnavailable` while the cluster has no version, else a
success, which says nothing: the manager's error is only logged (`issues/etcd-downgrade-cancel-reports-success.md`). Nothing is
proposed: no record is ever enabled, so the manager always answers with an error (`ErrNoInflightDowngrade`, or the read's), and
the arm of a `nil` error is not reached. -/
abbrev EtcdServer.downgradeCancel.spec : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvDgView s γr ∗
      mvcc.txnCtx ctx cd ∗ srvDgTok s γr }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"downgradeCancel"))
      (Val #(GoInterface.ok ctx)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvDgTok s γr ∗ srvDgOut True resp err }}

end spec

end EtcdGrove
end Perennial

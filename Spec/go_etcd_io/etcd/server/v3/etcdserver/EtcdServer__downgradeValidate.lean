/-
`EtcdServer.downgradeValidate` (`server/etcdserver/v3_server.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`s.downgradeValidate(ctx, v)`** (`v3_server.go:1234`) of any version string: success only if `v` names a version the
cluster may be downgraded to (`srvDgAllowed`). It proposes nothing. -/
abbrev EtcdServer.downgradeValidate.spec : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (v : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvDgView s γr ∗
      mvcc.txnCtx ctx cd ∗ srvDgTok s γr }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"downgradeValidate"))
      (Val #(GoInterface.ok ctx))) (Val #v))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvDgTok s γr ∗ srvDgOut (srvDgAllowed v) resp err }}

end spec

end EtcdGrove
end Perennial

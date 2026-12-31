/-
`EtcdServer.downgradeEnable` (`server/etcdserver/v3_server.go`): #102 item 10, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`s.downgradeEnable(ctx, r)`** (`v3_server.go:1255`) of a request whose version is not one the cluster may be downgraded to
(the clients' contract, `srvDgReqOk`): always an error and no response, and nothing is proposed.

**What the proof covers**: the paths that fail. Under this precondition the code after a successful
`Manager.DowngradeEnable` (`v3_server.go:1267-1272`, the response) is not reached, and the proof says nothing of it. -/
abbrev EtcdServer.downgradeEnable.spec : Prop :=
  ∀ (s : Loc) (γr : ReadNames) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) (c : DowngradeReqC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvDgView s γr ∗
      mvcc.txnCtx ctx cd ∗ srvDgTok s γr ∗ downgradeReqRoC r c ∗ ⌜¬ srvDgAllowed c.version⌝ }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"downgradeEnable"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvDgTok s γr ∗ ⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗
      applyErrIs err }}

end spec

end EtcdGrove
end Perennial

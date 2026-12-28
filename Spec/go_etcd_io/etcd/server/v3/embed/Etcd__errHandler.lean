/-
`(*embed.Etcd).errHandler(err)` (`server/embed/etcd.go:905`). (p2-su-start, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Goroutines
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`e.errHandler(err)`**, for any error, nil included: logs it, then, unless the server is stopping, sends it on the error channel unless `e` is stopped (whether it
was sent is not said). The share of the right to send says the channel is still open; it comes back. -/
abbrev embed.Etcd.errHandler.spec : Prop :=
  ∀ (e : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (γ : embed.EtcdNames) (q : Qp) (err : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit pkg_id.go_uber_org.zap ∗
      isPkgInit pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ embed.etcdShared e c γ ∗ embed.errSend γ q ∗ levelTok 1 }}
    (App (Val (e @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Etcd.ty @!! go!"errHandler")) (Val #err))
  {{ RET #(); embed.errSend γ q ∗ levelTok 1 }}

end spec

end EtcdGrove
end Perennial

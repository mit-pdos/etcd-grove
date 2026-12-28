/-
`(*embed.Etcd).startHandler(handler)` (`server/embed/etcd.go:896`). (p2-su-start, 2026-12-24) Lean-first.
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

/-- **`e.startHandler(handler)`**: runs `handler` in a goroutine of `e`'s wait group, and gives its result, any error, to `errHandler`.
The handler runs once, with the thread's tokens above level `0` and a share of the right to send errors (for the goroutines it starts and waits
for, which report through `errHandler` too), and returns both. -/
abbrev embed.Etcd.startHandler.spec : Prop :=
  ∀ (e : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (γ : embed.EtcdNames) (h : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit pkg_id.go_uber_org.zap ∗
      isPkgInit pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ embed.etcdShared e c γ ∗ embed.ownHandlers e γ ∗ levelTok 1 ∗
      (∀ q : Qp, embed.errSend γ q -∗ threadTokFrom 1 -∗
        WP (App (Val #h) (Val #())) {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ embed.errSend γ q ∗ threadTokFrom 1 }}) }}
    (App (Val (e @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Etcd.ty @!! go!"startHandler")) (Val #h))
  {{ RET #(); embed.ownHandlers e γ ∗ levelTok 1 }}

end spec

end EtcdGrove
end Perennial

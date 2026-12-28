/-
`(*embed.Config).defaultClientHost()` (`server/embed/config.go:1210`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__defaultClientHost.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.defaultClientHost()`**, of plain URLs: they are the one default URL, `http://localhost:2379`. -/
abbrev embed.Config.defaultClientHost.spec : Prop :=
  ∀ (p : Loc) (dq dqu : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (us : List _root_.Perennial.net.url.URL),
  (∀ u ∈ us, http.urlRootPlain u) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ embed.varsInit ∗ p ↦{dq} c ∗ c.AdvertiseClientUrls' ↦*{dqu} us : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"defaultClientHost")) (Val #()))
  {{ RET #(decide (us.map embed.urlStr = [go!"http://localhost:2379"])); p ↦{dq} c ∗ c.AdvertiseClientUrls' ↦*{dqu} us }}

end spec

end EtcdGrove
end Perennial

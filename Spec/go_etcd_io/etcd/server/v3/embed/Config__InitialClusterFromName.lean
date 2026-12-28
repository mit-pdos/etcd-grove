/-
`(*embed.Config).InitialClusterFromName(name)` (`server/embed/config.go:1155`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__InitialClusterFromName.lean`. Lean-first.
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

/-- **`cfg.InitialClusterFromName(name)`**, of plain advertised peer URLs: the cluster's text (`types.clusterStr`) with an
entry `name=url` for each of them, `default` for an empty name (and `""` with no URL). -/
abbrev embed.Config.InitialClusterFromName.spec : Prop :=
  ∀ (p : Loc) (dq dqu : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (us : List _root_.Perennial.net.url.URL) (name : GoString),
  (∀ u ∈ us, http.urlRootPlain u) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ p ↦{dq} c ∗ c.AdvertisePeerUrls' ↦*{dqu} us : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"InitialClusterFromName")) (Val #name))
  {{ RET #(types.clusterStr (us.map fun u => (if name = go!"" then go!"default" else name, embed.urlStr u)));
      p ↦{dq} c ∗ c.AdvertisePeerUrls' ↦*{dqu} us }}

end spec

end EtcdGrove
end Perennial

/-
`(*embed.Config).UpdateDefaultClusterFromName(defaultInitialCluster)` (`server/embed/config.go:1265`), when the advertised
URLs are not the defaults. (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__UpdateDefaultClusterFromName.lean`. Lean-first.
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

/-- **`cfg.UpdateDefaultClusterFromName(dflt)`** with advertised URLs that are not the defaults, so whatever the machine's
default host: `""` and that host's error; the initial cluster is this member's own when only the name was set, else
kept. -/
abbrev embed.Config.UpdateDefaultClusterFromName.spec : Prop :=
  ∀ (p : Loc) (dqu : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (dflt : GoString) (lp lc ap ac : List _root_.Perennial.net.url.URL),
  lp ≠ [] → lc ≠ [] → (∀ u ∈ ap ++ ac, http.urlRootPlain u) →
  ap.map embed.urlStr ≠ [go!"http://localhost:2380"] → ac.map embed.urlStr ≠ [go!"http://localhost:2379"] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗ isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ embed.varsInit ∗ p ↦ c ∗
      c.ListenPeerUrls' ↦*{dqu} lp ∗ c.ListenClientUrls' ↦*{dqu} lc ∗
      c.AdvertisePeerUrls' ↦*{dqu} ap ∗ c.AdvertiseClientUrls' ↦*{dqu} ac }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"UpdateDefaultClusterFromName")) (Val #dflt))
  {{ (st : GoInterface), RET (PairV #(go!"" : GoString) #st);
      p ↦ embed.defaultedCluster c dflt ap ∗
      c.ListenPeerUrls' ↦*{dqu} lp ∗ c.ListenClientUrls' ↦*{dqu} lc ∗
      c.AdvertisePeerUrls' ↦*{dqu} ap ∗ c.AdvertiseClientUrls' ↦*{dqu} ac }}

end spec

end EtcdGrove
end Perennial

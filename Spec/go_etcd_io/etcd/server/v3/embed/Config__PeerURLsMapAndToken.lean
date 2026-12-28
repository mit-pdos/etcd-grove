/-
`(*embed.Config).PeerURLsMapAndToken(which)` (`server/embed/config.go:1059`), of a static initial cluster. (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__PeerURLsMapAndToken.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap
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

/-- **`cfg.PeerURLsMapAndToken(which)`** with no discovery and an initial cluster that is the text of `es`:
`types.NewURLsMap`'s map of it, the configuration's token, and no error. -/
abbrev embed.Config.PeerURLsMapAndToken.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (which : GoString) (es : List (GoString × GoString)),
  c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0 → c.DNSCluster' = go!"" →
  c.InitialCluster' = types.clusterStr es →
  (∀ e ∈ es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) → (types.clusterStr es).length < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ p ↦{dq} c }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"PeerURLsMapAndToken")) (Val #which))
  {{ (mp : Loc) (M : GMap GoString GoSlice), RET (PairV (PairV #mp #c.InitialClusterToken') #GoInterface.nil);
      p ↦{dq} c ∗ mp ↦$ M ∗
      ([∗map] n ↦ sl ∈ M, ∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗
        ⌜us.length = (types.urlsAt es n).length ∧ ∀ u ∈ us, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s u⌝) ∗
      ⌜∀ n, (M.lookup n).isSome ↔ n ∈ es.map (·.1)⌝ }}

/-- **`cfg.PeerURLsMapAndToken(which)`** with discovery endpoints: the member's own entry, at the URLs it advertises, the
discovery token, and no error. -/
abbrev embed.Config.PeerURLsMapAndToken.specDisc : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (which : GoString),
  0 < sint.Z c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ p ↦{dq} c }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"PeerURLsMapAndToken")) (Val #which))
  {{ (mp : Loc), RET (PairV (PairV #mp #c.DiscoveryCfg'.Token') #GoInterface.nil);
      p ↦{dq} c ∗ mp ↦$ (<[c.Name' := c.AdvertisePeerUrls']> (∅ : GMap GoString GoSlice)) }}

end spec

end EtcdGrove
end Perennial

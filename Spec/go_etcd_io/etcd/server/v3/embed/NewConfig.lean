/-
`embed.NewConfig()` (`server/embed/config.go:535`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/NewConfig.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL
public import Spec.go_etcd_io.etcd.server.v3.features.NewDefaultServerFeatureGate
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

/-- **`embed.NewConfig()`** returns etcd's default configuration (`embed.defaultCfg`), all of it new and the caller's: the
four slices hold the one default URL each, the gate is the server's with no feature set. The log level is
`logutil`'s package variable, any string `lvl` here. -/
abbrev embed.NewConfig.spec : Prop :=
  ∀ (lvl : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.url ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.features ∗ embed.varsInit ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.NewConfig)) (Val #()))
  {{ (p : Loc) (r : embed.CfgRefs), RET #p;
      p ↦ embed.defaultCfg r lvl ∗
      r.listenPeer ↦* [netutil.peerURLOf go!"http://localhost:2380"] ∗
      r.listenClient ↦* [netutil.peerURLOf go!"http://localhost:2379"] ∗
      r.advertisePeer ↦* [netutil.peerURLOf go!"http://localhost:2380"] ∗
      r.advertiseClient ↦* [netutil.peerURLOf go!"http://localhost:2379"] ∗
      r.logOutputs ↦* [go!"default"] ∗ r.flagsSet ↦$ (∅ : GMap GoString Bool) ∗
      r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) ∗ ⌜r.gate ≠ null⌝ ∗
      ownFeatureGate r.gate serverGateKnown ∅ ∗ embed.ownDiscovery r.secure r.auth }}

end spec

end EtcdGrove
end Perennial

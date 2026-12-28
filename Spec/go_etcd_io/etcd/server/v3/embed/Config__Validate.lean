/-
`(*embed.Config).Validate()` (`server/embed/config.go:926`), of a configuration that passes its tests. (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__Validate.lean`. Lean-first.
-/
module

public import Perennial.Spec.strings.TrimSpace
public import Proof.go_etcd_io.etcd.server.v3.embed.Logging
public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__setupLogging
public import Spec.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__Enabled
public import Spec.go_etcd_io.etcd.client.pkg.v3.tlsutil.GetTLSVersion
public import Net.Proof.net.Base
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.Validate()`** of a configuration that passes its tests (`embed.validCfg`, the URLs `bindURLOk` or `hostURLOk`,
the gate not asking for persistent lease checkpoints without lease checkpoints): no error, the logger set, and the
configuration unchanged but for the logging fields (`embed.sameButLogging`). `P` is what `setupLogging` needs. -/
abbrev embed.Config.Validate.spec (P : go_etcd_io.etcd.server.v3.embed.Config → IProp GF) : Prop :=
  ∀ (p g : Loc) (dqu : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (lp lc lh lm ap ac : List _root_.Perennial.net.url.URL)
    (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
  embed.validCfg c → (∀ u ∈ lp ++ lc ++ lh ++ lm, embed.bindURLOk u) → (∀ u ∈ ap ++ ac, embed.hostURLOk u) →
  c.ServerFeatureGate' = interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #g →
  (K !! go!"LeaseCheckpointPersist").isSome → (K !! go!"LeaseCheckpoint").isSome →
  (featuregate.gateValue K E go!"LeaseCheckpointPersist" = true →
    featuregate.gateValue K E go!"LeaseCheckpoint" = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗
      embed.varsInit ∗ featuregate.isGate g K E ∗ P c ∗ p ↦ c ∗
      c.ListenPeerUrls' ↦*{dqu} lp ∗
      c.ListenClientUrls' ↦*{dqu} lc ∗
      c.ListenClientHttpUrls' ↦*{dqu} lh ∗
      c.ListenMetricsUrls' ↦*{dqu} lm ∗
      c.AdvertisePeerUrls' ↦*{dqu} ap ∗
      c.AdvertiseClientUrls' ↦*{dqu} ac }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"Validate")) (Val #()))
  {{ (c' : go_etcd_io.etcd.server.v3.embed.Config), RET #interface.nil;
      ⌜embed.sameButLogging c c'⌝ ∗ p ↦ c' ∗ zapLoggerOk c'.logger' ∗ embed.ownLoggerMu c'.loggerMu' ∗ embed.isLogged c' ∗
      c.ListenPeerUrls' ↦*{dqu} lp ∗
      c.ListenClientUrls' ↦*{dqu} lc ∗
      c.ListenClientHttpUrls' ↦*{dqu} lh ∗
      c.ListenMetricsUrls' ↦*{dqu} lm ∗
      c.AdvertisePeerUrls' ↦*{dqu} ap ∗
      c.AdvertiseClientUrls' ↦*{dqu} ac }}

/-- The discovery endpoints `eps` of `c`, read. With none, nothing is owned. -/
def embed.endpointsAt (c : go_etcd_io.etcd.server.v3.embed.Config) (dq : DFrac) (eps : List GoString) : IProp GF :=
  match eps with
  | [] => iprop(⌜c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0⌝)
  | _ :: _ => iprop(c.DiscoveryCfg'.ConfigSpec'.Endpoints' ↦*{dq} eps)

/-- **`cfg.Validate()`**, with or without discovery endpoints `eps` (`embed.discoverySet`): `spec` is the case with none. -/
abbrev embed.Config.Validate.specDisc (P : go_etcd_io.etcd.server.v3.embed.Config → IProp GF) : Prop :=
  ∀ (p g : Loc) (dqu : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (lp lc lh lm ap ac : List _root_.Perennial.net.url.URL)
    (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool) (eps : List GoString),
  embed.validCfg (embed.withoutDiscovery c) → embed.discoverySet c eps → (∀ u ∈ lp ++ lc ++ lh ++ lm, embed.bindURLOk u) → (∀ u ∈ ap ++ ac, embed.hostURLOk u) →
  c.ServerFeatureGate' = interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #g →
  (K !! go!"LeaseCheckpointPersist").isSome → (K !! go!"LeaseCheckpoint").isSome →
  (featuregate.gateValue K E go!"LeaseCheckpointPersist" = true →
    featuregate.gateValue K E go!"LeaseCheckpoint" = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.strings ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗
      embed.varsInit ∗ featuregate.isGate g K E ∗ P c ∗ p ↦ c ∗
      c.ListenPeerUrls' ↦*{dqu} lp ∗
      c.ListenClientUrls' ↦*{dqu} lc ∗
      c.ListenClientHttpUrls' ↦*{dqu} lh ∗
      c.ListenMetricsUrls' ↦*{dqu} lm ∗
      c.AdvertisePeerUrls' ↦*{dqu} ap ∗
      c.AdvertiseClientUrls' ↦*{dqu} ac ∗ embed.endpointsAt c dqu eps }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"Validate")) (Val #()))
  {{ (c' : go_etcd_io.etcd.server.v3.embed.Config), RET #interface.nil;
      ⌜embed.sameButLogging c c'⌝ ∗ p ↦ c' ∗ zapLoggerOk c'.logger' ∗ embed.ownLoggerMu c'.loggerMu' ∗ embed.isLogged c' ∗
      c.ListenPeerUrls' ↦*{dqu} lp ∗
      c.ListenClientUrls' ↦*{dqu} lc ∗
      c.ListenClientHttpUrls' ↦*{dqu} lh ∗
      c.ListenMetricsUrls' ↦*{dqu} lm ∗
      c.AdvertisePeerUrls' ↦*{dqu} ap ∗
      c.AdvertiseClientUrls' ↦*{dqu} ac ∗ embed.endpointsAt c dqu eps }}

end spec

end EtcdGrove
end Perennial

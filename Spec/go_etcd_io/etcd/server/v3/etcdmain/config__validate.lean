/-
`(*config).validate()`: the discovery fallback is not the removed proxy, and embed's `Validate` accepts the
configuration. Its spec is `Validate`'s, of the field `ec`.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Logging
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Defs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__Validate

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

/-- See the file header. `P` is what `setupLogging` needs (`embed.Config.Validate.spec`). -/
abbrev etcdmain.config.validate.spec (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) : Prop :=
  ∀ (p g f cs fb : Loc) (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config)
    (lp lc lh lm ap ac : List _root_.Perennial.net.url.URL)
    (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
  embed.validCfg c → (∀ u ∈ lp ++ lc ++ lh ++ lm, embed.bindURLOk u) → (∀ u ∈ ap ++ ac, embed.hostURLOk u) →
  c.ServerFeatureGate' = fgOf g →
  (K !! go!"LeaseCheckpointPersist").isSome → (K !! go!"LeaseCheckpoint").isSome →
  (featuregate.gateValue K E go!"LeaseCheckpointPersist" = true →
    featuregate.gateValue K E go!"LeaseCheckpoint" = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗ embed.varsInit ∗ etcdmain.varsInit ∗ featuregate.isGate g K E ∗ P c ∗
      (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ c ∗
      (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"cf" p) ↦ (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.configFlags.mk f cs fb) ∗
      flags.ownSelective fb [go!"exit", go!"proxy"] go!"exit" ∗
      c.ListenPeerUrls' ↦* lp ∗ c.ListenClientUrls' ↦* lc ∗ c.ListenClientHttpUrls' ↦* lh ∗
      c.ListenMetricsUrls' ↦* lm ∗ c.AdvertisePeerUrls' ↦* ap ∗ c.AdvertiseClientUrls' ↦* ac }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config.ty @!! go!"validate")) (Val #()))
  {{ (c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config), RET #interface.nil;
      ⌜embed.sameButLogging c c'⌝ ∗ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ c' ∗ zapLoggerOk c'.logger' ∗ embed.ownLoggerMu c'.loggerMu' ∗ embed.isLogged c' ∗
      c.ListenPeerUrls' ↦* lp ∗ c.ListenClientUrls' ↦* lc ∗ c.ListenClientHttpUrls' ↦* lh ∗
      c.ListenMetricsUrls' ↦* lm ∗ c.AdvertisePeerUrls' ↦* ap ∗ c.AdvertiseClientUrls' ↦* ac }}

end spec

end EtcdGrove
end Perennial

/-
`newConfig()` of `etcdmain`: a `config` with etcd's default configuration, and a flag set with embed's flags and
`etcdmain`'s own, bound to its fields. `rafthttp`'s two timeouts are bound to flags too: the caller lends them.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Defs
public import Proof.net.url.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.features.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.flags.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit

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

/-- **`newConfig()`**: the `config` at `p` in its default state (`mainSt0`), no flag set; its feature gate is not nil. (`logutil`'s default level
is a package variable, any string `lvl`.) By the holder of the package state: `AddFlags` stores to `rafthttp`'s two timeouts. -/
abbrev etcdmain.newConfig.spec : Prop :=
  ∀ (lvl : GoString) (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.features ∗
      embed.varsInit ∗ etcdmain.varsInit ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogFormat ↦□ go!"json" ∗
      embed.raftTimeouts ∗ ownInitLb g σ0 }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.newConfig)) (Val #()))
  {{ (p f : Loc) (l : embed.FlagLocs) (m : etcdmain.MainLocs) (r : embed.CfgRefs), RET #p;
      etcdmain.ownCmd p f l m r (etcdmain.mainSt0 r lvl) [] ∗ embed.ownDiscovery r.secure r.auth ∗
      ownInitLb g σ0 ∗ ⌜r.gate ≠ null⌝ ∗
      □ (∀ (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
        ⌜(∀ f ∈ serverFeatures, (K !! f).isSome) ∧ featureLabelsOk K⌝ -∗ featuregate.isGate r.gate K E -∗
        isFeatureGate (fgOf r.gate) ∗ □ ∀ f : GoString, ⌜(K !! f).isSome⌝ -∗
          featureIs (fgOf r.gate) f (featuregate.gateValue K E f)) }}

end spec

end EtcdGrove
end Perennial

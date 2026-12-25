/-
`(*embed.Config).AddFlags(fs)` binds the configuration's fields, and the values it allocates, to the flags of `fs`
(`embed.flagBindings`). The configuration is `NewConfig`'s: every flag's default is then its field's value, so
registering it leaves the configuration unchanged. The flag set is empty, as `etcdmain`'s is.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.FlagDefs
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.flags.PkgInit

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

/-- **`cfg.AddFlags(fs)`** of a default configuration, `fs` having no flags: `fs` has `embed.flagBindings`, none set,
the configuration is unchanged, and the caller owns the values allocated. The feature gate is closed.
It stores each flag's default, `rafthttp`'s two timeouts among them, so the caller holds the package state (`ownInitLb`). The two flags keep the
variables' addresses and nothing of their ownership: a `Set` of one is a later store, which needs the package state again. -/
abbrev embed.Config.AddFlags.spec : Prop :=
  ∀ (p fs : Loc) (r : embed.CfgRefs) (lvl : GoString) (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ embed.varsInit ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogFormat ↦□ go!"json" ∗
      flag.flagsBound fs [] [] ∗ p ↦ embed.defaultCfg r lvl ∗ embed.ownDiscovery r.secure r.auth ∗
      embed.raftTimeouts ∗ ownInitLb g σ0 ∗ featuregate.ownGateAt r.gate false serverGateKnown ∅ }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"AddFlags")) (Val #fs))
  {{ (l : embed.FlagLocs), RET #();
      flag.flagsBound fs (embed.flagBindings p r.secure r.auth r.gate l) [] ∗ embed.ownFlagVals l {} ∗
      p ↦ embed.defaultCfg r lvl ∗ embed.ownDiscovery r.secure r.auth ∗
      ownInitLb g σ0 ∗ featuregate.ownGateAt r.gate true serverGateKnown ∅ }}

end spec

end EtcdGrove
end Perennial

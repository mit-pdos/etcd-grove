/-
`(*config).parse(arguments)`: the command line and the environment, read into the configuration, which is validated.

The arguments are settings `--name=value` that their flags accept (`etcdmain.MainArg`), and the environment has no
`ETCD_*` variable of a flag that they do not set, nor `ETCD_VERSION`, nor `ETCD_CONFIG_FILE`. Other command lines
(`--help`, `--version`, a configuration file, a flag that etcd refuses) are out of the spec: `parse` prints and exits the
process, or returns an error.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Logging
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Defs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__Validate
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StateOk
public import Spec.os.Getenv
public import Proof.go_etcd_io.etcd.pkg.v3.flags.PkgInit
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.PkgInit
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.logutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.Init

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

/-- **`cfg.parse(arguments)`** on `newConfig`'s `config` (see the file header), the settings `args` making the state
`applyArgs (mainSt0 r0 lvl) args`, which is valid (`etcdmain.stateOk`): no error, and the configuration is
`parsedCfg` of that state for some references `r`, but for the logging's fields. `P` is what `setupLogging` needs, which
the outputs `["default"]` and the logger's mutex give. By the holder of the package state, as `configFromCmdLine`. -/
abbrev etcdmain.config.parse.spec (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (p f : Loc) (l : embed.FlagLocs) (m : etcdmain.MainLocs) (r0 : embed.CfgRefs) (lvl : GoString)
    (arguments : GoSlice) (args : List etcdmain.MainArg) (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  (∀ a ∈ args, a.ok) →
  etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args) (args.map (·.name)) →
  Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [] →
  (∀ n ∈ etcdmain.mainNames, n ∉ args.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = []) →
  (∀ r : embed.ParsedRefs, etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
    r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
      P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args) r)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.internal.testlog ∗
      isPkgInit (PROP := IProp GF) pkg_id.net ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗ embed.varsInit ∗ etcdmain.varsInit ∗ embed.raftTimeouts ∗ ownInitLb g σ0 ∗
      etcdmain.ownCmd p f l m r0 (etcdmain.mainSt0 r0 lvl) [] ∗
      arguments ↦*□ (args.map fun a => flag.argText a.name a.text) }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config.ty @!! go!"parse")) (Val #arguments))
  {{ (r : embed.ParsedRefs) (c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config), RET #interface.nil;
      ⌜etcdmain.keepsRefs r0 r ∧ embed.sameButLogging (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args) r) c'⌝ ∗
      (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ c' ∗ zapLoggerOk c'.logger' ∗ embed.ownLoggerMu c'.loggerMu' ∗ embed.isLogged c' ∗ etcdmain.ownParsed r ((etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args)).vals ∗
      featuregate.isGate r0.gate serverGateKnown ((etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) args)).gates ∗
      (∃ m : GMap GoString Bool, r0.flagsSet ↦$ m ∗ ⌜∀ n, m !! n = if n ∈ args.map (·.name) then some true else none⌝) ∗ ownInitLb g σ0 }}

end spec

end EtcdGrove
end Perennial

/-
`startEtcdOrProxyV2(args)` (`server/etcdmain/etcd.go:43`): the body of etcd's `main` for the server, on a command line `args` that `parse` accepts. It
never returns. Proved up to and from its call of `startEtcd` (`Proof/go_etcd_io/etcd/server/v3/etcdmain/startEtcdOrProxyV2.lean`); `startEtcd` and the
statements after it are hypotheses of the proof. (p2-su-main, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartState
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.newConfig
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.config__parse
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **`startEtcdOrProxyV2(args)`**, `args` the program's name and the settings `sets`, which make a valid state of the flags (`etcdmain.stateOk`,
`etcdmain.startOk`), by the holder of the program's package state. The data directory `dir` they name is in the state `D`: absent, or a directory with
or without `member`, and without `proxy` (etcd panics on a v2 proxy's). It never returns. `P` is what `setupLogging` needs, as in `parse`'s spec;
`F` is passed on to `startEtcd`. -/
abbrev etcdmain.startEtcdOrProxyV2.spec (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
    (lvl : GoString) (sets : List etcdmain.MainArg) (R : Roots) (qc : Qp) (D : etcdmain.DataDir) : Prop :=
  ∀ (argsSl : GoSlice) (prog dir : GoString) (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  (∀ a ∈ sets, a.ok) →
  (∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) (sets.map (·.name)) ∧
    etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).cfg.Dir' = dir) →
  Fs.fsEnv (L := hG.goose_localGS) go!"ETCD_VERSION" = [] →
  (∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := hG.goose_localGS) (flags.envName go!"ETCD" n) = []) →
  (∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
    r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp GF) ⊢
      P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) r)) →
  D.hasProxy = false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.internal.testlog ∗ isPkgInit (PROP := IProp GF) pkg_id.net ∗
      isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.tlsutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.features ∗
      isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog ∗
      isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      isPkgInit (PROP := IProp GF) pkg_id.strings ∗
      embed.varsInit ∗ etcdmain.varsInit ∗ etcdmain.dirTypesInit ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogFormat ↦□ go!"json" ∗
      osInv ∗ osSharedInv R ∗ D.own R dir qc ∗ embed.ownRaftTimeouts ∗ ownInitLb g σ0 ∗ F ∗
      argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2)) (Val #argsSl))
  {{ (v : val), RET v; False }}

end spec

end EtcdGrove
end Perennial

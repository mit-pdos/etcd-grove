/-
`etcdmain.Main(args)` (`server/etcdmain/main.go:25`), etcd's `main` but for `os.Args`: it checks the machine's architecture and, `args` naming no subcommand
(`gateway`, `grpc-proxy`), calls `startEtcdOrProxyV2(args)`. (p2-su-start, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2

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

/-- **`Main(args)`**, of the program's name and the settings `sets`: as `startEtcdOrProxyV2.spec`. An argument `--name=value` is no subcommand, so
`rootCmd` does not run. It never returns. -/
abbrev etcdmain.Main.spec (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp GF) (F : IProp GF)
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
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
      osInv ∗ osSharedInv R ∗ D.own R dir qc ∗ ownInitLb (pkgInitOff grpcFixers g) σ0 ∗ F ∗
      argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl))
  {{ (v : val), RET v; False }}

end spec

end EtcdGrove
end Perennial

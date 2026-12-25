/-
`embed.print` (`server/embed/etcd.go:305`), `StartEtcd`'s log line of its configuration. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts
public import Proof.go_etcd_io.etcd.server.v3.embed.SrvCfgOf

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`runtime.GOMAXPROCS(0)`** returns some integer. An open obligation: Perennial translates the function by name only. -/
abbrev runtime.GOMAXPROCS.law : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.runtime }}
    (App (Val (@! runtime.GOMAXPROCS)) (Val #(W64 0)))
  {{ (n : w64), RET #n; True }}

/-- **`runtime.NumCPU()`** returns some integer. An open obligation: Perennial translates the function by name only. -/
abbrev runtime.NumCPU.law : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.runtime }}
    (App (Val (@! runtime.NumCPU)) (Val #()))
  {{ (n : w64), RET #n; True }}

/-- **`version.GitSHA`** holds some string for good, once the package is initialized. An open obligation: `api/v3/version/PkgInit.lean` states this of
`Version` and `APIVersion` and not of `GitSHA`, which its initializer sets too. -/
abbrev version.GitSHA.law : Prop :=
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version ⊢ ∃ s : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ s

/-- **`print(lg, ec, sc, memberInitialized)`**: it only reads what the two configurations refer to: the lists, the feature gate, and the initial
cluster, if there is one (`im`). -/
abbrev embed.print.spec : Prop :=
  ∀ (lg : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (sc : go_etcd_io.etcd.server.v3.config.ServerConfig) (mi im : Bool)
    (us : embed.CfgURLs) (es : List (GoString × GoString)) (g : Loc)
    (K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec) (E : GMap GoString Bool),
  sc.DiscoveryCfg' = c.DiscoveryCfg' → sc.DataDir'.length < 2 ^ 60 → sc.ServerFeatureGate' = fgOf g →
  (go!",".intercalate (featuregate.gateLines E)).length < 2 ^ 61 → embed.clusterFits es →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ zapLoggerOk lg ∗ embed.isCfgRefs c us ∗ featuregate.isGate g K E ∗
      embed.isInitialCluster im es sc.InitialPeerURLsMap' }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.embed.print)) (Val #lg)) (Val #c)) (Val #sc)) (Val #mi))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

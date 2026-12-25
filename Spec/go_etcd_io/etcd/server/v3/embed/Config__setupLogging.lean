/-
`(*embed.Config).setupLogging()` (`server/embed/config_logging.go:46`), what `Validate` needs of it.

Proved at `P := embed.defaultLogging` (`Proof/go_etcd_io/etcd/server/v3/embed/Config__setupLogging.lean`), a deployment's logging.
(real start-up, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Logging
public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Proof.go_uber_org.zap.PkgInit
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.PkgInit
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

/-- **`cfg.setupLogging()`** of a configuration whose logging part is as the client `P` says: no error; a logger, and the
configuration unchanged but for the fields it sets (`embed.sameButLogging`); and the logger's mutex, for the calls of `GetLogger`
(`embed.ownLoggerMu`), which with
`embed.isLogged` is what a second call needs (`embed.defaultLogging_of_isLogged`). -/
abbrev embed.Config.setupLogging.spec (P : go_etcd_io.etcd.server.v3.embed.Config → IProp GF) : Prop :=
  ∀ (p : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      P c ∗ p ↦ c }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"setupLogging")) (Val #()))
  {{ (c' : go_etcd_io.etcd.server.v3.embed.Config), RET #interface.nil;
      ⌜embed.sameButLogging c c'⌝ ∗ p ↦ c' ∗ zapLoggerOk c'.logger' ∗ embed.ownLoggerMu c'.loggerMu' ∗ embed.isLogged c' }}

end spec

end EtcdGrove
end Perennial

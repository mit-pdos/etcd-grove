/-
`(*embed.Config).SetupGlobalLoggers()` (`server/embed/config_logging.go:230`): zap's global logger becomes the configuration's, and grpc's a new
one that drops informational messages and writes the others to the standard error. At log level `debug` it does something else (grpc logs through
the configuration's logger, and `grpc.EnableTracing` is set); the spec is of every other level.

`grpclog.SetLoggerV2` writes grpc's logger variables without a lock, so only the program's start may call it: the caller holds the package state
(`EtcdGrove.ownInitLb`), as `main` does until it starts a goroutine. (p2-su-main, 2026-12-24) Proved in
`Proof/go_etcd_io/etcd/server/v3/embed/Config__SetupGlobalLoggers.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.LoggerMu
public import Proof.go_uber_org.zap.PkgInit
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.runtime.PkgInit
public import Spec.go_uber_org.zap.Defs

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

/-- **`cfg.SetupGlobalLoggers()`**, at a log level other than `debug`: the configuration, its logger's mutex and the package state come back. -/
abbrev embed.Config.SetupGlobalLoggers.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  c.LogLevel' ≠ go!"debug" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog ∗
      p ↦{dq} c ∗ embed.ownLoggerMu c.loggerMu' ∗ zapLoggerOk c.logger' ∗ EtcdGrove.ownInitLb g σ0 }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"SetupGlobalLoggers")) (Val #()))
  {{ RET #(); p ↦{dq} c ∗ embed.ownLoggerMu c.loggerMu' ∗ EtcdGrove.ownInitLb g σ0 }}

end spec

end EtcdGrove
end Perennial

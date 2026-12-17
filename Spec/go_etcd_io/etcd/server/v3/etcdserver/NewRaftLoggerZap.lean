/-
`NewRaftLoggerZap(lg)` (`zap_raft.go` at the etcd pin `edc800c6f`: `&zapRaftLogger{lg: lg, sugar:
lg.Sugar()}` as a `raft.Logger`). Claim #34, stage 4 (2026-11-25). Lean-first.

**Proved over its body** (pinS boot, 2026-12-16, etcd-grove#94: `Proof/.../NewRaftLoggerZap.lean`, over zap's
`AddCallerSkip`, `WithOptions`, `Sugar` and the sugared `Debugf`/`Infof`/`Warnf`/`Errorf`, all proved over
zap's code; until then the trust-boundary axiom `NewRaftLoggerZap.implOk` over an `opaque` body, etcd-grove#94
N3, and before that `NewRaftLoggerZap.wp_proof` over the table entry; premises to axioms, item C, 2026-11-24:
until then the closed theorems took the weaker premise `rnLoggerZapOk`). It holds for a logger as
`zap.NewNop()` builds it: `WithOptions` and `Sugar` clone the non-nil logger, keeping its core; the
`*zapRaftLogger`'s `Infof`, `Debugf`, `Warningf`, `Errorf` call the sugared logger's, whose `log` returns at
once when the core (`nopCore`) is not enabled at the level (zap v1.28.0 `sugar.go`, `log`: `lvl <
DPanicLevel && !s.base.Core().Enabled(lvl)`), so each returns with no effect: `isLogger` (raft's logger
contract). (i85-zapnamed, 2026-12-10, ledger 2026-12-10, coordinator-E #85 7597331824) The logger is a
`zapLoggerN` (what `Logger.Named` returns: as `zapLoggerOk`, its name shorter than `2^41` instead of
`2^40`). The returned logger's type is `*zapRaftLogger` (#94 pin32 G1, 2026-12-17: `zap_raft.go:39-42`,
the function's only return, `&zapRaftLogger{...}`), so that the pin gate keys `isLogger`'s method calls on
that type (`bootstrap.go:590`, `Logger: NewRaftLoggerZap(cfg.Logger.Named("raft"))`, carries it into the
bootstrap posts' `bootOkK`/`bootOkRK`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- See the file header. -/
abbrev NewRaftLoggerZap.spec : Prop :=
  ∀ (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerN lg }}
    (App (Val (@! NewRaftLoggerZap)) (Val #lg))
  {{ (l : GoInterface), RET #l; ∃ lok : GoInterfaceOk, ⌜l = interface.ok lok⌝ ∗
      ⌜lok.ty = go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.zapRaftLogger.ty⌝ ∗ isLogger lok }}

end spec

end EtcdGrove
end Perennial

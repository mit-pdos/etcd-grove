/-
`(*embed.Config).GetLogger()` (`server/embed/config_logging.go:36`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__GetLogger.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Perennial.Proof.sync.RWMutexGuard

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

/-- **`cfg.GetLogger()`**: the configuration's logger, read under `loggerMu`. The caller holds a reader slot of the mutex,
whatever it guards. -/
abbrev embed.Config.GetLogger.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (P : Qp → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ p ↦{dq} c ∗ _root_.Perennial.sync.ownRWMutex c.loggerMu' P }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"GetLogger")) (Val #()))
  {{ RET #c.logger'; p ↦{dq} c ∗ _root_.Perennial.sync.ownRWMutex c.loggerMu' P }}

end spec

end EtcdGrove
end Perennial

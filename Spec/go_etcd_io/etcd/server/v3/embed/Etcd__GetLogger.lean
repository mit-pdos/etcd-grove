/-
`(*embed.Etcd).GetLogger()` (`server/embed/etcd.go:923`). (p2-su-start, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Goroutines

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`e.GetLogger()`**: the logger of `e`'s configuration, read under `loggerMu`, with a reader slot borrowed for a level-`1` token
(`embed.loggerPool`). It reads nothing else of `e`: `Close` calls it on an `Etcd` that is not started. -/
abbrev embed.Etcd.GetLogger.spec : Prop :=
  ∀ (e : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (γ : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"cfg" e) ↦{dq} c ∗ embed.loggerPool c.loggerMu' γ ∗ levelTok 1 }}
    (App (Val (e @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Etcd.ty @!! go!"GetLogger")) (Val #()))
  {{ RET #c.logger'; (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"cfg" e) ↦{dq} c ∗ levelTok 1 }}

/-- **`e.GetLogger()`, by the owner of a reader slot of `loggerMu`** (`embed.loggerSlot`), before the slots are pooled: what the early `Close` calls. -/
abbrev embed.Etcd.GetLogger.specSlot : Prop :=
  ∀ (e : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"cfg" e) ↦{dq} c ∗ embed.loggerSlot c.loggerMu' }}
    (App (Val (e @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Etcd.ty @!! go!"GetLogger")) (Val #()))
  {{ RET #c.logger'; (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"cfg" e) ↦{dq} c ∗ embed.loggerSlot c.loggerMu' }}

end spec

end EtcdGrove
end Perennial

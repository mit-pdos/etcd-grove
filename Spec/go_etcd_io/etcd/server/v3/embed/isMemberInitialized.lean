/-
`embed.isMemberInitialized(cfg)` (`server/embed/util.go:23`). (p2-su-start, 2026-12-24) Proved in
`Proof/go_etcd_io/etcd/server/v3/embed/isMemberInitialized.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartServer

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

/-- **`isMemberInitialized(cfg)`**, with a WAL directory in the configuration: its two reads (`embed.memberAsk`), of which the caller keeps `B` when the
member is initialized, and what it had, `A` at `Exist`'s answer, when it is not. -/
abbrev embed.isMemberInitialized.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config) (A : Bool → IProp GF) (B : IProp GF),
  c.WalDir' ≠ go!"" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ p ↦{dq} c ∗ embed.loggerSlot c.loggerMu' ∗ embed.memberAsk c.logger' c.WalDir' A B }}
    (App (Val (@! go_etcd_io.etcd.server.v3.embed.isMemberInitialized)) (Val #p))
  {{ (b : Bool), RET #b; p ↦{dq} c ∗ embed.loggerSlot c.loggerMu' ∗ (if b then B else iprop(∃ rb : Bool, A rb)) }}

end spec

end EtcdGrove
end Perennial

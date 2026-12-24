/-
`(*embed.Config).ElectionTicks()` (`server/embed/config.go:1204`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__ElectionTicks.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs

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

/-- **`cfg.ElectionTicks()`**: the election timeout in ticks, `ElectionMs / TickMs`. The tick is not 0 (`Validate` checks
it; Go's division panics). -/
abbrev embed.Config.ElectionTicks.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config), c.TickMs' ≠ W64 0 →
  {{ (p ↦{dq} c : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"ElectionTicks")) (Val #()))
  {{ RET #(c.ElectionMs' / c.TickMs'); p ↦{dq} c }}

end spec

end EtcdGrove
end Perennial

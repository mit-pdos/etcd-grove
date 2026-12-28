/-
`(*embed.Etcd).Err()` (`server/embed/etcd.go:595`). (p2-su-start, 2026-12-24) Lean-first.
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

/-- **`e.Err()`**: the error channel. What it is, is `embed.isErrc`'s (a receiver uses `embed.errc_recv_au`). -/
abbrev embed.Etcd.Err.spec : Prop :=
  ∀ (e : Loc) (dq : DFrac) (errc : Loc),
  {{ ((structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"errc" e) ↦{dq} errc : IProp GF) }}
    (App (Val (e @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Etcd.ty @!! go!"Err")) (Val #()))
  {{ RET #errc; (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"errc" e) ↦{dq} errc }}

end spec

end EtcdGrove
end Perennial

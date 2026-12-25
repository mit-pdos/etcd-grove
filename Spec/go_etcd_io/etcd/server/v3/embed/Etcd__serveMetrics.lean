/-
`(*embed.Etcd).serveMetrics` (`server/embed/etcd.go:870`), with no address for the metrics. (p2-su-start, 2026-12-25) Proved in
`Proof/go_etcd_io/etcd/server/v3/embed/Etcd__serveMetrics.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`e.serveMetrics()`** of a configuration with no `--listen-metrics-urls`: it does nothing. -/
abbrev embed.Etcd.serveMetrics.specNone : Prop :=
  ∀ (e : Loc) (dq : DFrac) (c : Config), c.ListenMetricsUrls'.len = W64 0 →
  {{ ((structFieldRef Etcd go!"cfg" e) ↦{dq} c : IProp GF) }}
    (App (Val (e @!! go.GoType.PointerType Etcd.ty @!! go!"serveMetrics")) (Val #()))
  {{ RET #GoInterface.nil; (structFieldRef Etcd go!"cfg" e) ↦{dq} c }}

end spec
end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Etcd__serveMetrics.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__serveMetrics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_ListenMetricsUrls

theorem embed.Etcd.serveMetrics.wp_proof : embed.Etcd.serveMetrics.specNone (GF := GF) (hG := hG) := by
  intro e dq c hn
  wp_start as Hc
  wp_auto
  have hd : decide (sint.Z c.ListenMetricsUrls'.len > sint.Z (W64 0)) = false := by rw [hn]; decide
  try simp only [hd]
  try wp_auto
  iapply HΦ
  iframe Hc

end proof
end EtcdGrove
end Perennial

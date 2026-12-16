/-
**Witnesses of the etcd3 store metrics' `implOk` axioms** (etcd-grove#94 N9a, 2026-12-15): `X.implSpec` of a
concrete model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model (and the opaque `latencyTrackerOk` as `True`) turns the axiom into a theorem
(coordinator-E 7742304004, 7742502006). The recorders' models return; `NewEtcdMetricsTracker`'s allocates a zero
tracker, whose `Get` field it gives as the post's persistent points-to.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.metrics.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions]

/-- `NewEtcdMetricsTracker`'s model: a fresh zero `EtcdMetricsTracker` (its `Get` nil), the opaque
`latencyTrackerOk` read as `True`. -/
theorem metrics.NewEtcdMetricsTracker.implOk_witness :
    metrics.NewEtcdMetricsTracker.implSpec (GF := GF) (hG := hG)
      (λ: "gr", (GoAlloc k8s_io.apiserver.pkg.storage.etcd3.metrics.EtcdMetricsTracker.ty) (GoZeroVal k8s_io.apiserver.pkg.storage.etcd3.metrics.EtcdMetricsTracker.ty #()) : val)
      (fun _ => True) := by
  intro gr _ _
  wp_start
  iapply wp_fupd
  wp_alloc mt as Hmt
  iStructNamed Hmt
  ipersist Get
  imodintro
  iapply HΦ
  iframe Get

/-- `OperationLatencyTracker.Record`'s model: it returns. -/
theorem metrics.OperationLatencyTracker.Record.implOk_witness :
    metrics.OperationLatencyTracker.Record.implSpec (GF := GF) (hG := hG) (λ: "t", λ: "err", λ: "start", #() : val) (fun _ => True) := by
  intro t err start
  wp_start
  iapply HΦ
  itrivial

/-- `RecordEtcdBookmark`'s model: it returns. -/
theorem metrics.RecordEtcdBookmark.implOk_witness :
    metrics.RecordEtcdBookmark.implSpec (GF := GF) (hG := hG) (λ: "gr", #() : val) := by
  intro gr _ _
  wp_start
  iapply HΦ
  itrivial

/-- `RecordEtcdEvent`'s model: it returns. -/
theorem metrics.RecordEtcdEvent.implOk_witness :
    metrics.RecordEtcdEvent.implSpec (GF := GF) (hG := hG) (λ: "gr", #() : val) := by
  intro gr _ _
  wp_start
  iapply HΦ
  itrivial

/-- `RecordEtcdRequest`'s model: it returns. -/
theorem metrics.RecordEtcdRequest.implOk_witness :
    metrics.RecordEtcdRequest.implSpec (GF := GF) (hG := hG) (λ: "verb", λ: "gr", λ: "err", λ: "start", #() : val) := by
  intro verb gr err start _ _ _
  wp_start
  iapply HΦ
  itrivial

/-- `RecordListLatency`'s model: it returns. -/
theorem metrics.RecordListLatency.implOk_witness :
    metrics.RecordListLatency.implSpec (GF := GF) (hG := hG) (λ: "gr", λ: "streamed", λ: "start", #() : val) := by
  intro gr streamed start _ _
  wp_start
  iapply HΦ
  itrivial

/-- `RecordStorageListMetrics`'s model: it returns. -/
theorem metrics.RecordStorageListMetrics.implOk_witness :
    metrics.RecordStorageListMetrics.implSpec (GF := GF) (hG := hG) (λ: "gr", λ: "idx", λ: "a", λ: "b", λ: "c", #() : val) := by
  intro gr idx a b c' _ _ _ _ _ _
  wp_start
  iapply HΦ
  itrivial

end witnesses

end EtcdGrove
end Perennial

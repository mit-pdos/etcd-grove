/-
**Witnesses of the etcd3 store metrics' `implOk` axioms** (etcd-grove#94 N9a, 2026-12-15): `X.implSpec` of a
concrete model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model (and the sealed opaque `latencyTrackerOk` as its shared interpretation
`metrics.latencyTrackerOk.interp`, defined here) turns the axiom into a theorem (coordinator-E 7742304004,
7742502006; #94 rule G-6). The recorders' models return; `NewEtcdMetricsTracker`'s allocates a zero
`OperationLatencyTracker` and an `EtcdMetricsTracker` whose `Get` field points to it, and gives that field as the
post's persistent points-to. (Until 2026-12-16 the witnesses read `latencyTrackerOk` as `True`, and the model's
`Get` was nil, which the gate's val-only rule rejected.)
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.metrics.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- **The shared interpretation of `metrics.latencyTrackerOk lt`** (#94 G-6): `lt` is not nil. The axioms
naming the opaque are `NewEtcdMetricsTracker.implOk` (its post states it of the tracker in `Get`) and
`OperationLatencyTracker.Record.implOk` (its premise). Go (apiserver `9c4ec15b8038`,
`pkg/storage/etcd3/metrics/metrics.go`): `NewEtcdMetricsTracker` stores in `Get` the result of
`NewOperationLatencyTracker("get", groupResource)` (`metrics.go:394-398`), which returns
`&OperationLatencyTracker{...}` (`metrics.go:370-377`), the address of a fresh composite literal, never nil.
What `Record` (`metrics.go:380-386`) further relies on, that `latency` and `requests` are the metrics
`WithLabelValues` returned (non-nil interfaces) and nothing writes them later, is about the heap, which a pure fact
about `lt` cannot state. -/
def metrics.latencyTrackerOk.interp (lt : Loc) : Prop :=
  lt ≠ null

section models
variable [GooseExts] [GoGlobalContext]

/-- `NewEtcdMetricsTracker`'s model: a fresh zero `OperationLatencyTracker` `lt`, a fresh zero
`EtcdMetricsTracker` `mt`, `mt.Get = lt`, returning `mt` (Go, `metrics.go:394-398`, also fills `lt`'s fields,
which the axiom's post does not mention). -/
def newEtcdMetricsTrackerImpl : val :=
  LamV "gr"
    (Let "lt" (App (Val (GoInstruction (GoAlloc k8s_io.apiserver.pkg.storage.etcd3.metrics.OperationLatencyTracker.ty)))
        (App (Val (GoInstruction (GoZeroVal k8s_io.apiserver.pkg.storage.etcd3.metrics.OperationLatencyTracker.ty))) (Val #())))
    (Let "mt" (App (Val (GoInstruction (GoAlloc k8s_io.apiserver.pkg.storage.etcd3.metrics.EtcdMetricsTracker.ty)))
        (App (Val (GoInstruction (GoZeroVal k8s_io.apiserver.pkg.storage.etcd3.metrics.EtcdMetricsTracker.ty))) (Val #())))
    (Seq (App (Val (GoInstruction (GoStore
          (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.metrics.OperationLatencyTracker.ty))))
        (Pair (App (Val (GoInstruction (StructFieldRef
          k8s_io.apiserver.pkg.storage.etcd3.metrics.EtcdMetricsTracker.ty go!"Get"))) (Var "mt")) (Var "lt")))
    (Var "mt"))))

end models

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions]

/-- `NewEtcdMetricsTracker`'s model (`newEtcdMetricsTrackerImpl`): `Get` points to a fresh tracker, not nil
(`latencyTrackerOk.interp`). -/
theorem metrics.NewEtcdMetricsTracker.implOk_witness :
    metrics.NewEtcdMetricsTracker.implSpec (GF := GF) (hG := hG) newEtcdMetricsTrackerImpl
      metrics.latencyTrackerOk.interp := by
  intro gr _ _
  wp_start
  iapply wp_fupd
  wp_auto
  icases typedPointsto_not_null_dup _ _ _ $$ lt with ⟨lt, %Hnn⟩
  iStructNamed mt
  ipersist Get
  imodintro
  iapply HΦ
  iframe Get
  ipureintro
  exact Hnn

/-- `OperationLatencyTracker.Record`'s model: it returns. -/
theorem metrics.OperationLatencyTracker.Record.implOk_witness :
    metrics.OperationLatencyTracker.Record.implSpec (GF := GF) (hG := hG) (λ: "t", λ: "err", λ: "start", #() : val) metrics.latencyTrackerOk.interp := by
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

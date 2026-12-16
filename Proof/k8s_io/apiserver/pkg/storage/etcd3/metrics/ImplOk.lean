/-
**The etcd3 store metrics' names-only functions and methods over `opaque` bodies** (etcd-grove#94 N9a, 2026-12-15;
coordinator-E 7742304004, 7742572960). Each function the proofs call but goose does not translate, whose axiom
named the table entry (`X.wp_proof`), is goose `trusted` (`Code/k8s_io/apiserver/pkg/storage/etcd3/metrics.toml`):
its body is an `opaque X.impl` (`TrustedCode/k8s_io/apiserver/pkg/storage/etcd3/metrics.lean`), to which the
package's `Assumptions` pin the entry (`FuncUnfold`, `MethodUnfold (ptr OperationLatencyTracker)`). `X.implSpec impl`
is `X.spec` with the body `impl` in place of the entry (the opaque `metrics.latencyTrackerOk` a parameter of the
two tracker statements), the axiom `X.implOk` is `X.implSpec X.impl`, and `X.wp_proof : X.spec` (the files
`<X>.lean`) is a theorem from it. Witnesses: `ImplOkWitness.lean` (all seven; `latencyTrackerOk` read by its
shared interpretation `latencyTrackerOk.interp`, not nil).
-/
module

public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.NewEtcdMetricsTracker
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.OperationLatencyTracker__Record
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdBookmark
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdEvent
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdRequest
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordListLatency
public import Spec.k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordStorageListMetrics

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions]

/-- `metrics.NewEtcdMetricsTracker.spec` of the body `impl` in place of the table entry, with the opaque
`metrics.latencyTrackerOk` a parameter `ok` (shared with `Record`'s, which the witnesses read by its shared
interpretation `metrics.latencyTrackerOk.interp`, `ImplOkWitness.lean`). -/
abbrev metrics.NewEtcdMetricsTracker.implSpec (impl : val) (ok : Loc → Prop) : Prop :=
  ∀ (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource),
  utf8Valid gr.Group' → utf8Valid gr.Resource' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics }}
    (App (Val impl) (Val #gr))
  {{ (mt lt : Loc), RET #mt;
      structFieldRef k8s_io.apiserver.pkg.storage.etcd3.metrics.EtcdMetricsTracker go!"Get" mt ↦□
        lt ∗ ⌜ok lt⌝ }}

/-- `metrics.OperationLatencyTracker.Record.spec` of the body `impl` in place of the table entry
(`ok`: `metrics.latencyTrackerOk`). -/
abbrev metrics.OperationLatencyTracker.Record.implSpec (impl : val) (ok : Loc → Prop) : Prop :=
  ∀ (t : Loc) (err : GoInterface) (start : time.Time),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics ∗
      ⌜ok t⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err }}
    (App (App (App (Val impl) (Val #t)) (Val #err)) (Val #start))
  {{ RET #(); True }}

/-- `metrics.RecordEtcdBookmark.spec` of the body `impl` in place of the table entry. -/
abbrev metrics.RecordEtcdBookmark.implSpec (impl : val) : Prop :=
  ∀ (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource),
  utf8Valid gr.Group' → utf8Valid gr.Resource' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics }}
    (App (Val impl) (Val #gr))
  {{ RET #(); True }}

/-- `metrics.RecordEtcdEvent.spec` of the body `impl` in place of the table entry. -/
abbrev metrics.RecordEtcdEvent.implSpec (impl : val) : Prop :=
  ∀ (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource),
  utf8Valid gr.Group' → utf8Valid gr.Resource' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics }}
    (App (Val impl) (Val #gr))
  {{ RET #(); True }}

/-- `metrics.RecordEtcdRequest.spec` of the body `impl` in place of the table entry. -/
abbrev metrics.RecordEtcdRequest.implSpec (impl : val) : Prop :=
  ∀ (verb : GoString) (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource)
    (err : GoInterface) (start : time.Time),
  utf8Valid verb → utf8Valid gr.Group' → utf8Valid gr.Resource' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics ∗
      go_etcd_io.etcd.cache.v3.statusErrOk err }}
    (App (App (App (App (Val impl) (Val #verb)) (Val #gr)) (Val #err)) (Val #start))
  {{ RET #(); True }}

/-- `metrics.RecordListLatency.spec` of the body `impl` in place of the table entry. -/
abbrev metrics.RecordListLatency.implSpec (impl : val) : Prop :=
  ∀ (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource) (streamed : Bool) (start : time.Time),
  utf8Valid gr.Group' → utf8Valid gr.Resource' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics }}
    (App (App (App (Val impl) (Val #gr)) (Val #streamed)) (Val #start))
  {{ RET #(); True }}

/-- `metrics.RecordStorageListMetrics.spec` of the body `impl` in place of the table entry. -/
abbrev metrics.RecordStorageListMetrics.implSpec (impl : val) : Prop :=
  ∀ (gr : k8s_io.apimachinery.pkg.runtime.schema.GroupResource) (idx : GoString) (a b c' : w64),
  0 ≤ sint.Z a → 0 ≤ sint.Z b → 0 ≤ sint.Z c' →
  utf8Valid gr.Group' → utf8Valid gr.Resource' → utf8Valid idx →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3.metrics }}
    (App (App (App (App (App (Val impl) (Val #gr)) (Val #idx)) (Val #a)) (Val #b)) (Val #c'))
  {{ RET #(); True }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions]

include sem in
/-- The trust boundary of `NewEtcdMetricsTracker` (until etcd-grove#94 N9a the axiom `metrics.NewEtcdMetricsTracker.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/NewEtcdMetricsTracker.lean`). -/
axiom metrics.NewEtcdMetricsTracker.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions] :
  metrics.NewEtcdMetricsTracker.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.storage.etcd3.metrics.NewEtcdMetricsTracker.impl metrics.latencyTrackerOk

include sem in
/-- The trust boundary of `OperationLatencyTracker.Record` (until etcd-grove#94 N9a the axiom `metrics.OperationLatencyTracker.Record.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/OperationLatencyTracker__Record.lean`). -/
axiom metrics.OperationLatencyTracker.Record.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions] :
  metrics.OperationLatencyTracker.Record.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.storage.etcd3.metrics.OperationLatencyTracker.Record.impl metrics.latencyTrackerOk

include sem in
/-- The trust boundary of `RecordEtcdBookmark` (until etcd-grove#94 N9a the axiom `metrics.RecordEtcdBookmark.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/RecordEtcdBookmark.lean`). -/
axiom metrics.RecordEtcdBookmark.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions] :
  metrics.RecordEtcdBookmark.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdBookmark.impl

include sem in
/-- The trust boundary of `RecordEtcdEvent` (until etcd-grove#94 N9a the axiom `metrics.RecordEtcdEvent.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/RecordEtcdEvent.lean`). -/
axiom metrics.RecordEtcdEvent.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions] :
  metrics.RecordEtcdEvent.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdEvent.impl

include sem in
/-- The trust boundary of `RecordEtcdRequest` (until etcd-grove#94 N9a the axiom `metrics.RecordEtcdRequest.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/RecordEtcdRequest.lean`). -/
axiom metrics.RecordEtcdRequest.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions] :
  metrics.RecordEtcdRequest.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordEtcdRequest.impl

include sem in
/-- The trust boundary of `RecordListLatency` (until etcd-grove#94 N9a the axiom `metrics.RecordListLatency.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/RecordListLatency.lean`). -/
axiom metrics.RecordListLatency.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions] :
  metrics.RecordListLatency.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordListLatency.impl

include sem in
/-- The trust boundary of `RecordStorageListMetrics` (until etcd-grove#94 N9a the axiom `metrics.RecordStorageListMetrics.wp_proof`, over the
table entry); see its spec (`Spec/k8s_io/apiserver/pkg/storage/etcd3/metrics/RecordStorageListMetrics.lean`). -/
axiom metrics.RecordStorageListMetrics.implOk [_root_.Perennial.k8s_io.apiserver.pkg.storage.etcd3.metrics.Assumptions] :
  metrics.RecordStorageListMetrics.implSpec (GF := GF) (hG := hG) k8s_io.apiserver.pkg.storage.etcd3.metrics.RecordStorageListMetrics.impl

end axioms

end EtcdGrove
end Perennial

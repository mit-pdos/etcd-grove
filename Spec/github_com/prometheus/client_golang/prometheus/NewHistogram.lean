/-
prometheus's `NewHistogram(opts)` (names only): a histogram whose one descriptor is named
`BuildFQName(opts.Namespace, opts.Subsystem, opts.Name)`, over increasing buckets.
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.Registry
public import Proof.github_com.prometheus.client_golang.prometheus.RegInv
public import Proof.github_com.prometheus.client_golang.prometheus.Metric
public import Proof.github_com.prometheus.client_golang.prometheus.PkgInit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `prometheus.NewHistogram(opts)` of label-free options whose `Buckets` slice `s` holds strictly
increasing finite non-negative bounds (`bucketsOk`), with a valid name, returns a histogram
(`metric.histSpec`: `Observe` of any value returns) that describes one descriptor, of `opts`'
fully-qualified name. The package's initializer has run (its `DefBuckets` replace empty
buckets, and `Observe` reads other packages' variables). The histogram keeps `s` as its upper bounds (`upperBounds: opts.Buckets`,
read by every `Observe`): the slice's points-to is consumed. The result is a `*histogram`
(2026-12-16, #94 pin428 G3, coordinator-E 7790513163: exposed so that a package fact can pin its metric's type;
client_golang v1.24.1 `histogram.go:526-527`: `NewHistogram` returns `newHistogram(...)`, whose only return is
`return h` (`:614`) of `h := &histogram{...}` (`:562`), its other exits panics; what `NewHistogram.implSpec` already
says). -/
abbrev prometheus.NewHistogram.spec : Prop :=
  ∀ (o : github_com.prometheus.client_golang.prometheus.HistogramOpts) (ns sub name help : GoString)
    (s : GoSlice) (bs : List w64) (dq : DFrac),
  prometheus.histOpts o ns sub name help s →
  prometheus.bucketsOk bs →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗ s ↦*{dq} bs }}
    (App (Val (@! github_com.prometheus.client_golang.prometheus.NewHistogram)) (Val #o))
  {{ (h : GoInterfaceOk), RET #(GoInterface.ok h);
      prometheus.metric.histSpec h ∗
      prometheus.collectorName h (prometheus.fqName ns sub name) ∗
      ⌜∃ l : Loc, h = ⟨go.GoType.PointerType github_com.prometheus.client_golang.prometheus.histogram.ty, #l⟩⌝ }}

end spec

end EtcdGrove
end Perennial

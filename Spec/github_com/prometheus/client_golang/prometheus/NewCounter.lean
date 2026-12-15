/-
prometheus's `NewCounter(opts)` (names only; item 8, the read package's initializer): a counter
whose one descriptor is named `BuildFQName(opts.Namespace, opts.Subsystem, opts.Name)`.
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
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `prometheus.NewCounter(opts)` of label-free options with a valid name returns a counter
(`metric.counterSpec`: `Inc` and `Add` of a non-negative value return) that describes one
descriptor, of `opts`' fully-qualified name. The package's initializer has run (`isPkgInitSome`:
`Inc` and `Add` use `sync/atomic`; etcd-grove#94 N1, 2026-12-15, ledger: until then the precondition was
`True`, which the counter's translated methods cannot meet). -/
abbrev prometheus.NewCounter.spec : Prop :=
  ∀ (o : github_com.prometheus.client_golang.prometheus.CounterOpts) (ns sub name help : GoString),
  prometheus.counterOpts o ns sub name help →
  prometheus.nameOk (prometheus.fqName ns sub name) →
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus }}
    (App (Val (@! github_com.prometheus.client_golang.prometheus.NewCounter)) (Val #o))
  {{ (c : GoInterfaceOk), RET #(GoInterface.ok c);
      prometheus.metric.counterSpec c ∗
      prometheus.collectorName c (prometheus.fqName ns sub name) }}

end spec

end EtcdGrove
end Perennial

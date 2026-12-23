/-
`clientv3.WithSort(target, order)` for every target and order, the ascending sort by key included, whose closure
writes a variable it captured (`WithSort.spec` excludes it). Lean-first (no Rocq counterpart); #102 item 8,
2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `WithSort(target, order)`: an option setting the sort option. The closure may rewrite the `order` it captured
(to `SortNone`, for `SortByKey` ascending), so calling it needs a resource `R` (that variable), given back
(`optSpecRes`): its calls are made one at a time. -/
abbrev WithSort.specRes : Prop :=
  ∀ (target order : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.WithSort)) (Val #target)) (Val #order))
  {{ (f : GoFunc), RET #f; ∃ R : IProp GF, R ∗ optSpecRes f (withSortM target order) R }}

end spec

end EtcdGrove
end Perennial

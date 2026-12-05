/-
`rangeSortOrder` (`range.go`, the fork's `b05777695`). Lean-first; see `InvRange.lean`,
`RangeModel.lean`. The request at any fraction of its rewritable fields, given back
(`txn.rangeRequestAt`, as `HasRevisionFilters`): it reads only the sort fields.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RequestAt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.txn
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- `rangeSortOrder(r)`: the order the server sorts the request `r` (denoting `o`) by
(`rangeSortOrderOf`: ascending for a target other than the key with no order, else the
request's), as the Go `int32` (`RangeRequest_SortOrder`). -/
abbrev txn.rangeSortOrder.spec : Prop :=
  ∀ (r : Loc) (dq : DFrac) (o : OpFull),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗
      txn.rangeRequestAt r dq o }}
    (App (Val (@! txn.rangeSortOrder)) (Val #r))
  {{ RET #(W32 (sint.Z (txn.rangeSortOrderOf o))); txn.rangeRequestAt r dq o }}

end spec

end EtcdGrove
end Perennial

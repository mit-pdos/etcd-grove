/-
`rangeSortOrder` (`range.go`, added by etcd-io/etcd#22615). Lean-first; see `RangeModel.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvRange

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

/-- `rangeSortOrder(r)`: the order the server sorts and limits by (`rangeSortOrderOf`: ascending
for a target other than the key with no order), as the `int32` it is. -/
abbrev txn.rangeSortOrder.spec : Prop :=
  ∀ (r : Loc) (o : OpFull),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗
      txn.rangeRequestIs r o }}
    (App (Val (@! txn.rangeSortOrder)) (Val #r))
  {{ RET #(W32 (sint.Z (txn.rangeSortOrderOf o))); True }}

end spec

end EtcdGrove
end Perennial

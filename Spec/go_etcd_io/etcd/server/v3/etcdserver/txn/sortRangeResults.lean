/-
`sortRangeResults` (`range.go`): the sort.
Lean-first; see `InvRange.lean`, `RangeModel.lean`.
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

/-- `sortRangeResults(rr, r, lg)`: the key-values sorted as the request asks (`srvSorted`: a
permutation sorted by the target, ascending or descending, when `effSortOrder` is `1` or `2`;
unchanged otherwise). Premises: the sort target is one of the protobuf's (`validSortTarget`; else
`lg.Panic`), and a sort sorts at most `2 ^ 62` key-values safe to sort (`mvcc.api.kvSortOk`:
positive revisions and versions, strict M1, 2026-11-05, in place of `txn.kvOk`'s non-negative
ones; `sort.Sort`'s premise; the comparators' `(a - b) < 0` does not overflow). The request at any fraction `dq` of its rewritable fields, given back (`txn.rangeRequestAt`; at
`DFrac.discard` it is `rangeRequestIs`). -/
abbrev txn.sortRangeResults.spec : Prop :=
  ∀ (rr r lg : Loc) (dq : DFrac) (o : OpFull) (rev count : w64) (vs : List EtcdKv),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗
      txn.rangeResultIs rr rev count vs ∗ txn.rangeRequestAt r dq o ∗ ⌜txn.validSortTarget o⌝ ∗
      ⌜(o.effSortOrder = W64 1 ∨ o.effSortOrder = W64 2) →
        vs.length ≤ 2 ^ 62 ∧ ∀ v ∈ vs, mvcc.api.kvSortOk v⌝ }}
    (App (App (App (Val (@! txn.sortRangeResults)) (Val #rr)) (Val #r)) (Val #lg))
  {{ RET #(); txn.rangeRequestAt r dq o ∗
      ∃ vs' : List EtcdKv, txn.rangeResultIs rr rev count vs' ∗ ⌜txn.srvSorted o vs vs'⌝ }}

end spec

end EtcdGrove
end Perennial

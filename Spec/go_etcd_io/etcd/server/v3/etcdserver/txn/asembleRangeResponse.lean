/-
`asembleRangeResponse` (`range.go`): the response.
Lean-first; see `InvRange.lean`, `RangeModel.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ReplyRt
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

/-- `asembleRangeResponse(rr, r)`: a fresh response (read-only from then on) with header revision
`rr.Rev`, the first `limit` key-values (a positive limit), `More` if more remained
(`srvTrunc`, `srvMore`), values dropped if keys-only (`respKv`), and `rr.Count`. The result's
key-values are the response's (shared, read-only). (#81 R-W D5', 2026-12-05, ledger of that date) And
the reply's runtime cells (`txn.rangeRespRt`), for `dispatch`'s deferred `proto.Size`. The request at any fraction `dq` of its rewritable fields, given back (`txn.rangeRequestAt`; at
`DFrac.discard` it is `rangeRequestIs`). -/
abbrev txn.asembleRangeResponse.spec : Prop :=
  ∀ (rr r : Loc) (dq : DFrac) (o : OpFull) (rev count : w64) (vs : List EtcdKv),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗
      txn.rangeResultIs rr rev count vs ∗ txn.rangeRequestAt r dq o }}
    (App (App (Val (@! txn.asembleRangeResponse)) (Val #rr)) (Val #r))
  {{ (resp : Loc), RET #resp;
      txn.rangeResponseIs resp rev ((txn.srvTrunc o vs).map (txn.respKv o)) (txn.srvMore o vs) count ∗
      txn.respHdrOwn (structFieldRef etcdserverpb.RangeResponse go!"Header" resp) ∗
      txn.rangeRespRt resp ∗ txn.rangeRequestAt r dq o }}

end spec

end EtcdGrove
end Perennial

/-
`etcdserverpb.NewLoggableTxnRequest` (`api/etcdserverpb/raft_internal_stringer.go`; with its body since #94
batch S, 2026-12-16; its stringer's `String` proved since 2026-12-28). Lean-first (no Rocq counterpart); unit P4 (2026-10-14), for the server's read-only
`Txn` (`txn.WarnOfExpensiveReadOnlyTxnRequest` logs the request through it).

`NewLoggableTxnRequest(r)` returns `&txnRequestStringer{r}` as a `fmt.Stringer`, whose `String()`
formats the request's comparisons and operations (values redacted: `newLoggableValueCompare`,
`newLoggablePutRequest`; the others by protobuf's `String()`), reading the request
(`txnRequestIs`, read-only) and the unknown fields of the messages it formats, which must be well formed
(`txnReqRoC`: what the decoder leaves; prototext's `marshalUnknown` panics on malformed ones).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `NewLoggableTxnRequest(r)` of the transaction request `r` (`txnRequestIs`), frozen, its unknown fields well
formed at every level (`txnReqRoC`, 2026-12-23) and its encoded size below `reqSizeMax` (2026-12-28: `strings.Join`
of the operations' texts panics when their total length overflows an `int`; the bound is what `Txn` already takes for
`proto.Marshal`, `txnReqFrozen`): a stringer whose
`String()` returns (`stringerOk`), a `*txnRequestStringer` (`return &txnRequestStringer{request}`,
`api/etcdserverpb/raft_internal_stringer.go:81-83` at etcd `8b012706e`; the dynamic type pinned since
etcd-grove#94 dyn, 2026-12-15, so that `stringerOk`'s `String` is that type's method). -/
abbrev NewLoggableTxnRequest.spec : Prop :=
  ∀ (r : Loc) (t : TxnModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      txn.txnRequestIs r t ∗ (∃ rc : EtcdPb.TxnReqC, EtcdPb.txnReqRoC r rc ∗ ⌜EtcdPb.txnReqSize rc < EtcdPb.reqSizeMax⌝) }}
    (App (Val (@! etcdserverpb.NewLoggableTxnRequest)) (Val #r))
  {{ (p : Loc), RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.txnRequestStringer.ty) #p);
      txn.stringerOk (interface.mkOk (go.GoType.PointerType etcdserverpb.txnRequestStringer.ty) #p) }}

end spec

end EtcdGrove
end Perennial

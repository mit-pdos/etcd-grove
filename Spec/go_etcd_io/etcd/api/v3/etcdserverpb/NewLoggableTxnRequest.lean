/-
`etcdserverpb.NewLoggableTxnRequest` (`api/etcdserverpb/raft_internal_stringer.go`; with its body since #94
batch S, 2026-12-16, its stringer's `String` the trust boundary: `txnRequestStringer.String.implOk`). Lean-first (no Rocq counterpart); unit P4 (2026-10-14), for the server's read-only
`Txn` (`txn.WarnOfExpensiveReadOnlyTxnRequest` logs the request through it).

`NewLoggableTxnRequest(r)` returns `&txnRequestStringer{r}` as a `fmt.Stringer`, whose `String()`
formats the request's comparisons and operations (values redacted: `newLoggableValueCompare`,
`newLoggablePutRequest`; the others by protobuf's `String()`), reading the request
(`txnRequestIs0`, read-only, any sender's request, no wire fact) and, through protobuf's `String()`, the unknown fields of the
messages it formats, which must be well-formed (`EtcdPb.txnReqRoC`: at every level; prototext panics on others,
`notes/axiom-review/string-unknown-fields.md`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn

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

/-- `NewLoggableTxnRequest(r)` of the transaction request `r` (`txnRequestIs0`), frozen (`txnReqRoC`): a stringer whose
`String()` returns (`stringerOk`), a `*txnRequestStringer` (`return &txnRequestStringer{request}`,
`api/etcdserverpb/raft_internal_stringer.go:81-83` at etcd `8b012706e`; the dynamic type pinned since
etcd-grove#94 dyn, 2026-12-15, so that `stringerOk`'s `String` is that type's method). -/
abbrev NewLoggableTxnRequest.spec : Prop :=
  ∀ (r : Loc) (t : TxnModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      txn.txnRequestIs0 r t ∗ (∃ rc : EtcdPb.TxnReqC, EtcdPb.txnReqRoC r rc) }}
    (App (Val (@! etcdserverpb.NewLoggableTxnRequest)) (Val #r))
  {{ (p : Loc), RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.txnRequestStringer.ty) #p);
      txn.stringerOk (interface.mkOk (go.GoType.PointerType etcdserverpb.txnRequestStringer.ty) #p) }}

end spec

end EtcdGrove
end Perennial

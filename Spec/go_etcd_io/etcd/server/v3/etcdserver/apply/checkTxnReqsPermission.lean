/-
`apply.checkTxnReqsPermission` (auth.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`checkTxnReqsPermission(as, ai, lessor, reqs)`**: each operation's check (a range's `IsRangePermitted`, a put's `checkPutAuth`, a delete's `IsRangePermitted` with `PrevKv` and `IsDeleteRangePermitted`, a nested transaction's `checkTxnPermission`): the first error, or `nil`; the `AuthInfo` kept, nothing written. With the lease owner's view (`U = some (L, I)`: `lease.lessorUser`, lent and given back), a `nil` answer also gives the operations' lease class at `I` (`opsLeaseClass`); without (`none`, the server's read path), every operation is a get. -/
abbrev apply.checkTxnReqsPermission.spec : Prop :=
  ∀ (st le : GoInterface) (γ : mvcc.api.MvccName) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF) (RD : IProp GF) (on : auth.AuthMode) (RW : IProp GF) (ai : Loc)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (dq : DFrac) (reqs : GoSlice) (ps : List Loc) (ops : List TxnOp)
    (U : apply.LeaseView) (w : Option lease.LWin),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.isAuthStore st Pk f BT RD on RW ∗ apply.isApplyLessorAny le γ Pk f BT RW ∗ ai ↦{dq} info ∗ RD ∗
      apply.lessorView (mvcc.api.mvccLeases γ) U w ∗ ⌜U = none → ops.all txn.opIsGet = true⌝ ∗
      reqs ↦*□ ps ∗ txn.requestOpsIs ps ops }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.checkTxnReqsPermission))
      (Val #st)) (Val #ai)) (Val #le)) (Val #reqs))
  {{ (err : GoInterface), RET #err; ai ↦{dq} info ∗ RD ∗ apply.lessorView (mvcc.api.mvccLeases γ) U w ∗
      apply.authChkErrIs on err ∗ ⌜on.isOn = false → err = GoInterface.nil⌝ ∗
      (∀ _ : err = GoInterface.nil, apply.opsClass on info ops ∗
        apply.viewClass U (fun I => apply.opsLeaseClass on info I ops)) }}

end spec

end EtcdGrove
end Perennial

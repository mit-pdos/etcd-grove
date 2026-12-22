/-
**What the log interceptor reads of a request** (`v3rpc.logUnaryRequestStats`, `v3rpc/interceptor.go:91-182`;
2026-12-22). After the handler it switches on the response's type and, for the KV service's `Range`, `Put`,
`DeleteRange` and `Txn`, takes the request's `proto.Size` and text. `kvReqLogOk req`: a request of one of the four
types is frozen (`EtcdPb.*ReqRoC`: its fields read-only for good, its hidden cells in protobuf's invariant), as grpc's
decode leaves it (`InvKVConn.lean`'s `recv`), and has the content the redacting stringers' trusted specs take; nothing of
another type. A race would show here: a handler that wrote its request could not give it back frozen. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RespShow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3 EtcdPb

/-- The Go types of the KV service's four requests that the log interceptor reads. -/
def kvReqTy [GooseExts] [GoGlobalContext] (T : go.GoType) : Prop :=
  T = etcdserverpb.RangeRequest.ty ∨ T = etcdserverpb.PutRequest.ty ∨
    T = etcdserverpb.DeleteRangeRequest.ty ∨ T = etcdserverpb.TxnRequest.ty

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `req`, if a `*T`, is as `P` says at its address. -/
def reqLogAt (req : GoInterface) (T : go.GoType) (P : Loc → IProp GF) : IProp GF :=
  iprop(□ ∀ l : Loc, ⌜req = interface.mkOk (go.GoType.PointerType T) #l⌝ -∗ P l)

/-- **What the log interceptor reads of a request** (persistent; see the file header). -/
def kvReqLogOk (req : GoInterface) : IProp GF :=
  iprop(reqLogAt req etcdserverpb.RangeRequest.ty (fun l =>
      iprop((∃ o : OpFull, txn.rangeRequestIs l o) ∗ ∃ c : RangeReqC, rangeReqRoC l c)) ∗
    reqLogAt req etcdserverpb.PutRequest.ty (fun l => iprop(∃ c : PutReqC, putReqRoC l c)) ∗
    reqLogAt req etcdserverpb.DeleteRangeRequest.ty (fun l => iprop(∃ c : DelRangeReqC, delRangeReqRoC l c)) ∗
    reqLogAt req etcdserverpb.TxnRequest.ty (fun l =>
      iprop((∃ t : TxnModel, txn.txnRequestIs0 l t) ∗ ∃ c : TxnReqC, txnReqRoC l c)))

instance reqLogAt_persistent (req : GoInterface) (T : go.GoType) (P : Loc → IProp GF) :
    Persistent (reqLogAt (GF := GF) req T P) := by
  unfold reqLogAt; infer_instance

instance kvReqLogOk_persistent (req : GoInterface) : Persistent (kvReqLogOk (GF := GF) req) := by
  unfold kvReqLogOk; infer_instance

open Iris.ProofMode in
include sem in
theorem reqLogAt_other (req : GoInterface) (T : go.GoType) (P : Loc → IProp GF)
    (h : ∀ l : Loc, req ≠ interface.mkOk (go.GoType.PointerType T) #l) : ⊢ reqLogAt (GF := GF) req T P := by
  unfold reqLogAt
  iintro !> %l %e
  exact absurd e (h l)

open Iris.ProofMode in
include sem in
theorem reqLogAt_intro (T : go.GoType) (P : Loc → IProp GF) (l : Loc) [Persistent (P l)] :
    P l ⊢ reqLogAt (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) T P := by
  unfold reqLogAt
  iintro #H !> %l' %e
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at e
  have := go.intoVal_inj e.2
  subst this
  iexact H

open Iris.ProofMode in
include sem in
/-- **A request of a type the log interceptor does not read.** -/
theorem kvReqLogOk_other (T : go.GoType) (l : Loc) (h : ¬ kvReqTy T) :
    ⊢ kvReqLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) := by
  unfold kvReqTy at h
  simp only [not_or] at h
  unfold kvReqLogOk
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.1 l))
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.2.1 l))
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.2.2.1 l))
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.2.2.2 l))

open Iris.ProofMode in
include sem in
/-- **A `*RangeRequest`.** -/
theorem kvReqLogOk_range (l : Loc) :
    iprop((∃ o : OpFull, txn.rangeRequestIs l o) ∗ ∃ c : RangeReqC, rangeReqRoC l c) ⊢
      kvReqLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #l) := by
  iintro #H
  unfold kvReqLogOk
  isplitr
  · iapply (reqLogAt_intro etcdserverpb.RangeRequest.ty (fun l => iprop((∃ o : OpFull, txn.rangeRequestIs l o) ∗ ∃ c : RangeReqC, rangeReqRoC l c)) l) $$ H
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.RangeRequest.ty, etcdserverpb.PutRequest.ty]) l))
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty]) l))
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.RangeRequest.ty, etcdserverpb.TxnRequest.ty]) l))

open Iris.ProofMode in
include sem in
/-- **A `*PutRequest`.** -/
theorem kvReqLogOk_put (l : Loc) :
    iprop(∃ c : PutReqC, putReqRoC l c) ⊢
      kvReqLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l) := by
  iintro #H
  unfold kvReqLogOk
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty]) l))
  isplitr
  · iapply (reqLogAt_intro etcdserverpb.PutRequest.ty (fun l => iprop(∃ c : PutReqC, putReqRoC l c)) l) $$ H
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty]) l))
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.TxnRequest.ty]) l))

open Iris.ProofMode in
include sem in
/-- **A `*DeleteRangeRequest`.** -/
theorem kvReqLogOk_delRange (l : Loc) :
    iprop(∃ c : DelRangeReqC, delRangeReqRoC l c) ⊢
      kvReqLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l) := by
  iintro #H
  unfold kvReqLogOk
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.RangeRequest.ty]) l))
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.PutRequest.ty]) l))
  isplitr
  · iapply (reqLogAt_intro etcdserverpb.DeleteRangeRequest.ty (fun l => iprop(∃ c : DelRangeReqC, delRangeReqRoC l c)) l) $$ H
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty]) l))

open Iris.ProofMode in
include sem in
/-- **A `*TxnRequest`.** -/
theorem kvReqLogOk_txn (l : Loc) :
    iprop((∃ t : TxnModel, txn.txnRequestIs0 l t) ∗ ∃ c : TxnReqC, txnReqRoC l c) ⊢
      kvReqLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l) := by
  iintro #H
  unfold kvReqLogOk
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.RangeRequest.ty]) l))
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.PutRequest.ty]) l))
  isplitr
  · iapply (reqLogAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.DeleteRangeRequest.ty]) l))
  · iapply (reqLogAt_intro etcdserverpb.TxnRequest.ty (fun l => iprop((∃ t : TxnModel, txn.txnRequestIs0 l t) ∗ ∃ c : TxnReqC, txnReqRoC l c)) l) $$ H

end defs

end EtcdGrove
end Perennial

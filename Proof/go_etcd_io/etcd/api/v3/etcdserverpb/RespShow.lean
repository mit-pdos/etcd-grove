/-
**A unary response an interceptor may read after the handler** (2026-12-22): what etcd's log interceptor
(`v3rpc.logUnaryRequestStats`) reads of the `any` a generated handler returned. It switches on the response's type
and reads the four KV responses (`GetCount`, `GetDeleted`, `GetSucceeded`, `proto.Size`), whether or not the handler
returned an error; every other type it leaves alone. `srvRespShow resp`: a KV response is a nil pointer or a frozen
message (`rangeRespRoC`, ...: every field read-only, the hidden cells in protobuf's invariant), as the services give
them to grpc (`InvKVConn.lean`'s `send`), and nothing of another type (a pointer, or nil). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- The Go types of the KV service's four responses that the log interceptor reads. -/
def kvRespTy [GooseExts] [GoGlobalContext] (T : go.GoType) : Prop :=
  T = etcdserverpb.RangeResponse.ty ∨ T = etcdserverpb.PutResponse.ty ∨
    T = etcdserverpb.DeleteRangeResponse.ty ∨ T = etcdserverpb.TxnResponse.ty

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `resp`, if a `*T`, is a nil pointer or frozen (`P` at its address). -/
def respShowAt (resp : GoInterface) (T : go.GoType) (P : Loc → IProp GF) : IProp GF :=
  iprop(□ ∀ l : Loc, ⌜resp = interface.mkOk (go.GoType.PointerType T) #l⌝ -∗ ⌜l = null⌝ ∨ P l)

/-- **A handler's response, as an interceptor may read it** (persistent; see the file header). -/
def srvRespShow (resp : GoInterface) : IProp GF :=
  iprop(⌜resp = GoInterface.nil ∨ ∃ (t : go.GoType) (l : Loc), resp = interface.mkOk t #l⌝ ∗
    respShowAt resp etcdserverpb.RangeResponse.ty (fun l => iprop(∃ c : RangeRespC, rangeRespRoC l c)) ∗
    respShowAt resp etcdserverpb.PutResponse.ty (fun l => iprop(∃ c : PutRespC, putRespRoC l c)) ∗
    respShowAt resp etcdserverpb.DeleteRangeResponse.ty (fun l => iprop(∃ c : DelRangeRespC, delRangeRespRoC l c)) ∗
    respShowAt resp etcdserverpb.TxnResponse.ty (fun l => iprop(∃ c : TxnRespC, txnRespRoC l c)))

instance respShowAt_persistent (resp : GoInterface) (T : go.GoType) (P : Loc → IProp GF) :
    Persistent (respShowAt (GF := GF) resp T P) := by
  unfold respShowAt; infer_instance

instance srvRespShow_persistent (resp : GoInterface) : Persistent (srvRespShow (GF := GF) resp) := by
  unfold srvRespShow; infer_instance

open Iris.ProofMode in
include sem in
/-- A response that is no `*T`. -/
theorem respShowAt_other (resp : GoInterface) (T : go.GoType) (P : Loc → IProp GF)
    (h : ∀ l : Loc, resp ≠ interface.mkOk (go.GoType.PointerType T) #l) : ⊢ respShowAt (GF := GF) resp T P := by
  unfold respShowAt
  iintro !> %l %e
  exact absurd e (h l)

include sem in
theorem mkOk_ptr_ne {S T : go.GoType} (h : S ≠ T) (l l' : Loc) :
    interface.mkOk (go.GoType.PointerType S) #l ≠ interface.mkOk (go.GoType.PointerType T) #l' := by
  intro e
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, go.GoType.PointerType.injEq] at e
  exact h e.1

open Iris.ProofMode in
include sem in
/-- The `*T` at `l`, nil or as `P` says. -/
theorem respShowAt_intro (T : go.GoType) (P : Loc → IProp GF) (l : Loc) [Persistent (P l)] :
    ⌜l = null⌝ ∨ P l ⊢ respShowAt (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) T P := by
  unfold respShowAt
  iintro #H !> %l' %e
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at e
  have := go.intoVal_inj e.2
  subst this
  iexact H

open Iris.ProofMode in
include sem in
/-- **No response** (an early refusal's `nil`). -/
theorem srvRespShow_nil : ⊢ srvRespShow (GF := GF) GoInterface.nil := by
  unfold srvRespShow
  isplitr
  · ipureintro; left; rfl
  isplitr
  · iapply (respShowAt_other _ _ _ (fun l e => by cases e))
  isplitr
  · iapply (respShowAt_other _ _ _ (fun l e => by cases e))
  isplitr
  · iapply (respShowAt_other _ _ _ (fun l e => by cases e))
  · iapply (respShowAt_other _ _ _ (fun l e => by cases e))

open Iris.ProofMode in
include sem in
/-- **A response of a type the log interceptor does not read.** -/
theorem srvRespShow_other (T : go.GoType) (l : Loc) (h : ¬ kvRespTy T) :
    ⊢ srvRespShow (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) := by
  unfold kvRespTy at h
  simp only [not_or] at h
  unfold srvRespShow
  isplitr
  · ipureintro; right; exact ⟨_, _, rfl⟩
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.1 l))
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.2.1 l))
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.2.2.1 l))
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) h.2.2.2 l))

open Iris.ProofMode in
include sem in
/-- **A `*RangeResponse`**: nil, or frozen. -/
theorem srvRespShow_range (l : Loc) :
    ⌜l = null⌝ ∨ (∃ c : RangeRespC, rangeRespRoC l c) ⊢
      srvRespShow (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #l) := by
  iintro #H
  unfold srvRespShow
  isplitr
  · ipureintro; right; exact ⟨_, _, rfl⟩
  isplitr
  · iapply (respShowAt_intro etcdserverpb.RangeResponse.ty (fun l => iprop(∃ c : RangeRespC, rangeRespRoC l c)) l) $$ H
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.RangeResponse.ty, etcdserverpb.PutResponse.ty]) l))
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.RangeResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) l))
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.RangeResponse.ty, etcdserverpb.TxnResponse.ty]) l))

open Iris.ProofMode in
include sem in
/-- **A `*PutResponse`**: nil, or frozen. -/
theorem srvRespShow_put (l : Loc) :
    ⌜l = null⌝ ∨ (∃ c : PutRespC, putRespRoC l c) ⊢
      srvRespShow (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.PutResponse.ty) #l) := by
  iintro #H
  unfold srvRespShow
  isplitr
  · ipureintro; right; exact ⟨_, _, rfl⟩
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.PutResponse.ty, etcdserverpb.RangeResponse.ty]) l))
  isplitr
  · iapply (respShowAt_intro etcdserverpb.PutResponse.ty (fun l => iprop(∃ c : PutRespC, putRespRoC l c)) l) $$ H
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) l))
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.PutResponse.ty, etcdserverpb.TxnResponse.ty]) l))

open Iris.ProofMode in
include sem in
/-- **A `*DeleteRangeResponse`**: nil, or frozen. -/
theorem srvRespShow_delRange (l : Loc) :
    ⌜l = null⌝ ∨ (∃ c : DelRangeRespC, delRangeRespRoC l c) ⊢
      srvRespShow (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty) #l) := by
  iintro #H
  unfold srvRespShow
  isplitr
  · ipureintro; right; exact ⟨_, _, rfl⟩
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.RangeResponse.ty]) l))
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.PutResponse.ty]) l))
  isplitr
  · iapply (respShowAt_intro etcdserverpb.DeleteRangeResponse.ty (fun l => iprop(∃ c : DelRangeRespC, delRangeRespRoC l c)) l) $$ H
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]) l))

open Iris.ProofMode in
include sem in
/-- **A `*TxnResponse`**: nil, or frozen. -/
theorem srvRespShow_txn (l : Loc) :
    ⌜l = null⌝ ∨ (∃ c : TxnRespC, txnRespRoC l c) ⊢
      srvRespShow (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #l) := by
  iintro #H
  unfold srvRespShow
  isplitr
  · ipureintro; right; exact ⟨_, _, rfl⟩
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.TxnResponse.ty, etcdserverpb.RangeResponse.ty]) l))
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.TxnResponse.ty, etcdserverpb.PutResponse.ty]) l))
  isplitr
  · iapply (respShowAt_other _ _ _ (mkOk_ptr_ne (sem := sem) (by simp [etcdserverpb.TxnResponse.ty, etcdserverpb.DeleteRangeResponse.ty]) l))
  · iapply (respShowAt_intro etcdserverpb.TxnResponse.ty (fun l => iprop(∃ c : TxnRespC, txnRespRoC l c)) l) $$ H

open Iris.ProofMode in
include sem in
/-- **A nil response pointer**, of any type (a KV handler's error answer). -/
theorem srvRespShow_null (T : go.GoType) :
    ⊢ srvRespShow (GF := GF) (interface.mkOk (go.GoType.PointerType T) #null) := by
  have h : ∀ (S : go.GoType) (P : Loc → IProp GF),
      ⊢ respShowAt (interface.mkOk (go.GoType.PointerType T) #null) S P := by
    intro S P
    unfold respShowAt
    iintro !> %l' %e
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at e
    have := go.intoVal_inj e.2
    ileft
    ipureintro; exact this.symm
  unfold srvRespShow
  isplitr
  · ipureintro; right; exact ⟨_, _, rfl⟩
  isplitr
  · iapply h
  isplitr
  · iapply h
  isplitr
  · iapply h
  · iapply h

end defs

end EtcdGrove
end Perennial

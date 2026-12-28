/-
**What etcd's request-logging interceptor reads of a request and a response** (zp3-ax-logstats,
2026-12-28): after the handler returned, `v3rpc.logUnaryRequestStats` (`interceptor.go:92-170`) type-switches on the response and,
for the four KV responses, reads it through protobuf (`proto.Size`, `GetCount`, `GetDeleted`,
`GetSucceeded`), whether or not the handler returned an error; it only checks the pointer for `nil`. For the same four methods it reads the request
(`proto.Size`, its stringer).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The response `resp` can be logged** (persistent): if it is a pointer to one of the four KV responses
(those `logUnaryRequestStats`' type switch names), it is `nil` or a frozen, well-formed message (`…RoC`:
every nested element non-nil, the unknown fields a sequence of wire records). Of another response,
nothing: the logger does not read it. -/
def respLogOk (resp : GoInterface) : IProp GF :=
  iprop((∀ w : val, ⌜resp = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.PutResponse.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ (⌜l = null⌝ ∨ ∃ c : PutRespC, putRespRoC l c)) ∗
    (∀ w : val, ⌜resp = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.RangeResponse.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ (⌜l = null⌝ ∨ ∃ c : RangeRespC, rangeRespRoC l c)) ∗
    (∀ w : val, ⌜resp = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ (⌜l = null⌝ ∨ ∃ c : DelRangeRespC, delRangeRespRoC l c)) ∗
    (∀ w : val, ⌜resp = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.TxnResponse.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ (⌜l = null⌝ ∨ ∃ c : TxnRespC, txnRespRoC l c)))

instance respLogOk_persistent (resp : GoInterface) : Persistent (respLogOk (GF := GF) resp) := by
  unfold respLogOk; infer_instance

/-- The response types `logUnaryRequestStats` reads. -/
def loggedResp (t : go.GoType) : Prop :=
  t = etcdserverpb.PutResponse.ty ∨ t = etcdserverpb.RangeResponse.ty ∨
    t = etcdserverpb.DeleteRangeResponse.ty ∨ t = etcdserverpb.TxnResponse.ty

include sem in
theorem mkOk_ptr_inj {t t' : go.GoType} {l l' : Loc}
    (h : interface.mkOk (go.GoType.PointerType t) #l = interface.mkOk (go.GoType.PointerType t') #l') :
    t = t' ∧ l = l' := by
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, go.GoType.PointerType.injEq] at h
  exact ⟨h.1, Perennial.go.IntoValInj.intoVal_inj h.2⟩

include sem in
theorem mkOk_ptr_val {t t' : go.GoType} {l : Loc} {w : val}
    (h : interface.mkOk (go.GoType.PointerType t) #l = GoInterface.ok ⟨go.GoType.PointerType t', w⟩) :
    t = t' ∧ w = #l := by
  simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, go.GoType.PointerType.injEq] at h
  exact ⟨h.1, h.2.symm⟩

/-- No response (an interceptor's early `(nil, err)`) can be logged. -/
theorem respLogOk_none : ⊢ respLogOk (GF := GF) GoInterface.nil := by
  unfold respLogOk
  isplit
  · iintro %l %h; exact absurd h (by simp [interface.mkOk])
  isplit
  · iintro %l %h; exact absurd h (by simp [interface.mkOk])
  isplit
  · iintro %l %h; exact absurd h (by simp [interface.mkOk])
  · iintro %l %h; exact absurd h (by simp [interface.mkOk])

/-- A typed `nil` response (the handler's `nil, err`) can be logged. -/
theorem respLogOk_null (t : go.GoType) :
    ⊢ respLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType t) #(null : Loc)) := by
  unfold respLogOk
  isplit
  · iintro %w %h; iexists null; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    ileft; ipureintro; rfl
  isplit
  · iintro %w %h; iexists null; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    ileft; ipureintro; rfl
  isplit
  · iintro %w %h; iexists null; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    ileft; ipureintro; rfl
  · iintro %w %h; iexists null; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    ileft; ipureintro; rfl

/-- The logger reads nothing of a response of another type. -/
theorem respLogOk_other (t : go.GoType) (l : Loc) (ht : ¬ loggedResp t) :
    ⊢ respLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType t) #l) := by
  unfold loggedResp at ht
  unfold respLogOk
  isplit
  · iintro %l %h; exact absurd (Or.inl (mkOk_ptr_val (sem := sem) h).1) ht
  isplit
  · iintro %l %h; exact absurd (Or.inr (Or.inl (mkOk_ptr_val (sem := sem) h).1)) ht
  isplit
  · iintro %l %h; exact absurd (Or.inr (Or.inr (Or.inl (mkOk_ptr_val (sem := sem) h).1))) ht
  · iintro %l %h; exact absurd (Or.inr (Or.inr (Or.inr (mkOk_ptr_val (sem := sem) h).1))) ht

/-- A frozen `PutResponse` can be logged. -/
theorem respLogOk_put (l : Loc) (c : PutRespC) :
    putRespRoC (GF := GF) l c ⊢
      respLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.PutResponse.ty) #l) := by
  iintro #H
  unfold respLogOk
  isplit
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iright; iexists c; iexact H
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.PutResponse.ty, etcdserverpb.RangeResponse.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty])
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.PutResponse.ty, etcdserverpb.TxnResponse.ty])

/-- A frozen `RangeResponse` can be logged. -/
theorem respLogOk_range (l : Loc) (c : RangeRespC) :
    rangeRespRoC (GF := GF) l c ⊢
      respLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #l) := by
  iintro #H
  unfold respLogOk
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.RangeResponse.ty, etcdserverpb.PutResponse.ty])
  isplit
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iright; iexists c; iexact H
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.RangeResponse.ty, etcdserverpb.DeleteRangeResponse.ty])
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.RangeResponse.ty, etcdserverpb.TxnResponse.ty])

/-- A frozen `DeleteRangeResponse` can be logged. -/
theorem respLogOk_delete (l : Loc) (c : DelRangeRespC) :
    delRangeRespRoC (GF := GF) l c ⊢
      respLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty) #l) := by
  iintro #H
  unfold respLogOk
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.PutResponse.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.RangeResponse.ty])
  isplit
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iright; iexists c; iexact H
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty])

/-- A frozen `TxnResponse` can be logged. -/
theorem respLogOk_txn (l : Loc) (c : TxnRespC) :
    txnRespRoC (GF := GF) l c ⊢
      respLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #l) := by
  iintro #H
  unfold respLogOk
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.TxnResponse.ty, etcdserverpb.PutResponse.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.TxnResponse.ty, etcdserverpb.RangeResponse.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.TxnResponse.ty, etcdserverpb.DeleteRangeResponse.ty])
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iright; iexists c; iexact H

/-! ### The request -/

/-- **The request `req` can be logged** (persistent): if it is a pointer to one of the four KV requests, it
is a frozen, well-formed message (`…RoC`: non-nil, every nested element non-nil, the unknown fields at every
level a sequence of wire records). Of another request, nothing: the logger does not read it. A transaction's encoded size is below
`reqSizeMax`: its stringer joins texts whose length the size bounds (`notes/axiom-review/stringer-join-size.md`).

Without it the logger panics (`nonissues/etcd-log-unary-stats-malformed-message.md`): `proto.Size` and the
stringers walk the message: `prototext` panics on malformed unknown fields, the transaction's redacting stringer on a
`nil` element of a repeated or oneof message field. gRPC's decoder makes neither. -/
def reqLogOk (req : GoInterface) : IProp GF :=
  iprop((∀ w : val, ⌜req = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.PutRequest.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ ∃ c : PutReqC, putReqRoC l c) ∗
    (∀ w : val, ⌜req = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.RangeRequest.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ ∃ c : RangeReqC, rangeReqRoC l c) ∗
    (∀ w : val, ⌜req = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ ∃ c : DelRangeReqC, delRangeReqRoC l c) ∗
    (∀ w : val, ⌜req = GoInterface.ok ⟨go.GoType.PointerType etcdserverpb.TxnRequest.ty, w⟩⌝ →
      ∃ l : Loc, ⌜w = #l⌝ ∗ ∃ c : TxnReqC, txnReqRoC l c ∗ ⌜txnReqSize c < reqSizeMax⌝))

instance reqLogOk_persistent (req : GoInterface) : Persistent (reqLogOk (GF := GF) req) := by
  unfold reqLogOk; infer_instance

/-- The request types `logUnaryRequestStats` reads. -/
def loggedReq (t : go.GoType) : Prop :=
  t = etcdserverpb.PutRequest.ty ∨
    t = etcdserverpb.RangeRequest.ty ∨
    t = etcdserverpb.DeleteRangeRequest.ty ∨
    t = etcdserverpb.TxnRequest.ty

/-- The logger reads nothing of a request of another type. -/
theorem reqLogOk_other (t : go.GoType) (l : Loc) (ht : ¬ loggedReq t) :
    ⊢ reqLogOk (GF := GF) (interface.mkOk (go.GoType.PointerType t) #l) := by
  unfold loggedReq at ht
  unfold reqLogOk
  isplit
  · iintro %l %h; exact absurd (Or.inl (mkOk_ptr_val (sem := sem) h).1) ht
  isplit
  · iintro %l %h; exact absurd (Or.inr (Or.inl (mkOk_ptr_val (sem := sem) h).1)) ht
  isplit
  · iintro %l %h; exact absurd (Or.inr (Or.inr (Or.inl (mkOk_ptr_val (sem := sem) h).1))) ht
  · iintro %l %h; exact absurd (Or.inr (Or.inr (Or.inr (mkOk_ptr_val (sem := sem) h).1))) ht

/-- A frozen `PutRequest` can be logged. -/
theorem reqLogOk_put (l : Loc) (c : PutReqC) :
    putReqRoC (GF := GF) l c ⊢
      reqLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l) := by
  iintro #H
  unfold reqLogOk
  isplit
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iexists c; iexact H
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.DeleteRangeRequest.ty])
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.PutRequest.ty, etcdserverpb.TxnRequest.ty])

/-- A frozen `RangeRequest` can be logged. -/
theorem reqLogOk_range (l : Loc) (c : RangeReqC) :
    rangeReqRoC (GF := GF) l c ⊢
      reqLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #l) := by
  iintro #H
  unfold reqLogOk
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.RangeRequest.ty, etcdserverpb.PutRequest.ty])
  isplit
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iexists c; iexact H
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty])
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.RangeRequest.ty, etcdserverpb.TxnRequest.ty])

/-- A frozen `DeleteRangeRequest` can be logged. -/
theorem reqLogOk_delete (l : Loc) (c : DelRangeReqC) :
    delRangeReqRoC (GF := GF) l c ⊢
      reqLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l) := by
  iintro #H
  unfold reqLogOk
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.PutRequest.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.RangeRequest.ty])
  isplit
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iexists c; iexact H
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.DeleteRangeRequest.ty, etcdserverpb.TxnRequest.ty])

/-- A frozen `TxnRequest` can be logged. -/
theorem reqLogOk_txn (l : Loc) (c : TxnReqC) (hs : txnReqSize c < reqSizeMax) :
    txnReqRoC (GF := GF) l c ⊢
      reqLogOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l) := by
  iintro #H
  unfold reqLogOk
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.PutRequest.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.RangeRequest.ty])
  isplit
  · iintro %l' %h
    exact absurd (mkOk_ptr_val (sem := sem) h).1 (by simp [etcdserverpb.TxnRequest.ty, etcdserverpb.DeleteRangeRequest.ty])
  · iintro %l' %h
    iexists l; isplitr; · ipureintro; exact (mkOk_ptr_val (sem := sem) h).2
    iexists c; iframe H; ipureintro; exact hs

end defs
end EtcdPb

/-- `¬ EtcdPb.loggedResp T.ty` of a concrete protobuf type `T` that is none of the four (given as `T.ty`). -/
macro "not_logged " t:ident : tactic =>
  `(tactic| (show ¬ EtcdPb.loggedResp $t
             simp [EtcdPb.loggedResp, $t:ident, etcdserverpb.PutResponse.ty, etcdserverpb.RangeResponse.ty,
               etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]))

end EtcdGrove
end Perennial

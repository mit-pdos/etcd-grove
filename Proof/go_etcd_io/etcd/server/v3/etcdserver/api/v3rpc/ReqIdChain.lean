/-
**etcd's unary chain with request ids** (etcd#21401, pr-nocrash follow-up 3): etcd's side of the chain's
contract with request ids (`InvGrpcReqId.lean`, grpc's side): the contract of etcd's own transparent
interceptor and grpc-prometheus's (`v3rpc.unaryIcOk`), of the log interceptor (`v3rpc.logIcOk`), and
what the log interceptor reads of the request (`v3rpc.logReqOk`) and the response (`v3rpc.logRespLaws`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.UnaryChain
public import Proof.google_golang_org.grpc.InvGrpcReqId

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A transparent interceptor's contract with request ids, at any response resource and
handler-context resource** (persistent; etcd's `newUnaryInterceptor`'s, grpc-prometheus's): it calls
the handler on the context it was given. -/
def v3rpc.unaryIcOk (ic : GoFunc) : IProp GF :=
  iprop(□ ∀ (Qr : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF),
    srvInterceptorOkT ic (levelTok 0) v3rpc.learnerReqOk Qr T)

instance v3rpc.unaryIcOk_persistent (ic : GoFunc) : Persistent (v3rpc.unaryIcOk (GF := GF) ic) := by
  unfold v3rpc.unaryIcOk; infer_instance

/-! ## What the log interceptor reads -/

/-- **A request's fields `requestLogFields` reads, read-only** (persistent): of a `*RangeRequest`, its
key and range end (and their bytes), revision, limit and the two flags; of a `*PutRequest`, its key;
of a `*DeleteRangeRequest`, its key and range end; of a `*TxnRequest`, its three op lists (their
lengths); the pointer not nil. -/
def v3rpc.logReqOk (req : GoInterface) : IProp GF :=
  iprop(□ (⌜req = GoInterface.nil ∨ ∃ (t : go.GoType) (l : Loc), req = interface.mkOk t #l⌝ ∗
    (∀ r : Loc, ⌜req = interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #r⌝ →
      ∃ (k e : GoSlice) (bk be : List w8) (rev lim : w64) (co ko : Bool), ⌜r ≠ null⌝ ∗
        structFieldRef etcdserverpb.RangeRequest go!"Key" r ↦□ k ∗ k ↦*□ bk ∗
        structFieldRef etcdserverpb.RangeRequest go!"RangeEnd" r ↦□ e ∗ e ↦*□ be ∗
        structFieldRef etcdserverpb.RangeRequest go!"Revision" r ↦□ rev ∗
        structFieldRef etcdserverpb.RangeRequest go!"Limit" r ↦□ lim ∗
        structFieldRef etcdserverpb.RangeRequest go!"CountOnly" r ↦□ co ∗
        structFieldRef etcdserverpb.RangeRequest go!"KeysOnly" r ↦□ ko) ∗
    (∀ r : Loc, ⌜req = interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #r⌝ →
      ∃ (k : GoSlice) (bk : List w8), ⌜r ≠ null⌝ ∗
        structFieldRef etcdserverpb.PutRequest go!"Key" r ↦□ k ∗ k ↦*□ bk) ∗
    (∀ r : Loc, ⌜req = interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #r⌝ →
      ∃ (k e : GoSlice) (bk be : List w8), ⌜r ≠ null⌝ ∗
        structFieldRef etcdserverpb.DeleteRangeRequest go!"Key" r ↦□ k ∗ k ↦*□ bk ∗
        structFieldRef etcdserverpb.DeleteRangeRequest go!"RangeEnd" r ↦□ e ∗ e ↦*□ be) ∗
    (∀ r : Loc, ⌜req = interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #r⌝ →
      ∃ (c s f : GoSlice), ⌜r ≠ null⌝ ∗
        structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ c ∗
        structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ s ∗
        structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ f)))

instance v3rpc.logReqOk_persistent (req : GoInterface) : Persistent (v3rpc.logReqOk (GF := GF) req) := by
  unfold v3rpc.logReqOk; infer_instance

/-- **What `logUnaryResponseStats` may do with a response it holds `Qr resp` of** (persistent laws):
the response `nil` or a pointer, `proto.Size(resp)` (as a `proto.Message`), and the getters it calls on a `*RangeResponse`
(`GetCount`) and a `*DeleteRangeResponse` (`GetDeleted`), each giving `Qr resp` back. -/
def v3rpc.logRespLaws (Qr : GoInterface → IProp GF) : IProp GF :=
  iprop((□ ∀ resp : GoInterface, Qr resp -∗
      ⌜resp = GoInterface.nil ∨ ∃ (t : go.GoType) (l : Loc), resp = interface.mkOk t #l⌝) ∗
    (□ ∀ (t : go.GoType) (l : Loc) (Φ : val → IProp GF), Qr (interface.mkOk t #l) -∗
      ▷ (∀ n : w64, Qr (interface.mkOk t #l) -∗ Φ #n) -∗
      WP (App (Val (@! google_golang_org.protobuf.proto.Size)) (Val #(interface.mkOk t #l : GoInterface)))
        {{ Φ }}) ∗
    (□ ∀ (r : Loc) (Φ : val → IProp GF),
      Qr (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #r) -∗
      ▷ (∀ n : w64, Qr (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #r) -∗
        Φ #n) -∗
      WP (App (Val (r @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"GetCount"))
        (Val #())) {{ Φ }}) ∗
    (□ ∀ (r : Loc) (Φ : val → IProp GF),
      Qr (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty) #r) -∗
      ▷ (∀ n : w64, Qr (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty) #r) -∗
        Φ #n) -∗
      WP (App (Val (r @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"GetDeleted"))
        (Val #())) {{ Φ }}))

instance v3rpc.logRespLaws_persistent (Qr : GoInterface → IProp GF) :
    Persistent (v3rpc.logRespLaws (GF := GF) Qr) := by
  unfold v3rpc.logRespLaws; infer_instance

/-- **The log interceptor's contract** (persistent; `newLogUnaryInterceptor(s)`'s, `ρ` the server's
request names): the chain's contract with request ids, with the reader slot of `s.lgMu`, for every
request resource whose logged fields are read-only and every response resource with the laws. -/
def v3rpc.logIcOk (ic : GoFunc) (s : Loc) (ρ : ReqNames) : IProp GF :=
  iprop(□ ∀ (Q Qr : GoInterface → IProp GF),
    (□ ∀ (req : GoInterface), Q req -∗ v3rpc.logReqOk req) -∗ v3rpc.logRespLaws Qr -∗
      srvInterceptorOkT ic (srvLgReader s) Q Qr (reqIdTok ρ))

instance v3rpc.logIcOk_persistent (ic : GoFunc) (s : Loc) (ρ : ReqNames) :
    Persistent (v3rpc.logIcOk (GF := GF) ic s ρ) := by
  unfold v3rpc.logIcOk; infer_instance

/-- **What etcd's chain reads of a request** (persistent): the learner check's (`learnerReqOk`) and
the log interceptor's (`logReqOk`). -/
def v3rpc.etcdReqOk (req : GoInterface) : IProp GF :=
  iprop(v3rpc.learnerReqOk req ∗ v3rpc.logReqOk req)

instance v3rpc.etcdReqOk_persistent (req : GoInterface) : Persistent (v3rpc.etcdReqOk (GF := GF) req) := by
  unfold v3rpc.etcdReqOk v3rpc.learnerReqOk; infer_instance

/-- **A pointer request of a type neither check reads** has what the chain reads. -/
theorem v3rpc.etcdReqOk_ptr (T : go.GoType) (l : Loc)
    (h1 : T ≠ etcdserverpb.RangeRequest.ty) (h2 : T ≠ etcdserverpb.PutRequest.ty)
    (h3 : T ≠ etcdserverpb.DeleteRangeRequest.ty) (h4 : T ≠ etcdserverpb.TxnRequest.ty) :
    ⊢ v3rpc.etcdReqOk (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) := by
  unfold v3rpc.etcdReqOk v3rpc.learnerReqOk v3rpc.logReqOk
  have hinj : ∀ (U : go.GoType) (r : Loc),
      (interface.mkOk (go.GoType.PointerType T) #l : GoInterface) =
        interface.mkOk (go.GoType.PointerType U) #r → T = U := by
    intro U r h
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq,
      go.GoType.PointerType.injEq] at h
    exact h.1
  isplitr
  · isplitr
    · ipureintro; right; exact ⟨_, l, rfl⟩
    iintro %r %Hr
    exact absurd (hinj _ _ Hr) h1
  iintro !>
  isplitr
  · ipureintro; right; exact ⟨_, l, rfl⟩
  isplitr
  · iintro %r %Hr; exact absurd (hinj _ _ Hr) h1
  isplitr
  · iintro %r %Hr; exact absurd (hinj _ _ Hr) h2
  isplitr
  · iintro %r %Hr; exact absurd (hinj _ _ Hr) h3
  · iintro %r %Hr; exact absurd (hinj _ _ Hr) h4

end defs

end EtcdGrove
end Perennial

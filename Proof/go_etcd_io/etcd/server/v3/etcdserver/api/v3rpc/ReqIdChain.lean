/-
**etcd's unary chain with request ids** (etcd#21401, pr-nocrash follow-up 3). Since the PR, etcd's log
interceptor (`newLogUnaryInterceptor`, the first of etcd's chain) draws a request id
(`s.RequestID()`, the id generator's `Next`), stores it in a child of the run's context
(`requestid.NewContext(ctx, id)`, `context.WithValue` at `requestIDKey{}`) and calls the rest of the
chain, and so the handler, on that child; and, after the handler, it reads the request
(`requestLogFields`) and the response (`logUnaryResponseStats`: `proto.Size`, getters). So the chain's
contract (`srvInterceptorOk`, `InvGrpcBase.lean`: "calls `h` on the same context") no longer fits it.

**The handler's context** (`grpcRunCtxW`, persistent): `grpcRunCtx`'s facts but at the request-id
key's type: grpc's runtime and the chain store nothing under etcd's other keys, and the child answers
`requestIDKey{}` with its id. A run's context has them (`grpcRunCtxW_of_runCtx`), and so does a
request-id child of a context that has them (`grpcRunCtxW_child`).

**The chain's contract with request ids** (`srvInterceptorOkT ic R Q Qr T`): as `srvInterceptorOk`,
but the interceptor is given the handler-context resource `T ci` with the context, and calls the
handler on some context `ci'` (with the same incoming metadata) with `T ci'`; and the handler's call
lends it `Qr resp`, what it may read of the response, which it gives back. For etcd, `T` is the
request id's token (`reqIdTok`, `InvProposer.lean`: the context's id and, if not `0`, what `Next`
returned for it); a transparent interceptor passes `T` along (`srvInterceptorOkT_of_ok`).

**What the log interceptor reads** (`v3rpc.logReqOk`, `v3rpc.logRespLaws`): of the request, the fields
`requestLogFields` reads, read-only (a decoded request is: `Req.recv`); of the response, what
`proto.Size` and the two getters need (`logRespLaws Qr`: laws over the response's resource `Qr`, which
each method's response discharges).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.UnaryChain
public import Proof.context.ReqIdChild
public import Proof.net.http.NetCtx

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
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- The Go name of the request id key's type (`requestid.requestIDKey`). -/
def reqIdKeyName : GoString := go!"go.etcd.io/etcd/server/v3/etcdserver/requestid.requestIDKey"

theorem requestIdKeyOk_ty :
    requestIdKeyOk.ty = go.GoType.Named reqIdKeyName [] := by
  unfold requestIdKeyOk go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey.ty reqIdKeyName; rfl

/-- **A handler's context** (persistent; see the file header): `grpcRunCtx`'s facts, its `nil` at
etcd's keys but at the request id's key type. -/
def grpcRunCtxW (ci : GoInterfaceOk) : IProp GF :=
  iprop((□ ∀ (n : GoString) (x : val) (Φ : val → IProp GF), ⌜etcdPkgPrefix <+: n ∧ n ≠ reqIdKeyName⌝ →
    ▷ Φ #GoInterface.nil -∗
    WP (App (Val #(methods ci.ty go!"Value" ci.v))
      (Val #(interface.mkOk (go.GoType.Named n []) x : GoInterface))) {{ Φ }}) ∗
    trace.spanCtxOk ci ∗ context.libCtxOk ci ∗ http.netCtxOk ci ∗ v3rpc.ctxCauseOk ci)

instance grpcRunCtxW_persistent (ci : GoInterfaceOk) : Persistent (grpcRunCtxW (GF := GF) ci) := by
  unfold grpcRunCtxW; infer_instance

/-- A run's context is a handler's. -/
theorem grpcRunCtxW_of_runCtx (ci : GoInterfaceOk) : grpcRunCtx (GF := GF) ci ⊢ grpcRunCtxW ci := by
  iintro #H
  iunfold grpcRunCtx at H
  icases H with ⟨#He, #Hs, #Hl, #Hn, #Hc⟩
  iunfold grpcRunCtxW
  iframe #
  iintro !> %n %x %Φ %hn HΦ
  iapply He $$ %n %x %Φ %hn.1 HΦ

/-- **A request-id child's `Value` at a key of another type is its parent's.** -/
theorem context.valueAt_reqIdChild (parent c' : GoInterfaceOk) (x : w64)
    (vs : GMap GoInterface GoInterface) (k : GoInterface) (R : GoInterface → Prop)
    (hk : ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ requestIdKeyOk.ty) :
    context.reqIdChild (GF := GF) parent c' x vs ⊢ context.valueAt parent k R -∗
      context.valueAt c' k R := by
  iintro #Hch #Hp
  iunfold context.reqIdChild at Hch
  icases Hch with ⟨-, -, -, #Hw⟩
  iapply context.valueAt_of_valueWand parent c' requestIdKeyOk _ k R hk $$ Hw Hp

/-- **A request-id child's `Value` at a key of another type is its parent's** (the triple form). -/
theorem context.tripleValue_reqIdChild (parent c' : GoInterfaceOk) (x : w64)
    (vs : GMap GoInterface GoInterface) (k : GoInterface) (R : GoInterface → Prop)
    (hk : ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ requestIdKeyOk.ty) :
    context.reqIdChild (GF := GF) parent c' x vs ⊢
      ({{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
        {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
      {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
        {{ (w : GoInterface), RET #w; ⌜R w⌝ }} := by
  iintro #Hch #Ht
  iunfold context.reqIdChild at Hch
  icases Hch with ⟨-, -, -, #Hw⟩
  have hne : k ≠ GoInterface.ok requestIdKeyOk := fun h => hk _ h rfl
  iapply Hw $$ %k %R [] [] []
  · ipureintro; right; exact hk
  · ipureintro; intro h; exact absurd h hne
  · iintro -
    iexact Ht

/-- **A request-id child's request id.** -/
theorem context.reqIdIs_reqIdChild (parent c' : GoInterfaceOk) (x : w64)
    (vs : GMap GoInterface GoInterface) :
    context.reqIdChild (GF := GF) parent c' x vs ⊢ context.reqIdIs c' x := by
  iintro #Hch
  iunfold context.reqIdChild at Hch
  icases Hch with ⟨-, -, -, #Hw⟩
  unfold context.reqIdIs context.valueAt
  imodintro
  iintro %Φ HΦ
  iapply Hw $$ %requestIdKeyAny %(fun v => reqIdOf v x) [] [] [] [] [HΦ]
  · ipureintro; left; rfl
  · ipureintro; intro _; right; rfl
  · iintro %Hne
    exact absurd rfl Hne
  · itrivial
  · inext; iexact HΦ

/-- **A request-id child of a handler's context is a handler's context.** -/
theorem grpcRunCtxW_child (parent c' : GoInterfaceOk) (x : w64) (vs : GMap GoInterface GoInterface) :
    context.reqIdChild (GF := GF) parent c' x vs ⊢ grpcRunCtxW parent -∗ grpcRunCtxW c' := by
  iintro #Hch #Hg
  ihave #Hch' := Hch
  iunfold context.reqIdChild at Hch'
  icases Hch' with ⟨#Hmd, -, #Hcause, #Hw⟩
  iunfold grpcRunCtxW at Hg
  icases Hg with ⟨#He, #Hs, #Hl, #Hn, #Hc⟩
  iunfold grpcRunCtxW
  isplitl []
  · iintro !> %n %y %Φ %hn HΦ
    have hk : ∀ k' : GoInterfaceOk,
        (interface.mkOk (go.GoType.Named n []) y : GoInterface) = GoInterface.ok k' →
          k'.ty ≠ requestIdKeyOk.ty := by
      intro k' h
      simp only [interface.mkOk, GoInterface.ok.injEq] at h
      subst h
      rw [requestIdKeyOk_ty]
      intro h; simp only [go.GoType.Named.injEq] at h; exact hn.2 h.1
    ihave #Hp : context.valueAt (GF := GF) parent
        (interface.mkOk (go.GoType.Named n []) y) (· = GoInterface.nil) $$ []
    · unfold context.valueAt
      iintro !> %Ψ HΨ
      iapply He $$ %n %y %Ψ %hn
      inext
      iapply HΨ; ipureintro; rfl
    ihave #Hc' := context.valueAt_reqIdChild parent c' x vs _ _ hk $$ Hch Hp
    iunfold context.valueAt at Hc'
    iapply Hc'
    inext
    iintro %v %Hv
    subst Hv
    iexact HΦ
  isplitl []
  · unfold trace.spanCtxOk
    icases Hs with ⟨%R, #HR, #Ht⟩
    iexists R
    iframe HR
    iapply context.tripleValue_reqIdChild parent c' x vs _ _ ?_ $$ Hch Ht
    intro k' h
    simp only [trace.spanKeyVal, interface.mkOk, GoInterface.ok.injEq] at h
    subst h
    rw [requestIdKeyOk_ty]
    simp [go_opentelemetry_io.otel.trace.traceContextKeyType.ty, reqIdKeyName]
  isplitl []
  · iapply (context.libCtxOk_of_valueWand (GF := GF) parent c' requestIdKeyOk _
      (by context_libKeys_ne [requestIdKeyOk, go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey.ty])) $$ Hw Hmd Hl
  isplitl []
  · unfold http.netCtxOk
    icases Hn with ⟨#Hn1, #Hn2, #Hn3⟩
    isplitl []
    · iapply context.valueAt_reqIdChild parent c' x vs _ _ ?_ $$ Hch Hn1
      intro k' h
      unfold httptrace.clientEventKeyAny at h
      simp only [interface.mkOk, GoInterface.ok.injEq] at h
      subst h
      rw [requestIdKeyOk_ty]
      simp [_root_.Perennial.net.http.httptrace.clientEventContextKey.ty, reqIdKeyName]
    isplitl []
    · iapply context.valueAt_reqIdChild parent c' x vs _ _ ?_ $$ Hch Hn2
      intro k' h
      unfold nettrace.traceKeyAny at h
      simp only [interface.mkOk, GoInterface.ok.injEq] at h
      subst h
      rw [requestIdKeyOk_ty]
      simp [_root_.Perennial.internal.nettrace.TraceKey.ty, reqIdKeyName]
    · iapply context.valueAt_reqIdChild parent c' x vs _ _ ?_ $$ Hch Hn3
      intro k' h
      unfold nettrace.lookupIPAltResolverKeyAny at h
      simp only [interface.mkOk, GoInterface.ok.injEq] at h
      subst h
      rw [requestIdKeyOk_ty]
      simp [_root_.Perennial.internal.nettrace.LookupIPAltResolverKey.ty, reqIdKeyName]
  · iapply Hcause $$ Hc

/-! ## The chain's contract with request ids -/

/-- **The interceptor `ic` with its per-run resource `R`, for requests with `Q`, responses read with
`Qr`, and the handler-context resource `T`** (persistent; see the file header): called with `R`, a
handler's context `ci` with `T ci`, an `info` and a request with `Q`, it either calls `h` once on
some handler's context `ci'` (`ci`'s incoming metadata) with `T ci'` and the same request, and
returns its result, borrowing what `Qr` gives of the response, or returns `(nil, err)` without
calling `h`; either way `R` comes back. -/
def srvInterceptorOkT (ic : GoFunc) (R : IProp GF) (Q Qr : GoInterface → IProp GF)
    (T : GoInterfaceOk → IProp GF) : IProp GF :=
  iprop(□ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (req : GoInterface)
      (info : Loc) (h : GoFunc) (Ψ : val → IProp GF),
    R -∗ context.isContext ci cd -∗ grpcRunCtxW ci -∗ T ci -∗ srvInfoIs info -∗ □ Q req -∗
    ((∀ (ci' : GoInterfaceOk) (cd' : context.ContextDesc (IProp GF)),
        R -∗ context.isContext ci' cd' -∗ grpcRunCtxW ci' -∗ T ci' -∗
        (□ ∀ md, metadata.ctxInMD ci md -∗ metadata.ctxInMD ci' md) -∗
        WP (srvHandlerCall h #(GoInterface.ok ci') #req)
        {{ v, ∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
          go_etcd_io.etcd.cache.v3.srvErrOk err ∗ R ∗ Qr resp ∗ ((R ∗ Qr resp) -∗ Ψ v) }}) ∧
      (R -∗ ∀ err : GoInterface,
        notHandlerErr err -∗
        go_etcd_io.etcd.cache.v3.srvErrOk err -∗ Ψ (PairV #GoInterface.nil #err))) -∗
    WP (srvInterceptorCall ic #(GoInterface.ok ci) #req #info h) {{ Ψ }})

instance srvInterceptorOkT_persistent (ic : GoFunc) (R : IProp GF) (Q Qr : GoInterface → IProp GF)
    (T : GoInterfaceOk → IProp GF) : Persistent (srvInterceptorOkT ic R Q Qr T) := by
  unfold srvInterceptorOkT; infer_instance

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
    (□ ∀ (resp : GoInterface) (Φ : val → IProp GF), Qr resp -∗ ▷ (∀ n : w64, Qr resp -∗ Φ #n) -∗
      WP (App (Val (@! google_golang_org.protobuf.proto.Size)) (Val #resp)) {{ Φ }}) ∗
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

end defs

end EtcdGrove
end Perennial

/-
**grpc's unary chain with request ids** (etcd#21401, pr-nocrash follow-up 3). Since the PR, etcd's log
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

public import Proof.google_golang_org.grpc.InvGrpcBase
public import Proof.context.ReqIdChild
public import Proof.net.http.NetCtx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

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

/-- A handler's context's library values are well formed. -/
theorem libCtxOk_of_runCtxW (ci : GoInterfaceOk) : grpcRunCtxW (GF := GF) ci ⊢ context.libCtxOk ci := by
  iintro #H
  iunfold grpcRunCtxW at H
  icases H with ⟨-, -, #H, -, -⟩
  iexact H

/-- A handler's context's network values are well formed. -/
theorem netCtxOk_of_runCtxW (ci : GoInterfaceOk) : grpcRunCtxW (GF := GF) ci ⊢ http.netCtxOk ci := by
  iintro #H
  iunfold grpcRunCtxW at H
  icases H with ⟨-, -, -, #H, -⟩
  iexact H

/-- A handler's context's cause is well formed. -/
theorem ctxCauseOk_of_runCtxW (ci : GoInterfaceOk) : grpcRunCtxW (GF := GF) ci ⊢ v3rpc.ctxCauseOk ci := by
  iintro #H
  iunfold grpcRunCtxW at H
  icases H with ⟨-, -, -, -, #H⟩
  iexact H

/-- A handler's context's span is a span. -/
theorem spanCtxOk_of_runCtxW (ci : GoInterfaceOk) : grpcRunCtxW (GF := GF) ci ⊢ trace.spanCtxOk ci := by
  iintro #H
  iunfold grpcRunCtxW at H
  icases H with ⟨-, #H, -, -, -⟩
  iexact H

/-- A handler's context answers `nil` at `traceutil.StartTimeKey{}` (an etcd-named key, not the
request id's). -/
theorem startTimeOk_of_grpcRunCtxW (ci : GoInterfaceOk) :
    grpcRunCtxW (GF := GF) ci ⊢ context.startTimeOk ci := by
  iintro #Hg
  unfold context.startTimeOk
  imodintro
  iintro %Φ HΦ
  iunfold grpcRunCtxW at Hg
  icases Hg with ⟨#Hg, -⟩
  have hk : startTimeKeyAny = interface.mkOk
      (go.GoType.Named go!"go.etcd.io/etcd/pkg/v3/traceutil.StartTimeKey" [])
      #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey) := by
    unfold startTimeKeyAny go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty; rfl
  rw [hk]
  iapply Hg
  · ipureintro; unfold etcdPkgPrefix reqIdKeyName; decide
  inext
  iapply HΦ
  ipureintro; left; rfl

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

/-- **Each interceptor of `ics` meets the chain's contract with request ids**, with its resource in
`Rs`, for requests with `Q`, responses read with `Qr`, at `T` (persistent). -/
def srvInterceptorsOkT (Q Qr : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF) :
    List GoFunc → List (IProp GF) → IProp GF
  | [], [] => iprop(True)
  | ic :: ics, R :: Rs => iprop(srvInterceptorOkT ic R Q Qr T ∗ srvInterceptorsOkT Q Qr T ics Rs)
  | _, _ => iprop(⌜False⌝)

instance srvInterceptorsOkT_persistent (Q Qr : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) : Persistent (srvInterceptorsOkT Q Qr T ics Rs) := by
  induction ics generalizing Rs with
  | nil => cases Rs <;> (unfold srvInterceptorsOkT; infer_instance)
  | cons ic ics ih =>
    cases Rs with
    | nil => unfold srvInterceptorsOkT; infer_instance
    | cons R Rs => unfold srvInterceptorsOkT; have := ih Rs; infer_instance

/-- **The handler's continuation of a chain with request ids** (at the run's context `ci`, the chain's
resources `Rs`): the handler, called on any handler's context `ci'` with `ci`'s incoming metadata and
`T ci'`, with the resources lent, returns a result whose response the chain may read (`Qr`); or the
chain returns an error early. -/
def srvChainKT (Rs : List (IProp GF)) (Qr : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF)
    (ci : GoInterfaceOk) (h : GoFunc) (req : GoInterface) (Ψ : val → IProp GF) : IProp GF :=
  iprop((∀ (ci' : GoInterfaceOk) (cd' : context.ContextDesc (IProp GF)),
      ([∗list] R ∈ Rs, R) -∗ context.isContext ci' cd' -∗ grpcRunCtxW ci' -∗ T ci' -∗
      (□ ∀ md, metadata.ctxInMD ci md -∗ metadata.ctxInMD ci' md) -∗
      WP (srvHandlerCall h #(GoInterface.ok ci') #req)
        {{ v, ∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
          ([∗list] R ∈ Rs, R) ∗ Qr resp ∗ ((([∗list] R ∈ Rs, R) ∗ Qr resp) -∗ Ψ v) }}) ∧
    (([∗list] R ∈ Rs, R) -∗ ∀ err : GoInterface,
      notHandlerErr err -∗ go_etcd_io.etcd.cache.v3.srvErrOk err -∗ Ψ (PairV #GoInterface.nil #err)))

/-- **A chain with request ids runs the handler or fails** (`srvChainWP`, as `srvChainWP_of_ok`), at
any chain resource `R`. -/
theorem srvChainWP_of_okT (R : IProp GF) (Q Qr : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (req : GoInterface) (info : Loc) (h : GoFunc)
    (Ψ : val → IProp GF) :
    srvInterceptorsOkT Q Qr T ics Rs ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗
      grpcRunCtxW ci ∗ T ci ∗ srvInfoIs info ∗ □ Q req ∗ □ Qr GoInterface.nil ∗
      srvChainKT Rs Qr T ci h req Ψ ⊢
    srvChainWP R #info ics h #(GoInterface.ok ci) #req Ψ := by
  induction ics generalizing Rs Ψ ci cd with
  | nil =>
    cases Rs with
    | cons R0 Rs =>
      rw [show srvInterceptorsOkT (GF := GF) Q Qr T [] (R0 :: Rs) = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | nil =>
      iintro ⟨-, HRs, #Hctx, #Hrc, HT, -, -, -, H⟩
      unfold srvChainWP
      iintro HR
      iunfold srvChainKT at H
      icases H with ⟨H, -⟩
      ispecialize H $$ %ci %cd HRs Hctx Hrc HT []
      · iintro !> %md Hmd; iexact Hmd
      iapply wp_wand_r
      isplitl [H]
      · iexact H
      iintro %v ⟨%resp, %err, -, -, HRs, HQr, HΨ⟩
      iframe HR
      iapply HΨ
      iframe
  | cons ic ics ih =>
    cases Rs with
    | nil =>
      rw [show srvInterceptorsOkT (GF := GF) Q Qr T (ic :: ics) [] = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | cons R0 Rs =>
      rw [show srvInterceptorsOkT (GF := GF) Q Qr T (ic :: ics) (R0 :: Rs) =
        iprop(srvInterceptorOkT ic R0 Q Qr T ∗ srvInterceptorsOkT Q Qr T ics Rs) from rfl]
      iintro ⟨⟨#Hic, #Hoks⟩, HRs, #Hctx, #Hrc, HT, #Hinfo, #HQ, #HQn, H⟩
      ihave ⟨HR0, HRs⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0)
        (xs := Rs)).1 $$ HRs
      unfold srvChainWP
      iintro %h' #Hh' HR
      iunfold srvInterceptorOkT at Hic
      iapply Hic $$ HR0 Hctx Hrc HT Hinfo HQ
      iunfold srvChainKT at H
      isplit
      · iintro %ci' %cd' HR0' #Hctx' #Hrc' HT' #Hmd'
        iapply wp_wand_r
        isplitl [H HRs HR0' HR HT']
        · iapply Hh' $$ %_ %_ %(fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ R0 ∗ Qr resp ∗ ((R0 ∗ Qr resp) -∗ Ψ v)))
            [H HRs HR0' HT'] HR
          iapply (ih (Rs := Rs) (ci := ci') (cd := cd') (Ψ := fun v => iprop(∃ resp err : GoInterface,
            ⌜v = PairV #resp #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ R0 ∗ Qr resp ∗
              ((R0 ∗ Qr resp) -∗ Ψ v))))
          iframe #
          iframe HRs HT'
          iunfold srvChainKT
          isplit
          · icases H with ⟨H, -⟩
            iintro %ci'' %cd'' HRs' #Hctx'' #Hrc'' HT'' #Hmd''
            ihave HRR := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0)
              (xs := Rs)).2 $$ [HR0' HRs']
            · iframe
            ispecialize H $$ %ci'' %cd'' HRR Hctx'' Hrc'' HT'' []
            · iintro !> %md Hmd
              iapply Hmd''; iapply Hmd'; iexact Hmd
            iapply (wp_mono (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
              go_etcd_io.etcd.cache.v3.srvErrOk err ∗ ([∗list] R ∈ R0 :: Rs, R) ∗ Qr resp ∗
              ((([∗list] R ∈ R0 :: Rs, R) ∗ Qr resp) -∗ Ψ v)))) $$ H
            iintro %v ⟨%resp, %err, %Hv, #Hse, HRR, HQr, HΨ⟩
            ihave ⟨HR2, HRs2⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0)
              (xs := Rs)).1 $$ HRR
            iexists resp, err
            isplitr
            · ipureintro; exact Hv
            iframe Hse
            iframe HRs2 HQr
            iintro ⟨HRs3, HQr3⟩
            iexists resp, err
            isplitr
            · ipureintro; exact Hv
            iframe Hse
            iframe HR2 HQr3
            iintro ⟨HR3, HQr4⟩
            iapply HΨ
            iframe HQr4
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0) (xs := Rs)).2
            iframe
          · icases H with ⟨-, H⟩
            iintro HRs' %err #Herr #Hse
            iexists GoInterface.nil, err
            isplitr
            · ipureintro; rfl
            iframe Hse
            iframe HR0' HQn
            iintro ⟨HR3, -⟩
            iapply H $$ [HR3 HRs'] %err Herr Hse
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0) (xs := Rs)).2
            iframe
        iintro %v ⟨HR, %resp, %err, %Hv, #Hse, HR0, HQr, HΨ⟩
        iexists resp, err
        isplitr
        · ipureintro; exact Hv
        iframe Hse
        iframe HR0 HQr
        iintro HR0Q
        iframe HR
        iapply HΨ $$ HR0Q
      · icases H with ⟨-, H⟩
        iintro HR0' %err #Herr #Hse
        iframe HR
        iapply H $$ [HR0' HRs] %err Herr Hse
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0) (xs := Rs)).2
        iframe

/-- **The contract with request ids, for fewer requests** (`Q'` implies `Q`). -/
theorem srvInterceptorOkT_mono (ic : GoFunc) (R : IProp GF) (Q Q' Qr : GoInterface → IProp GF)
    (T : GoInterfaceOk → IProp GF) :
    srvInterceptorOkT (GF := GF) ic R Q Qr T ⊢ (□ ∀ req, Q' req -∗ Q req) -∗
      srvInterceptorOkT ic R Q' Qr T := by
  iintro #H #HQ
  unfold srvInterceptorOkT
  iintro !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc HT #Hinfo #HQ' Hk
  ihave #HQr := HQ $$ HQ'
  iapply H $$ HR Hctx Hrc HT Hinfo HQr Hk

end defs

end EtcdGrove
end Perennial

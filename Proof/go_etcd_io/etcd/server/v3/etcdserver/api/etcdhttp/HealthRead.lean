/-
**What the health checks' reads take and give** (#102 item 9, 2026-12-22; `etcdhttp/health.go`: `readCheck`, the
`serializable_read` and `linearizable_read` checks of `/livez` and `/readyz`, and `checkAPI`, `/health`'s). Both call
`srv.Range(srv.AuthStore().WithRoot(ctx), &pb.RangeRequest{KeysOnly: true, Limit: 1, Serializable: serializable})`,
in a deployment with auth on or off.

* `healthReadSrv`: the server's facts, all persistent, so that a check runs any number of times; what a started
  member holds gives them (`healthReadSrv_of_member`).
* `healthCtx`: the request's context; `r.Context()` of a request net/http's server handed the handler is one
  (`healthCtx_of_srvReq`).
* `healthReadOk`: what a successful check learned (persistent).
* `healthReqIs_alloc`: the request, as `Range` reads it (`healthOp`); mvcc answers it from its index alone
  (`healthOp_fromIndex`), so with auth off a serializable one cannot fail (`healthRead_err`).
* `healthReadErr`: a failed read's error. With auth on, any read may be refused, even as root: the token `WithRoot`
  assigns may be gone when `Range` looks it up, or the auth revision may have moved.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOffWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqRd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Attach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadIndexOnly
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RootAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactEnv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.client.v3.ReqFrozen
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.context.LibKeysChain
public import Proof.go_opentelemetry_io.otel.trace.SpanCtxLaws
public import Proof.net.http.ReqContextInterimCore

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The read the health checks make**: at most one key of the empty key, without its value, at the current
revision. -/
def etcdhttp.healthOp (serializable : Bool) : OpFull :=
  txn.rangeOpOf [] [] (W64 0) (W64 1) (W32 0) (W32 0) serializable true false (W64 0) (W64 0) (W64 0) (W64 0)

@[simp] theorem etcdhttp.healthOp_serializable (b : Bool) :
    (etcdhttp.healthOp b).base.serializable = b := rfl

theorem etcdhttp.healthOp_fromIndex (b : Bool) : rangeFromIndex (etcdhttp.healthOp b) := by
  refine ⟨?_, Or.inr ?_⟩
  · show sint.Z (W64 0) ≤ 0
    word
  · simp [txn.fastKeysOnly, etcdhttp.healthOp, txn.rangeOpOf]

theorem etcdhttp.healthOp_sortTarget (b : Bool) : txn.validSortTarget (etcdhttp.healthOp b) := by
  unfold txn.validSortTarget; simp [etcdhttp.healthOp, txn.rangeOpOf]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **The server `s`, as the health checks' reads use it** (persistent): the request and read views every started
member has, in a deployment with no client-certificate auth, its auth store the real one; if the deployment may enable
auth, also what `WithRoot` needs of that store to issue the internal root token (`srvRootAuthAt`).
`fl` says whether a serializable check may fail, for another reason than its context: it may with auth on (the read may
be refused), and on a server that may be stopped, which a check then cannot attach to (`EtcdServer.Attach`:
`ErrStopped`). The member chooses it when it installs its health endpoints: at `fl = false` each request comes with the
evidence that its server never stops (`healthCall`); a member that keeps its right to stop it takes `fl = true`, and its
endpoints may answer `503`. -/
def etcdhttp.healthReadSrv (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) : IProp GF :=
  iprop(isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
    (∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl) ∗
    □ (⌜ρ.kv.au = true⌝ → srvRootAuthAt s E.authMode) ∗
    ⌜ρ.kv.au = true → fl = true⌝ ∗ srvCtxBuilt s)

instance etcdhttp.healthReadSrv_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) :
    Persistent (etcdhttp.healthReadSrv (GF := GF) s E ρ γr fl) := by
  unfold etcdhttp.healthReadSrv; infer_instance

/-- **What one health check's read uses** (given back): what it attaches with (`srvAttachRes`, of a member of kind `nv`: one that never stops at `fl = false`, any at
`fl = true`), and a read call's other resources (`srvRdCall`'s, but for the store's reader,
which attaching gives it): a reader slot of `s.lgMu` and one of the read loop's lock, the committed index `c` it knows, and
the auth store's reader resource. -/
def etcdhttp.healthCall (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (fl : Bool)
    (γg : GoNames) (nv : Bool) : IProp GF :=
  iprop((⌜fl = false → nv = true⌝ ∗ srvAttachRes s γg E.γ E.γlv nv) ∗
    srvLgReader s ∗ committedAtLeast γr c ∗ srvReadReader s γr ∗ E.RD)

/-- **A context the health checks can read with** (persistent): a context whose values at the keys of the libraries
below `Range` are well formed (its span included, `trace.spanCtxOk`), and which carries no trace. A child of it is one (`healthCtx_from`). -/
def etcdhttp.healthCtx (ctx : GoInterfaceOk) : IProp GF :=
  iprop((∃ cd : context.ContextDesc (IProp GF), context.isContext ctx cd) ∗ context.libCtxOk ctx ∗
    trace.spanCtxOk ctx ∗
    _root_.Perennial.context.ctxValue ctx traceutil.traceKeyVal (· = GoInterface.nil))

instance etcdhttp.healthCtx_persistent (ctx : GoInterfaceOk) :
    Persistent (etcdhttp.healthCtx (GF := GF) ctx) := by
  unfold etcdhttp.healthCtx; infer_instance

/-- **What a successful health read learned** (persistent): the store was at a log `log` (`log.length - 1` its
revision), which extends every log `F` known of it before the call. If the read was linearizable, `log` was read
after the read index: this member has applied the log up to some index at least `c`, any index known committed
before the call (`readLogOk`), and `log` extends what it had applied there; and `log` is the KV model of a committed
raft log `L`, where the client's read update gave `Q L`. -/
def etcdhttp.healthReadOk (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (Q : List EntryModel → IProp GF) (serializable : Bool) : IProp GF :=
  iprop(∃ log : mvcc.Log, srvApi.kvLogLb E.γs log ∗ □ E.Nx log ∗ ⧖ (mvcc.logCh log) ∗
    ⌜mvcc.LogWf' log ∧ 2 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ F <+: log⌝ ∗
    (if serializable then iprop(True) else readLogOk γr c log) ∗
    (if serializable then iprop(True) else
      ∃ L : List EntryModel, srvRLogLb γr.raft L ∗ ⌜kvModel γr.kv L = log⌝ ∗ □ Q L))

instance etcdhttp.healthReadOk_persistent (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (F : mvcc.Log)
    (Q : List EntryModel → IProp GF) (b : Bool) :
    Persistent (etcdhttp.healthReadOk (GF := GF) E γr c F Q b) := by
  unfold etcdhttp.healthReadOk; infer_instance

/-- **The error of a failed health read** (persistent), of a server whose serializable reads may fail or not (`fl`,
`healthReadSrv`'s): the read index's, of a linearizable read only; or, at `fl = true`, one of the auth package's (the read
was refused) or `ErrStopped` (the server was stopped). -/
def etcdhttp.healthReadErr (fl serializable : Bool) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∗ ((⌜serializable = false⌝ ∗ readErrIs err) ∨
    (⌜fl = true⌝ ∗ ((∃ e : auth.AuthErr, auth.authErrOf e err) ∨ txn.errVarIs errors.ErrStopped err))))

instance etcdhttp.healthReadErr_persistent (fl b : Bool) (err : GoInterface) :
    Persistent (etcdhttp.healthReadErr (GF := GF) fl b err) := by
  unfold etcdhttp.healthReadErr; infer_instance

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

theorem etcdhttp.traceKeyVal_notIntPtr :
    _root_.Perennial.context.notIntPtrKey traceutil.traceKeyVal := by
  intro ki h
  simp only [GoInterface.ok.injEq] at h
  subst h
  unfold go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
  simp

/-- The auth store's reader resource of a check's call. -/
theorem etcdhttp.healthCall_rd (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (fl : Bool)
    (γg : GoNames) (nv : Bool) :
    etcdhttp.healthCall s E γr c fl γg nv ⊢ E.RD ∗ (E.RD -∗ etcdhttp.healthCall s E γr c fl γg nv) := by
  unfold etcdhttp.healthCall
  iintro ⟨Ha, Hl, Hc, Hr, Hrd⟩
  iframe Hrd
  iintro Hrd
  iframe Ha Hl Hc Hr Hrd

/-- A child context (`WithTimeout`'s) of a health check's context is one. -/
theorem etcdhttp.healthCtx_from (parent child : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    etcdhttp.healthCtx (GF := GF) parent ∗ context.isContext child cd ∗
      _root_.Perennial.context.ctxValueFrom parent child ⊢ etcdhttp.healthCtx child := by
  iintro ⟨#Hp, #Hc, #Hf⟩
  iunfold etcdhttp.healthCtx at Hp
  icases Hp with ⟨-, #Hl, #Hsc, #Ht⟩
  iunfold etcdhttp.healthCtx
  isplitl []
  · iexists cd; iexact Hc
  isplitl []
  · iapply context.libCtxOk_from parent child; iframe #
  isplitl []
  · iapply trace.spanCtxOk_from parent child; iframe #
  iunfold _root_.Perennial.context.ctxValueFrom at Hf
  iapply Hf
  · ipureintro; exact etcdhttp.traceKeyVal_notIntPtr
  iexact Ht

/-- The server's own context, of its read view (`srvLeadCheckOk`). -/
theorem etcdhttp.isServerReadM_ctx (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    isServerReadM (GF := GF) on s E γr ⊢ srvCtxBuilt s := by
  unfold isServerReadM srvReadFieldsAtM srvLeadCheckOk
  iintro ⟨%v, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨-, -, %ctx, %cd, #Hc, #Hi, -⟩, -⟩⟩
  iunfold srvCtxBuilt
  iexists ctx, cd
  iframe Hc Hi

/-- `healthReadSrv` from what a started member holds, before it is ready (`memberUpAt`'s conjuncts), and its choice `fl`. -/
theorem etcdhttp.healthReadSrv_of_member (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool)
    (hfl : ρ.kv.au = true → fl = true) :
    isServerReqM (GF := GF) ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvRevokeBuilt s E ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      □ (⌜ρ.kv.au = true⌝ → srvRootAuthAt s E.authMode) ⊢
      etcdhttp.healthReadSrv s E ρ γr fl := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5, #H7⟩
  ihave #H8 := etcdhttp.isServerReadM_ctx _ s E γr $$ H2
  ihave #H6 := v3rpc.srvRevokeBuilt_authStore s E $$ H4
  iunfold etcdhttp.healthReadSrv
  iframe H1 H2 H3 H5 H6 H7 H8
  ipureintro; exact hfl

/-- **The context `WithRoot` makes of a health check's context is one**: it differs from it at grpc's incoming
metadata only, which is the token's. -/
theorem etcdhttp.healthCtx_root (parent child : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (t : GoString) :
    etcdhttp.healthCtx (GF := GF) parent ∗ context.isContext child cd ∗ auth.rootChild parent child t ⊢
      etcdhttp.healthCtx child := by
  iintro ⟨#Hp, #Hc, #Hr⟩
  iunfold etcdhttp.healthCtx at Hp
  icases Hp with ⟨-, #Hl, #Hsc, #Ht⟩
  iunfold context.libCtxOk at Hl
  iunfold peer.peerCtxOk at Hl
  icases Hl with ⟨-, #Ho, ⟨%vp, #Hpe, #Hph⟩, #Hsp⟩
  iunfold auth.rootChild at Hr
  icases Hr with ⟨#Hin, #Hoth⟩
  iunfold etcdhttp.healthCtx
  isplitl []
  · iexists cd; iexact Hc
  isplitl []
  · iunfold context.libCtxOk
    isplitl []
    · iunfold metadata.incomingCtxOk
      iexists some (auth.rootMD t); iexact Hin
    isplitl []
    · iunfold metadata.outgoingCtxOkC at Ho
      icases Ho with ⟨%md, #Ho⟩
      iunfold metadata.outMD at Ho
      icases Ho with ⟨%v, #Hv, #Hh⟩
      iunfold metadata.outgoingCtxOkC
      iexists md
      iunfold metadata.outMD
      iexists v
      iframe Hh
      iapply Hoth $$ %_ %_ [] Hv
      ipureintro
      refine ⟨context.libKeys_notIntPtr _ (by simp), ?_⟩
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      simp [google_golang_org.grpc.metadata.mdOutgoingKey.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty]
    isplitl []
    · iunfold peer.peerCtxOk
      iexists vp
      iframe Hph
      iapply Hoth $$ %_ %_ [] Hpe
      ipureintro
      refine ⟨context.libKeys_notIntPtr _ (by simp), ?_⟩
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      simp [google_golang_org.grpc.peer.peerKey.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty]
    · iunfold trace.spanValOk at Hsp
      iunfold trace.spanValOk
      iapply Hoth $$ %_ %_ [] Hsp
      ipureintro
      refine ⟨context.libKeys_notIntPtr _ (by simp), ?_⟩
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      simp [go_opentelemetry_io.otel.trace.traceContextKeyType.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty]
  isplitl []
  · iunfold trace.spanCtxOk at Hsc
    iunfold trace.spanCtxOk
    iapply Hoth $$ %_ %_ [] Hsc
    ipureintro
    refine ⟨context.libKeys_notIntPtr _ (by simp), ?_⟩
    intro ki h
    simp only [GoInterface.ok.injEq] at h
    subst h
    simp [go_opentelemetry_io.otel.trace.traceContextKeyType.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty]
  · iapply Hoth $$ %_ %_ [] Ht
    ipureintro
    refine ⟨etcdhttp.traceKeyVal_notIntPtr, ?_⟩
    intro ki h
    simp only [GoInterface.ok.injEq] at h
    subst h
    simp [go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty]

/-- **`r.Context()` of a request the server handed a handler is a health check's context**: it answers `nil` at
every key but net/http's own (`http.srvReqCtxVals`). -/
theorem etcdhttp.healthCtx_of_srvReq (ctx : GoInterfaceOk) :
    http.srvReqCtxOk (GF := GF) ctx ⊢ etcdhttp.healthCtx ctx := by
  iintro #H
  iunfold http.srvReqCtxOk at H
  icases H with ⟨-, -, #Hc, #Hv⟩
  iunfold http.srvReqCtxVals at Hv
  iunfold etcdhttp.healthCtx
  iframe Hc
  isplitl []
  · iunfold context.libCtxOk
    isplitl []
    · unfold metadata.incomingCtxOk metadata.ctxInMD
      iexists none, GoInterface.nil
      isplitl []
      · iapply Hv; ipureintro
        refine ⟨context.libKeys_notIntPtr _ (by simp), by
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      unfold google_golang_org.grpc.metadata.mdIncomingKey.ty; simp⟩
      iapply metadata.incomingHeld_nil
    isplitl []
    · unfold metadata.outgoingCtxOkC metadata.outMD
      iexists none, GoInterface.nil
      isplitl []
      · iapply Hv; ipureintro
        refine ⟨context.libKeys_notIntPtr _ (by simp), by
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      unfold google_golang_org.grpc.metadata.mdOutgoingKey.ty; simp⟩
      iapply metadata.outgoingHeld_nil
    isplitl []
    · unfold peer.peerCtxOk
      iexists GoInterface.nil
      isplitl []
      · iapply Hv; ipureintro
        refine ⟨context.libKeys_notIntPtr _ (by simp), by
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      unfold google_golang_org.grpc.peer.peerKey.ty; simp⟩
      iapply peer.peerHeld_nil
    · unfold trace.spanValOk
      iapply _root_.Perennial.context.ctxValue_mono _ _ (· = GoInterface.nil) trace.spanRes (fun v h => Or.inl h)
      iapply Hv; ipureintro
      refine ⟨context.libKeys_notIntPtr _ (by simp), by
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      unfold go_opentelemetry_io.otel.trace.traceContextKeyType.ty; simp⟩
  isplitl []
  · iapply trace.spanCtxOk_of_nil
    iapply Hv; ipureintro
    refine ⟨context.libKeys_notIntPtr _ (by simp), by
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      unfold go_opentelemetry_io.otel.trace.traceContextKeyType.ty; simp⟩
  · iapply Hv; ipureintro
    refine ⟨etcdhttp.traceKeyVal_notIntPtr, by
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      unfold go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty; simp⟩

/-- What `Range` takes of a health check's context. -/
theorem etcdhttp.healthCtx_range (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ etcdhttp.healthCtx ctx ⊢
      (∃ cd : context.ContextDesc (IProp GF), context.isContext ctx cd) ∗ context.libCtxOk ctx ∗
        trace.spanCtxOk ctx ∗ traceutil.ctxTraceIs ctx none := by
  iintro ⟨#Hpkg, #H⟩
  iunfold etcdhttp.healthCtx at H
  icases H with ⟨#Hc, #Hl, #Hsc, #Ht⟩
  iframe Hc
  isplitl []
  · iexact Hl
  isplitl []
  · iexact Hsc
  iapply traceutil.ctxTraceIs_nil $$ Ht

/-- **The checks' `&pb.RangeRequest{KeysOnly: true, Limit: 1, Serializable: b}` is `healthOp b`.** -/
theorem etcdhttp.healthReqIs_alloc (r : Loc) (v : etcdserverpb.RangeRequest) (b : Bool)
    (hv : v = { (zero_val etcdserverpb.RangeRequest) with
      KeysOnly' := true, Limit' := W64 1, Serializable' := b }) :
    (r ↦ v : IProp GF) ⊢ |={⊤}=> txn.rangeRequestIs r (etcdhttp.healthOp b) ∗
      ∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc := by
  have hk : v.Key' = slice.nil := by rw [hv]; rfl
  have he : v.RangeEnd' = slice.nil := by rw [hv]; rfl
  have hu : v.unknownFields' = slice.nil := by rw [hv]; rfl
  iintro Hr
  icases typedPointsto_not_null_dup r _ _ $$ Hr with ⟨Hr, %Hnn⟩
  iStructNamed Hr
  ipersist Key
  ipersist RangeEnd
  ipersist Limit
  ipersist Revision
  ipersist SortOrder
  ipersist SortTarget
  ipersist Serializable
  ipersist KeysOnly
  ipersist CountOnly
  ipersist MinModRevision
  ipersist MaxModRevision
  ipersist MinCreateRevision
  ipersist MaxCreateRevision
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  rw [hu]
  imod pbMsg_alloc_nil etcdserverpb.RangeRequest r _ _ ⊤ $$ [$state $sizeCache $unknownFields] with #Hm
  imodintro
  ihave #Hq : txn.rangeRequestIs r (etcdhttp.healthOp b) $$ []
  rotate_left
  · iframe Hq
    iapply rangeReqRoC_of_is
    iframe Hq Hm
  iunfold txn.rangeRequestIs
  isplitr; · ipureintro; exact Hnn
  iexists v.Key', v.RangeEnd', [], [], v.Revision', v.Limit', v.SortOrder', v.SortTarget',
    v.Serializable', v.KeysOnly', v.CountOnly', v.MinModRevision', v.MaxModRevision',
    v.MinCreateRevision', v.MaxCreateRevision'
  iframe #
  isplitr; · rw [hk]; iexact Hnil
  isplitr; · rw [he]; iexact Hnil
  ipureintro
  refine ⟨?_, by rw [hk]; decide, Or.inl he⟩
  rw [he, hv]
  rfl

/-- A successful `Range` of `healthOp b` gives `healthReadOk`. -/
theorem etcdhttp.healthReadOk_of (s : Loc) (E : apply.AEnv GF) (au : Bool) (γr : ReadNames) (c : w64)
    (F : mvcc.Log) (b : Bool) (resp : Loc) (Q : List EntryModel → IProp GF) :
    isServerReadM (GF := GF) au s E γr ⊢ rangeReadOkM E γr c F (etcdhttp.healthOp b) resp Q -∗
      etcdhttp.healthReadOk E γr c F Q b := by
  iintro #Hr H
  ihave #Hk := isServerReadM_kvInvs au s E γr $$ Hr
  ihave ⟨-, %Hwit⟩ := srvKVInvsM_kvStoreInv s E γr $$ Hk
  haveI := Hwit.1
  iunfold rangeReadOkM at H
  simp only [etcdhttp.healthOp_serializable]
  icases H with ⟨%log, #H1, #H2, #H3, %H4, H5, H6, -⟩
  iunfold etcdhttp.healthReadOk
  iexists log
  iframe H1 H2 H3
  isplitr; · ipureintro; exact H4
  cases b with
  | true => simp only [↓reduceIte]; isplitl <;> itrivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe H5 H6

/-- A read refused with auth on has one of the auth package's errors. -/
theorem etcdhttp.rangeWhy_authErr (s : Loc) (γa : auth.AuthNames) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) :
    rangeWhy (GF := GF) s (.on γa) n tok o err ⊢ ∃ e : auth.AuthErr, auth.authErrOf e err := by
  have hside : reqSideWhy (GF := GF) (.on γa) n tok err ⊢ ∃ e : auth.AuthErr, auth.authErrOf e err := by
    unfold reqSideWhy
    iintro ⟨-, (⟨#H, -⟩ | ⟨#H, -⟩)⟩ <;> iexists _ <;> iexact H
  simp only [rangeWhy, permWhy]
  iintro (H | ⟨%info, %e, -, H⟩ | H)
  · iapply hside $$ H
  · icases H with (H | ⟨-, H⟩)
    · iapply hside $$ H
    iunfold auth.permRefusalFrom at H
    icases H with ⟨-, (⟨#H, -⟩ | ⟨#H, -⟩ | ⟨#H, -⟩)⟩ <;> iexists _ <;> iexact H
  · iunfold oldRevWhy at H
    icases H with ⟨#H, -⟩
    iexists _; iexact H

/-- **How a health read fails**: a linearizable one with the read index's error; at `fl = true`, any with the reason it was
refused, or because the server was stopped. -/
theorem etcdhttp.healthRead_err (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) (n : Nat)
    (tok : Option GoString) (b : Bool) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
    etcdhttp.healthReadSrv (GF := GF) s E ρ γr fl ⊢
      rangeIndexWhy s E.authMode n tok (etcdhttp.healthOp b) err ={⊤}=∗ etcdhttp.healthReadErr fl b err := by
  iintro #Hs #Hw
  iunfold etcdhttp.healthReadSrv at Hs
  icases Hs with ⟨-, #Hr, -, #Hc, -, -, %hfl, -⟩
  iunfold rangeIndexWhy at Hw
  iunfold etcdhttp.healthReadErr
  ihave %hon := isServerReadM_authOn _ s E γr $$ Hr
  obtain ⟨γa, h⟩ := hon
  icases Hw $$ %(etcdhttp.healthOp_fromIndex b) with (#Hy | ⟨%hb, #He⟩ | #Hst)
  · cases hau : ρ.kv.au with
    | false =>
      imod v3rpc.readOff_rangeWhy s E γr n tok _ err $$ Hr Hc Hy with %hF
      exact hF.elim
    | true =>
      rw [h]
      imodintro
      isplitr
      · ipureintro; exact hne
      iright
      isplitr
      · ipureintro; exact hfl hau
      ileft
      iapply etcdhttp.rangeWhy_authErr s γa n tok _ err $$ Hy
  · imodintro
    isplitr
    · ipureintro; exact hne
    ileft; iframe He; ipureintro; exact hb
  · cases hau : ρ.kv.au with
    | false =>
      rw [h]
      imod v3rpc.readOff_authStopped s E γr γa err h $$ Hr Hst with %hF
      exact hF.elim
    | true =>
      imodintro
      isplitr
      · ipureintro; exact hne
      iright
      isplitr
      · ipureintro; exact hfl hau
      iright
      iunfold auth.authStopped at Hst
      icases Hst with ⟨#H, -⟩
      iunfold txn.errVarIs
      iexact H

/-- `fmt` prints a health read's error by its `Error()`. -/
theorem etcdhttp.healthReadErr_fmtErrorOk (au b : Bool) (ei : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      etcdhttp.healthReadErr au b (GoInterface.ok ei) ⊢ fmtErrorOk (GoInterface.ok ei) := by
  iintro ⟨#Pe, #Pa, #H⟩
  iunfold etcdhttp.healthReadErr at H
  icases H with ⟨-, (⟨-, #H⟩ | ⟨-, (⟨%e, #H⟩ | #H)⟩)⟩
  · iapply readErrIs_fmtErrorOk ei $$ Pe H
  rotate_left
  · iapply readErrIs_fmtErrorOk ei $$ Pe
    iunfold txn.errVarIs at H
    icases H with ⟨%e, #He, %h⟩
    cases h
    iunfold readErrIs
    iright; iright; ileft; iexact He
  ihave #Hv := apply.authErrVar_of_pkg e $$ Pa
  iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at Hv
  icases Hv with ⟨%e', #He', %Hl, ⟨%m, #HE⟩⟩
  iunfold auth.authErrOf at H
  icases H with ⟨%ei', #Hei, %Herr⟩
  icombine He' Hei gives %Heq
  cases Heq
  cases Herr
  simp only [fmtErrorOk, fmt.stringMethodSpec]
  isplitr
  · ipureintro; exact Hl.2.2.2.2
  imodintro
  iintro %Φ HΦ
  iapply HE
  inext
  iapply HΦ

/-- As an argument of a format's directive. -/
theorem etcdhttp.healthReadErr_isArg (au b : Bool) (ei : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      etcdhttp.healthReadErr au b (GoInterface.ok ei) ⊢
      _root_.Perennial.fmt.isArg (GoInterface.ok ei) (.method fun _ => True) := by
  iintro H
  ihave #Hf := etcdhttp.healthReadErr_fmtErrorOk au b ei $$ H
  iunfold fmtErrorOk at Hf
  icases Hf with ⟨%h, #HE⟩
  iapply (fmt.isArg_error ei h.1 h.2)
  iexact HE

end laws

end EtcdGrove
end Perennial

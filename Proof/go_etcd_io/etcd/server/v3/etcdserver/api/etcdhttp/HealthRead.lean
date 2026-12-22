/-
**What the health checks' reads take and give** (#102 item 9, 2026-12-22; `etcdhttp/health.go`: `readCheck`, the
`serializable_read` and `linearizable_read` checks of `/livez` and `/readyz`, and `checkAPI`, `/health`'s). Both call
`srv.Range(srv.AuthStore().WithRoot(ctx), &pb.RangeRequest{KeysOnly: true, Limit: 1, Serializable: serializable})`,
in a deployment with auth off.

* `healthReadSrv`: the server's facts, all persistent, so that a check runs any number of times; what a started
  member holds gives them (`healthReadSrv_of_member`).
* `healthCtx`: the request's context; `r.Context()` of a request net/http's server handed the handler is one
  (`healthCtx_of_srvReq`).
* `healthReadOk`: what a successful check learned (persistent).
* `healthReqIs_alloc`: the request, as `Range` reads it (`healthOp`); mvcc answers it from its index alone
  (`healthOp_fromIndex`), so a serializable one cannot fail (`healthRead_err`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOffWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadIndexOnly
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactEnv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.context.LibKeysChain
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
member has, in a deployment with auth off and no client-certificate auth, its auth store the real one.
The checks read the store, so they rely on the backend being open while they run: etcd's `Range` panics on a closed
backend (`issues/etcd-read-after-backend-close-panic.md`). The store's handle in `isServerReadM` (`isMvcc`), with
the reader token in each call's `srvRdCall`, carries that. -/
def etcdhttp.healthReadSrv (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) : IProp GF :=
  iprop(⌜ρ.kv.au = false⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
    srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
    ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl)

instance etcdhttp.healthReadSrv_persistent (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    Persistent (etcdhttp.healthReadSrv (GF := GF) s E ρ γr) := by
  unfold etcdhttp.healthReadSrv; infer_instance

/-- **A context the health checks can read with** (persistent): a context whose values at the keys of the libraries
below `Range` are well formed, and which carries no trace. A child of it is one (`healthCtx_from`). -/
def etcdhttp.healthCtx (ctx : GoInterfaceOk) : IProp GF :=
  iprop((∃ cd : context.ContextDesc (IProp GF), context.isContext ctx cd) ∗ context.libCtxOkC ctx ∗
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

/-- A child context (`WithTimeout`'s) of a health check's context is one. -/
theorem etcdhttp.healthCtx_from (parent child : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    etcdhttp.healthCtx (GF := GF) parent ∗ context.isContext child cd ∗
      _root_.Perennial.context.ctxValueFrom parent child ⊢ etcdhttp.healthCtx child := by
  iintro ⟨#Hp, #Hc, #Hf⟩
  iunfold etcdhttp.healthCtx at Hp
  icases Hp with ⟨-, #Hl, #Ht⟩
  iunfold etcdhttp.healthCtx
  isplitl []
  · iexists cd; iexact Hc
  isplitl []
  · iapply context.libCtxOkC_from parent child; iframe #
  iunfold _root_.Perennial.context.ctxValueFrom at Hf
  iapply Hf
  · ipureintro; exact etcdhttp.traceKeyVal_notIntPtr
  iexact Ht

/-- `healthReadSrv` from what a started member holds when it serves (`Serve_dist.servesOff.law`'s premises). -/
theorem etcdhttp.healthReadSrv_of_member (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (hau : ρ.kv.au = false) :
    isServerReqM (GF := GF) ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗ srvRevokeBuilt s E ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ⊢ etcdhttp.healthReadSrv s E ρ γr := by
  iintro ⟨#H1, #H2, #H3, #H4, #H5⟩
  ihave #H6 := v3rpc.srvRevokeBuilt_authStore s E $$ H4
  iunfold etcdhttp.healthReadSrv
  iframe H1 H2 H3 H5 H6
  ipureintro; exact hau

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
  · iunfold context.libCtxOkC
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
    · iexists GoInterface.nil
      isplitl []
      · iapply Hv; ipureintro
        refine ⟨context.libKeys_notIntPtr _ (by simp), by
      intro ki h
      simp only [GoInterface.ok.injEq] at h
      subst h
      unfold google_golang_org.grpc.peer.peerKey.ty; simp⟩
      iapply peer.peerHeld_nil
    · iapply _root_.Perennial.context.ctxValue_mono _ _ (· = GoInterface.nil) trace.spanRes (fun v h => Or.inl h)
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
        traceutil.ctxTraceIs ctx none := by
  iintro ⟨#Hpkg, #H⟩
  iunfold etcdhttp.healthCtx at H
  icases H with ⟨#Hc, #Hl, #Ht⟩
  iframe Hc
  isplitl []
  · iapply context.libCtxOk_of_libCtxOkC; iframe #
  iunfold traceutil.ctxTraceIs
  imodintro
  iintro %Φ HΦ
  wp_apply _root_.Perennial.context.ctxValue_Value ctx traceutil.traceKeyVal _ $$ [] as %w %Hw
  · iframe #
  iapply HΦ
  ipureintro; left; exact Hw

/-- **The checks' `&pb.RangeRequest{KeysOnly: true, Limit: 1, Serializable: b}` is `healthOp b`.** -/
theorem etcdhttp.healthReqIs_alloc (r : Loc) (v : etcdserverpb.RangeRequest) (b : Bool)
    (hv : v = { (zero_val etcdserverpb.RangeRequest) with
      KeysOnly' := true, Limit' := W64 1, Serializable' := b }) :
    (r ↦ v : IProp GF) ⊢ |={⊤}=> txn.rangeRequestIs r (etcdhttp.healthOp b) := by
  have hk : v.Key' = slice.nil := by rw [hv]; rfl
  have he : v.RangeEnd' = slice.nil := by rw [hv]; rfl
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
  imodintro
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

/-- **How a health read fails** in a deployment with auth off: only a linearizable one, with the read index's error. -/
theorem etcdhttp.healthRead_err (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (n : Nat)
    (tok : Option GoString) (b : Bool) (err : GoInterface) :
    etcdhttp.healthReadSrv (GF := GF) s E ρ γr ⊢
      rangeIndexWhy s E.authMode n tok (etcdhttp.healthOp b) err ={⊤}=∗ ⌜b = false⌝ ∗ readErrIs err := by
  iintro #Hs #Hw
  iunfold etcdhttp.healthReadSrv at Hs
  icases Hs with ⟨%hau, -, #Hr, -, #Hc, -⟩
  rw [hau]
  iunfold rangeIndexWhy at Hw
  icases Hw $$ %(etcdhttp.healthOp_fromIndex b) with (#Hy | ⟨%hb, #He⟩)
  · imod v3rpc.readOff_rangeWhy s E γr n tok _ err $$ Hr Hc Hy with %hF
    exact hF.elim
  · imodintro; iframe He; ipureintro; exact hb

end laws

end EtcdGrove
end Perennial

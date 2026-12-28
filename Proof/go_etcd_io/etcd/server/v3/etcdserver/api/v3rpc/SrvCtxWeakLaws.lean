/-
**Laws of the weak handler context and of etcd's stream wrapper** (k8s 7f-4, step 3 of
`notes/k8s-7f4-rebaseline.md` §4). Lean-first.

* R-4: an error `srvCtxWeak`'s `"#HErrDone"` gives (`isCtxErr ∨ noLeaderErr`) is one grpc's server
  and the prometheus interceptor take (`srvErrOk`): `v3rpc.srvErrOk_of_weakErr`.
* The library facts of etcd's wrapper `*cancellableContext` `l` over the `WithCancel` child `c` of
  grpc's run context `ci`: the wrapper's `Value` is promoted from its embedded `Context` field
  (`v3rpc.ccField l ↦□ c`), so a WP fact of `c.Value` is one of the wrapper's
  (`v3rpc.valueAt_cc`); `c`'s come from `ci`'s chain forms (`context.libCtxOk`,
  `trace.spanCtxOk`, which grpc's model gives of a stream's run context, `srvRawStreamIs`) through
  `ctxValueFrom ci c` (`v3rpc.wp_WithCancel_cancelCtx`): `v3rpc.wrapperLibCtx`; and nothing at
  net/http's keys, in the chain form (`http.netCtxOkC`, Addendum T-h0): `v3rpc.wrapperNetCtx`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WrapperMd
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.context.LibKeysChain
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.go_opentelemetry_io.otel.trace.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [server_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **R-4: a weak context's error after `Done` is one the gRPC layer takes**: a context error
(`applyErrIs_of_isCtxErr`, `applyErrIs_srvErrOk_ctx`) or `rpctypes.ErrGRPCNoLeader`'s value, a
`*status.Error` (`interceptorVars`' `errVarSet`). -/
theorem v3rpc.srvErrOk_of_weakErr :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
      □ ∀ err : GoInterface, (context.isCtxErr err ∨ noLeaderErr err) -∗
        go_etcd_io.etcd.cache.v3.srvErrOk err := by
  iintro ⟨#Hpv, #Hpe⟩
  ihave #HCtxE := applyErrIs_of_isCtxErr $$ Hpe
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpv
  icases Hinit with ⟨-, -, -, -, #Hiv, -, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.interceptorVars at Hiv
  icases Hiv with ⟨-, -, -, -, #HeNoL, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at HeNoL
  icases HeNoL with ⟨%e, #He, #Se⟩
  iintro !> %err (#Hc | #Hn)
  · ihave #HA := HCtxE $$ Hc
    iapply applyErrIs_srvErrOk_ctx $$ HA Hc
  · iunfold noLeaderErr at Hn
    icases Hn with ⟨%e', #He', %Heq⟩
    icombine He He' gives %h
    subst Heq
    rw [← h]
    iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
    iexact Se

/-- **A thread token lends its level 4** (k8s 7f-4 item 7: a goroutine holding a whole thread token
pays a weak context's `Err()`, `levelTok v3rpc.ctxErrLvl`, from it and takes it back). -/
theorem threadTok_lend4 (HT : 5 ≤ threadBound GF) :
    threadTok (GF := GF) ⊢ levelTok 4 ∗ (levelTok 4 -∗ threadTok) := by
  iintro H
  icases (threadTok_level0 (GF := GF)).1 $$ H with ⟨H0, H⟩
  icases (threadTokFrom_succ (GF := GF) 1 (by omega)).1 $$ H with ⟨H1, H⟩
  icases (threadTokFrom_succ (GF := GF) 2 (by omega)).1 $$ H with ⟨H2, H⟩
  icases (threadTokFrom_succ (GF := GF) 3 (by omega)).1 $$ H with ⟨H3, H⟩
  icases (threadTokFrom_succ (GF := GF) 4 (by omega)).1 $$ H with ⟨H4, H⟩
  iframe H4
  iintro H4
  iapply (threadTok_level0 (GF := GF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := GF) 1 (by omega)).2
  iframe H1
  iapply (threadTokFrom_succ (GF := GF) 2 (by omega)).2
  iframe H2
  iapply (threadTokFrom_succ (GF := GF) 3 (by omega)).2
  iframe H3
  iapply (threadTokFrom_succ (GF := GF) 4 (by omega)).2
  iframe

/-- **etcd's no-leader error is a status error** (`rpctypes.ErrGRPCNoLeader`, from the package's
error facts): what `errors.Is` takes of it (`errors.IsStatusErr.spec`). -/
theorem v3rpc.statusErrOk_of_noLeaderErr :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      □ ∀ err : GoInterface, noLeaderErr err -∗ go_etcd_io.etcd.cache.v3.statusErrOk err := by
  iintro #Hpv
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpv
  icases Hinit with ⟨-, -, -, -, #Hiv, -, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.interceptorVars at Hiv
  icases Hiv with ⟨-, -, -, -, #HeNoL, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at HeNoL
  icases HeNoL with ⟨%e, #He, #Se⟩
  iintro !> %err #Hn
  iunfold noLeaderErr at Hn
  icases Hn with ⟨%e', #He', %Heq⟩
  icombine He He' gives %h
  subst Heq
  rw [← h]
  iexact Se

/-- **etcd's no-leader error implements `error`** (`isTypedErr`, what `*cancelCtx`'s `Err()` asserts of
the error it stored). -/
theorem v3rpc.isTypedErr_of_noLeaderErr (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      noLeaderErr err ⊢ ⌜_root_.Perennial.context.isTypedErr err⌝ := by
  iintro ⟨#Hpv, #Hn⟩
  ihave #Hs := v3rpc.statusErrOk_of_noLeaderErr $$ Hpv
  ihave #Hst := Hs $$ %err Hn
  iunfold noLeaderErr at Hn
  icases Hn with ⟨%e, -, %Heq⟩
  subst Heq
  iunfold go_etcd_io.etcd.cache.v3.statusErrOk at Hst
  ihave #He := Hst $$ %e %rfl
  icases He with ⟨-, -, -, ⟨-, %hE⟩, -⟩
  ipureintro
  simp only [_root_.Perennial.context.isTypedErr, go.typeSetContains_underlying,
    go.typeSetElemsContains_cons, go.typeSetElemsContains_nil, go.typeSetElemContains, hE]
  simp [EtcdGrove.noArgStringSig, _root_.Perennial.fmt.noArgStringSig]

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The wrapper's promoted `Value` is its embedded context's**: `(*cancellableContext).Value(k)`
loads the `Context` field and calls its `Value(k)`. -/
theorem v3rpc.valueAt_cc (l : Loc) (c : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) :
    (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗ context.valueAt c k R ⊢
      context.valueAt (v3rpc.ccCtx l) k R := by
  iintro ⟨#Hf, #Hv⟩
  unfold context.valueAt
  iintro !> %Φ HΦ
  rw [method_unfold (t := go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty)]
  wp_auto
  iapply Hv
  inext
  iexact HΦ

variable [ctx_sem : _root_.Perennial.context.Assumptions]

theorem v3rpc.ccCtx_notSpecial (l : Loc) :
    (v3rpc.ccCtx l).ty ∉ _root_.Perennial.context.valueSpecialTypes := by
  simp only [_root_.Perennial.context.valueSpecialTypes, List.mem_cons,
    List.not_mem_nil, or_false, not_or]
  unfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty
    _root_.Perennial.context.valueCtx.ty _root_.Perennial.context.cancelCtx.ty
    _root_.Perennial.context.withoutCancelCtx.ty _root_.Perennial.context.timerCtx.ty
    _root_.Perennial.context.backgroundCtx.ty _root_.Perennial.context.todoCtx.ty
  simp

/-- **etcd's wrapper has its embedded context's incoming metadata** (was the axiom
`v3rpc.incomingOf_cancellableContext`, refuted in meaning: `notes/axiom-review/incomingof.md`; now a
theorem): the wrapper's type is one `context.value()` does not special-case, so the chain calls its
promoted `Value` (`v3rpc.valueAt_cc`), which answers as the embedded context's. -/
theorem v3rpc.ctxInMD_cc (l : Loc) (c : GoInterfaceOk) md :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗ metadata.ctxInMD c md ⊢
      metadata.ctxInMD (v3rpc.ccCtx l) md := by
  iintro ⟨#Hpkg, #Hf, #H⟩
  ihave ⟨%v, #Hv, #Hh⟩ := metadata.ctxInMD_valueAt c md $$ [$Hpkg $H]
  iapply metadata.ctxInMD_raw (v3rpc.ccCtx l) v md (v3rpc.ccCtx_notSpecial l)
  iframe #
  iapply v3rpc.valueAt_cc; iframe #

/-- **etcd's stream wrapper over `WithCancel(ci)` has `ci`'s incoming metadata** (whatever it is):
the `*cancellableContext` `l` whose field holds the `*cancelCtx` `c` whose field holds `ci`
(`metadata.ctxInMD_cancel`, then `v3rpc.ctxInMD_cc`; perheap 1b, in place of the pure equation of
the refuted axioms). -/
theorem v3rpc.ctxInMD_wrapper (l c : Loc) (ci : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□
        (GoInterface.ok (interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c)) ∗
      _root_.Perennial.context.ctxField c ↦□ (GoInterface.ok ci) : IProp GF) ⊢
      □ ∀ md, metadata.ctxInMD ci md -∗ metadata.ctxInMD (v3rpc.ccCtx l) md := by
  iintro ⟨#Hpkg, #Hl, #Hc⟩ !> %md #H
  ihave #H1 := metadata.ctxInMD_cancel c ci md $$ [$Hc $H]
  iapply v3rpc.ctxInMD_cc; iframe #

/-- **The wrapper answers as its embedded context**, as Perennial's chain says: the wrapper's type is one
`context.value()` does not special-case, so the chain calls its promoted `Value` (`v3rpc.valueAt_cc`). -/
theorem v3rpc.ctxValue_cc (l : Loc) (c : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗ _root_.Perennial.context.ctxValue c k R ⊢
      _root_.Perennial.context.ctxValue (v3rpc.ccCtx l) k R := by
  iintro ⟨#Hpkg, #Hf, #H⟩
  iapply context.ctxValue_raw (v3rpc.ccCtx l) k R (v3rpc.ccCtx_notSpecial l)
  iapply v3rpc.valueAt_cc
  iframe Hf
  iapply context.valueAt_of_ctxValue
  iframe #

/-- **The wrapper has its embedded context's span fact** (`trace.spanCtxOk`). -/
theorem v3rpc.spanCtxOk_cc (l : Loc) (c : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗ trace.spanCtxOk c ⊢
      trace.spanCtxOk (v3rpc.ccCtx l) := by
  iintro ⟨#Hpkg, #Hf, #H⟩
  unfold trace.spanCtxOk
  icases H with ⟨%R, #HR, #Hv⟩
  iexists R
  iframe HR
  iapply v3rpc.ctxValue_cc; iframe #

/-- **The wrapper has its embedded context's library values** (`libCtxOk`). -/
theorem v3rpc.libCtxOk_cc (l : Loc) (c : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗ context.libCtxOk c ⊢
      context.libCtxOk (v3rpc.ccCtx l) := by
  iintro ⟨#Hpkg, #Hf, #H⟩
  unfold context.libCtxOk metadata.incomingCtxOk metadata.outgoingCtxOkC metadata.outMD
    peer.peerCtxOk trace.spanValOk
  icases H with ⟨⟨%md, #Hi⟩, ⟨%omd, %vo, #Ho, #Hho⟩, ⟨%vp, #Hp, #Hhp⟩, #Hs⟩
  isplitl []
  · iexists md
    iapply v3rpc.ctxInMD_cc; iframe #
  isplitl []
  · iexists omd, vo; iframe Hho
    iapply v3rpc.ctxValue_cc; iframe #
  isplitl []
  · iexists vp; iframe Hhp
    iapply v3rpc.ctxValue_cc; iframe #
  · iapply v3rpc.ctxValue_cc; iframe #

/-- **The library facts of etcd's stream wrapper** (step 3): the `*cancellableContext` `l` whose
`Context` field holds `c`, a child of grpc's run context `ci` by `WithCancel` (`ctxValueFrom ci c`,
`v3rpc.wp_WithCancel_cancelCtx`), has `ci`'s library values and span fact, which the handlers take. -/
theorem v3rpc.wrapperLibCtx (l : Loc) (c ci : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗
      _root_.Perennial.context.ctxValueFrom ci c ∗ context.libCtxOk ci ∗ trace.spanCtxOk ci ⊢
      context.libCtxOk (v3rpc.ccCtx l) ∗ trace.spanCtxOk (v3rpc.ccCtx l) := by
  iintro ⟨#Hpkg, #Hf, #Hfrom, #Hlib, #Hspan⟩
  ihave #Hlib' := context.libCtxOk_from ci c $$ [$Hfrom $Hlib]
  ihave #Hspan' := trace.spanCtxOk_from ci c $$ [$Hfrom $Hspan]
  isplitl []
  · iapply v3rpc.libCtxOk_cc; iframe #
  · iapply v3rpc.spanCtxOk_cc; iframe #

/-- **etcd's stream wrapper holds nothing at net/http's keys** (Addendum T-h0), in the chain form:
from `ci`'s (`srvRawStreamIs`'s `http.netCtxOkC ci`) through the `WithCancel` child `c`
(`ctxValueFrom ci c`) and the wrapper's promoted `Value` (`v3rpc.valueAt_cc`); the wrapper's type is
one `context.value()` does not special-case, so its `Value` is what the chain calls
(`http.netCtxOkC_raw`). -/
theorem v3rpc.wrapperNetCtx (l : Loc) (c ci : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗
      _root_.Perennial.context.ctxValueFrom ci c ∗ http.netCtxOkC ci ⊢
      http.netCtxOkC (v3rpc.ccCtx l) := by
  iintro ⟨#Hpkg, #Hf, #Hfrom, #Hnet⟩
  ihave #Hc := http.netCtxOkC_from ci c $$ [$Hfrom $Hnet]
  ihave #Hw := http.netCtxOk_of_netCtxOkC c $$ [$Hpkg $Hc]
  iapply http.netCtxOkC_raw
  · simp only [v3rpc.ccCtx, _root_.Perennial.context.valueSpecialTypes, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    unfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty
      _root_.Perennial.context.valueCtx.ty _root_.Perennial.context.cancelCtx.ty
      _root_.Perennial.context.withoutCancelCtx.ty _root_.Perennial.context.timerCtx.ty
      _root_.Perennial.context.backgroundCtx.ty _root_.Perennial.context.todoCtx.ty
    simp
  iunfold http.netCtxOk at Hw
  icases Hw with ⟨#H1, #H2, #H3⟩
  iunfold http.netCtxOk
  isplitl []
  · iapply v3rpc.valueAt_cc; iframe #
  isplitl []
  · iapply v3rpc.valueAt_cc; iframe #
  · iapply v3rpc.valueAt_cc; iframe #

/-- `TraceKey{}` is no `*int` key (Perennial's side condition of `ctxValueFrom`). -/
theorem traceutil.traceKeyVal_notIntPtr :
    _root_.Perennial.context.notIntPtrKey traceutil.traceKeyVal := by
  intro ki h
  simp only [GoInterface.ok.injEq] at h
  subst h
  unfold go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
  simp

/-- **etcd's stream wrapper carries no trace** (#101 item 7): from `ci`'s chain form at
`TraceKey{}` (`srvRawStreamIs`'s, `srvRawStreamIs_trace`) through the `WithCancel` child `c`
(`ctxValueFrom ci c`) and the wrapper's promoted `Value` (`v3rpc.valueAt_cc`), as
`v3rpc.wrapperNetCtx`. -/
theorem v3rpc.wrapperTrace (l : Loc) (c ci : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (v3rpc.ccField l ↦□ (GoInterface.ok c) : IProp GF) ∗
      _root_.Perennial.context.ctxValueFrom ci c ∗
      _root_.Perennial.context.ctxValue ci traceutil.traceKeyVal (· = GoInterface.nil) ⊢
      traceutil.ctxTraceIs (v3rpc.ccCtx l) none := by
  iintro ⟨#Hpkg, #Hf, #Hfrom, #Htr⟩
  ihave #Hc : _root_.Perennial.context.ctxValue c traceutil.traceKeyVal (· = GoInterface.nil) $$ []
  · iunfold _root_.Perennial.context.ctxValueFrom at Hfrom
    iapply Hfrom
    · ipureintro; exact traceutil.traceKeyVal_notIntPtr
    iexact Htr
  iapply traceutil.ctxTraceIs_nil
  iapply v3rpc.ctxValue_cc l c; iframe #

end laws

end EtcdGrove
end Perennial

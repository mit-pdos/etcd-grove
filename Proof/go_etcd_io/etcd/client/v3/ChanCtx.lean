/-
**A `channelContext` is a context the client takes** (2026-11-04, K4 of
`notes/k8s-compactor-plan.md`: Kubernetes' compactor loop runs its rounds under
`wait.ContextForChannel(stopCh)`). Lean-first.

`ContextForChannel(sc)` returns `channelContext{stopCh: sc}`, whose `Err()` is `nil` while `sc` is
open and `context.Canceled` once it is closed (`Spec/k8s_io/apimachinery/pkg/util/wait/`). It is no
`isContext` (Perennial's model: `parentCancelCtx` of an `isContext` finds a `*cancelCtx`, which
`channelContext.Value` does not give) and not quiet, but it meets grpc's `ctxErrs` (`ctxOk`'s third
case): at the descriptor `chanCd γi`, whose closed flag is the channel's done flag (its internal
names `γi`, `BroadcastInternal.lean`), the context is closed exactly when `sc` is, and
`Canceled`'s value is a client error grpc's `status` accepts (`canceledOk_of_init`: from
`context`'s package fact, an `*errorString` whose cell holds `"context canceled"`, and Perennial's
`wp_isCtxErr_Error`).
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.wait.channelContext__Err
public import Spec.k8s_io.apimachinery.pkg.util.wait.channelContext__Done
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Perennial.Proof.context.NewErrorString
public import Spec.k8s_io.apimachinery.pkg.util.wait.channelContext__Value
public import Spec.k8s_io.apimachinery.pkg.util.wait.channelContext__Deadline
public import Proof.context.LibKeys
public import Proof.context.LibKeysChain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `channelContext{stopCh: sc}` as a `context.Context`. -/
abbrev chanCtxVal (sc : GoChan) : GoInterfaceOk :=
  ⟨k8s_io.apimachinery.pkg.util.wait.channelContext.ty,
    #(k8s_io.apimachinery.pkg.util.wait.channelContext.mk sc)⟩

/-- The descriptor of a `channelContext` over a broadcast channel with internal names `γi`: closed
when the channel is (its done flag). -/
abbrev chanCd (γi : BroadcastInternalNames) : context.ContextDesc (IProp GF) :=
  ⟨∅, none, ⟨γi.doneGn, γi.doneGn⟩, iprop(True)⟩

end defs

section valueLaws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A `channelContext` answers `nil` at every key** (premise-fixes-7). -/
theorem chanCtx_valueNil (wp_Value : wait.channelContext.Value.spec (GF := GF) (hG := hG))
    (sc : GoChan) (k : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.wait ⊢
      context.valueAt (chanCtxVal sc) k (· = GoInterface.nil) := by
  iintro #Pw
  unfold context.valueAt
  iintro !> %Φ HΦ
  iapply (wp_Value sc k) $$ [Pw]
  · iexact Pw
  inext
  iintro -
  iapply HΦ
  ipureintro; rfl

/-- **A `channelContext`'s library values are well formed** (`nil` at each key). -/
theorem chanCtx_libCtxOk [_root_.Perennial.context.Assumptions]
    (wp_Value : wait.channelContext.Value.spec (GF := GF) (hG := hG))
    (sc : GoChan) :
    isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.wait ⊢
      context.libCtxOk (chanCtxVal sc) := by
  iintro #Pw
  iapply context.libCtxOk_of_nil
  · simp [_root_.Perennial.context.valueSpecialTypes,
      k8s_io.apimachinery.pkg.util.wait.channelContext.ty,
      _root_.Perennial.context.valueCtx.ty, _root_.Perennial.context.cancelCtx.ty,
      _root_.Perennial.context.withoutCancelCtx.ty, _root_.Perennial.context.timerCtx.ty,
      _root_.Perennial.context.backgroundCtx.ty, _root_.Perennial.context.todoCtx.ty]
  iintro !> %k -
  iapply chanCtx_valueNil wp_Value sc k $$ Pw

/-- **A `channelContext` has no outgoing metadata, in the chain form** (`metadata.outgoingCtxOkC`):
its `Value` is its own method (not one of the `context` package's types), so the WP form gives
it. -/
theorem chanCtx_outgoingCtxOkC [_root_.Perennial.context.Assumptions]
    (wp_Value : wait.channelContext.Value.spec (GF := GF) (hG := hG))
    (sc : GoChan) :
    isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.wait ⊢
      metadata.outgoingCtxOkC (chanCtxVal sc) := by
  iintro #Pw
  iapply metadata.outgoingCtxOkC_raw
  · simp [_root_.Perennial.context.valueSpecialTypes,
      k8s_io.apimachinery.pkg.util.wait.channelContext.ty,
      _root_.Perennial.context.valueCtx.ty, _root_.Perennial.context.cancelCtx.ty,
      _root_.Perennial.context.withoutCancelCtx.ty, _root_.Perennial.context.timerCtx.ty,
      _root_.Perennial.context.backgroundCtx.ty, _root_.Perennial.context.todoCtx.ty]
  iapply context.outgoingCtxOk_of_libCtxOk
  iapply chanCtx_libCtxOk wp_Value sc $$ Pw

end valueLaws

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : context.Assumptions] [errors_sem : _root_.Perennial.errors.Assumptions]
variable [fmt_sem : _root_.Perennial.fmt.Assumptions] [rp_sem : go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
variable [peer_sem : google_golang_org.grpc.peer.Assumptions] [cl_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`context.Canceled`'s value is a client error grpc's `status` accepts** (see the file
header). -/
theorem canceledOk_of_init
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ globalAddr context.Canceled ↦□ e ⊢
      ⌜e ≠ GoInterface.nil ∧ clientErr e⌝ ∗ statusErrOk e ∗ errCellOk e ∗
      (∃ e' : GoInterfaceOk, ⌜e = GoInterface.ok e' ∧ ctxErrShape e' ∧
          e'.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty⌝ ∗
        errorMsgIs e' go!"context canceled") := by
  iintro ⟨#Pctx, #He⟩
  ihave Hci : (context.isInit : IProp GF) $$ []
  · iapply context.isInit_access $$ Pctx
  iNamed Hci
  icases HCanceledCell with ⟨%x, #Hx, #Hcell⟩
  icombine He Hx gives %Heq
  subst Heq
  ihave #Hm : EtcdGrove.errMsgOk (GF := GF)
      ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩ $$ []
  · iunfold EtcdGrove.errMsgOk
    iexists go!"context canceled"
    iintro !> %Φ HΦ
    rw [method_unfold]
    wp_auto
    iexact HΦ
  have hl := errorString_leaf x
  have hty : go.GoType.PointerType _root_.Perennial.errors.errorString.ty ≠
      go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := by
    unfold go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty; nofun
  ihave ⟨%Hc, #Hs⟩ := client.clientErr_statusErrOk_of_leaf _ hl.2.1 hl.2.2
    ErrorStringNoGRPCStatus.noGRPCStatus hty hAs (by simp [clientErrTys]) ErrorStringLeaf.noFormat
    EtcdGrove.errorString_errorSig (go_etcd_io.etcd.cache.v3.stTypedErr_ptr _ hl.1) $$ Hm
  isplitr
  · ipureintro; exact ⟨nofun, Hc⟩
  iframe Hs
  isplitl []
  · iapply errCellOk_of_cell x _ (by simp [clientErrMsgs]) $$ Hcell
  -- (incomingof Part B) its message and shape
  iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  isplitl []
  · ipureintro
    exact ⟨rfl, ⟨hty, hl.2.2⟩, rfl⟩
  · iapply client.errorMsgIs_errorString $$ Hcell

/-- **A `channelContext` over a broadcast channel is a context the client takes** (see the file
header): `ctxOk` (its third case, `ctxErrs`: since premise fixes 5 also `Done()`, which returns
`sc`, whose done flag is `chanCd γi`'s closed flag) and `ctxErrClient`, at `chanCd γi`. -/
theorem chanCtx_ok
    [wait_sem : k8s_io.apimachinery.pkg.util.wait.Assumptions]
    (wp_Done : wait.channelContext.Done.spec (GF := GF) (hG := hG))
    (wp_Err : wait.channelContext.Err.spec (GF := GF) (hG := hG))
    (wp_Deadline : wait.channelContext.Deadline.spec (GF := GF) (hG := hG))
    (wp_Value : wait.channelContext.Value.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (sc : GoChan) (γs : ChanNames) (γi : BroadcastInternalNames) (Q : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apimachinery.pkg.util.wait ∗
      isBroadcastChanInternal sc γs γi Q ⊢
    ctxOk (chanCtxVal sc) (chanCd γi) ∗ ctxErrClient (chanCtxVal sc) (chanCd γi) := by
  iintro ⟨#Pw, #Hint⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  -- (premise fixes 5) `Done()` returns `stopCh`, a broadcast channel whose done flag is the
  -- descriptor's closed flag
  ihave #HDn : ctxDone (chanCtxVal sc) (chanCd γi) $$ []
  · unfold ctxDone
    iintro !> %Φ HΦ
    iapply (wp_Done sc) $$ [Pw]
    · iexact Pw
    inext
    iintro -
    iapply HΦ
    unfold ctxDoneCh
    iright
    iexists γs, γi, Q
    iframe Hint
    iintro !> Hdn
    iunfold context.ContextClosed
    iexact Hdn
  ihave #He : ctxErrsErr (chanCtxVal sc) (chanCd γi) $$ []
  · unfold ctxErrsErr
    iintro !> %cl %Φ Hcl HΦ
    iapply (wp_Err sc γs γi Q cl) $$ [Hcl]
    · iframe Pw Hint
      rcases cl with _ | _ | _ <;> dsimp only
      · itrivial
      · iunfold context.ContextClosed at Hcl; iexact Hcl
      · itrivial
    inext
    iintro %err Hr
    icases Hr with (%Hn | ⟨#Hc, #Hd⟩)
    · obtain ⟨rfl, hcl⟩ := Hn
      iapply HΦ
      · rcases cl with _ | _ | _ <;> dsimp only
        · simp only [↓reduceIte]; itrivial
        · exact absurd rfl hcl
        · simp only [↓reduceIte]; itrivial
      · ipureintro; exact ⟨hAs, fun ii h => by cases h⟩
      · iapply go_etcd_io.etcd.cache.v3.errCellOk_nil
      · ileft; ipureintro; rfl
    · ihave ⟨%Hne, #Hs, #Hcell, #Hmsg⟩ := canceledOk_of_init hAs err $$ [Pctx Hc]
      · iframe Pctx Hc
      iapply HΦ
      · rcases cl with _ | _ | _ <;> dsimp only
        · rw [ite_cond_eq_false _ _ (eq_false Hne.1)]; iunfold context.ContextClosed; iexact Hd
        · ipureintro; exact Hne.1
        · rw [ite_cond_eq_false _ _ (eq_false Hne.1)]; iunfold context.ContextClosed; iexact Hd
      · ipureintro; exact Hne.2
      · iexact Hcell
      · -- (incomingof Part B) `Error()` returns `"context canceled"`, of a context error's shape
        -- (pinE ctxerr) an `*errorString`: `channelContext.Err` returns `context.Canceled`
        -- (k8s.io/apimachinery `pkg/util/wait/wait.go`, `channelContext.Err`), `errors.New(...)`
        -- (go1.27.3 `context/context.go:168`)
        icases Hmsg with ⟨%e', %He', #Hm'⟩
        iright; iexists e', go!"context canceled"
        isplitl []
        · ipureintro
          exact ⟨He'.1, Or.inl rfl, He'.2.1, Or.inl He'.2.2⟩
        iframe Hs
        · iexact Hm'
  -- (premise fixes 8, N1) `Deadline()` returns `(zero, false)`
  ihave #HDl : ctxDeadline (chanCtxVal sc) $$ []
  · unfold ctxDeadline
    iintro !> %Φ HΦ
    iapply (wp_Deadline sc) $$ [Pw]
    · iexact Pw
    inext
    iintro %t -
    iapply HΦ
  -- (premise fixes 8, N2, N3) `Value(&cancelCtxKey)` is `nil`, and no `AfterFunc`
  ihave #HWc : ctxWithCancelOk (chanCtxVal sc) $$ []
  · iapply ctxWithCancelOk_raw
    · simp [_root_.Perennial.context.valueSpecialTypes,
        k8s_io.apimachinery.pkg.util.wait.channelContext.ty,
        _root_.Perennial.context.valueCtx.ty, _root_.Perennial.context.cancelCtx.ty,
        _root_.Perennial.context.withoutCancelCtx.ty, _root_.Perennial.context.timerCtx.ty,
        _root_.Perennial.context.backgroundCtx.ty, _root_.Perennial.context.todoCtx.ty]
    · go_type_set
    iapply context.valueAt_mono _ _ (· = GoInterface.nil)
    · intro v hv vi hvi; subst hv; cases hvi
    iapply chanCtx_valueNil wp_Value sc _ $$ Pw
  isplitr
  · iapply ctxOk_of_errs
    isplitl
    · unfold ctxErrs
      iframe HDn He HDl HWc
    · iapply chanCtx_outgoingCtxOkC wp_Value sc $$ Pw
  rw [ctxErrClient_eq_errs]; iexact He

end proofs


end EtcdGrove
end Perennial

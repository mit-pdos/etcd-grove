/-
**etcd's stream wrapper: its names and `WithCancel` with the child's location** (k8s 7f-4, B1's
revision of T-b; perheap 1b, 2026-11-18). Lean-first.

When a client requires a leader, `newStreamInterceptor` (fork `673da07c8f`
`server/etcdserver/api/v3rpc/interceptor.go:244`) hands the handler a `serverStreamWithCtx` whose
`Context()` is `newCancellableContext(ss.Context())`: a `*cancellableContext` `l` whose embedded
`Context` field holds `c1 = WithCancel(ci)`, a `*cancelCtx` whose `Context` field holds grpc's run
context `ci`. Its incoming metadata is `ci`'s by two proved laws over Perennial's chain:
`metadata.ctxInMD_cancel` (`Proof/context/LibKeysChain.lean`) and `v3rpc.ctxInMD_cc`
(`SrvCtxWeakLaws.lean`), composed in `v3rpc.ctxInMD_wrapper`. Until perheap 1b two axioms said it,
over the pure `metadata.incomingOf` (`incomingOf_cancelCtx`, `v3rpc.incomingOf_cancellableContext`),
refuted: `notes/axiom-review/incomingof.md`. Here: the wrapper's names and
`v3rpc.wp_WithCancel_cancelCtx` (from Perennial's `wp_WithCancelX`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Base
public import Proof.context.LibKeysChain
public import Perennial.Proof.context.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

section names
variable [GooseExts] [GoGlobalContext]

/-- The `Context` field of etcd's `*cancellableContext` `l` (its embedded context, set by
`newCancellableContext`'s composite literal and never written after). -/
abbrev v3rpc.ccField [GoSemanticsFunctions] (l : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext go!"Context" l

/-- The `*cancellableContext` `l` as a `context.Context`. -/
abbrev v3rpc.ccCtx (l : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty) #l

end names

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

variable [package_sem : _root_.Perennial.context.Assumptions]

open _root_.Perennial.context in
/-- **`WithCancel(parent)` with the child's location**, for a context `parent` whose errors `X` are context
errors: Perennial's `wp_WithCancelX` at the Done proposition `True`, the child also an `isContext`, and its
`Context` field and the values it takes from `parent` (for `v3rpc.ctxInMD_wrapper`). -/
theorem v3rpc.wp_WithCancel_cancelCtx (X : CtxErrs GF) (parent : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContextX X parent s ∗
        CtxErrs.sub X (CtxErrs.std (fun _ => True)) ∗ CtxErrs.hasCanceled X }}
      (App (Val (@! _root_.Perennial.context.WithCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c)
          #cancel);
        cancelSpec cancel γ' iprop(True) ∗
        isContext (interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c)
          { s with PDone := iprop(True), Done_gn := γ' } ∗
        ctxValueFrom parent
          (interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c) ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗
        isContextX X (interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c)
          { s with PDone := iprop(True), Done_gn := γ' } }} := by
  iintro %Φ ⟨#Hpkg, #Hctx, #Hstd, #HC⟩ HΦ
  ihave #Hpar := isContextX_isParentX X iprop(True) parent s $$ Hctx
  ihave #Hrefl := CtxErrs.sub_refl X
  iapply wp_WithCancelX X X iprop(True) parent s iprop(True) $$ [$Hpkg $Hpar $Hrefl $HC]
  iintro !> %c %γ %cancel ⟨#Hcancel, -, #Hf, #Hc, -⟩
  ihave #Hc' := isContextX_mono X X _ _ iprop(True) $$ Hrefl [] Hc
  · iintro !> -; itrivial
  ihave #Hs := isContextX_mono X (CtxErrs.std (fun _ => True)) _ _ iprop(True) $$ Hstd [] Hc
  · iintro !> -; itrivial
  iapply HΦ $$ %c
  isplitl []; · iexact Hcancel
  isplitl []
  · iapply isContext_isContextX_of sync.atomic.Value.wp_Load
    iframe #
  isplitl []; · iapply ctxValueFrom_cancel c parent; iexact Hf
  isplitl []; · iexact Hf
  iexact Hc'

end proofs

end EtcdGrove
end Perennial

/-
The server's internal lease-revocation context. Disabled authentication and
prefix errors preserve the background context. A successful assignment
adds one incoming token, preserving cancellation and the other library keys.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Proof.context.ReqKeys
public import Proof.context.LibKeysChain
public import Spec.google_golang_org.grpc.metadata.NewIncomingContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

/-- Facts needed when revoking an expired lease. -/
def rootCtx (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) : IProp GF :=
  iprop(context.isContext ctx cd ∗ context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗
    context.startTimeOk ctx ∗ ctxToken (.ok ctx) tok)

instance (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (tok : Option GoString) :
    Persistent (rootCtx ctx cd tok) := by unfold rootCtx; infer_instance

theorem rootCtx_bg (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.isContext ctx cd ∗
      context.ctxValueFrom context.backgroundCtxVal ctx ⊢ rootCtx ctx cd none := by
  iintro ⟨#Hp, #Hc, #Hf⟩
  ihave #Hl := context.libCtxOk_bgFrom ctx $$ [$Hp $Hf]
  ihave #Hs := spanCtxOk_bgFrom' ctx $$ [$Hp $Hf]
  ihave #Ht := startTimeOk_of_bgFrom ctx $$ [$Hp $Hf]
  iunfold rootCtx; iframe Hc Hl Hs Ht
  rw [← show mdTokenOf none = none from rfl]
  iapply ctxToken_of_ctxInMD ctx none
  iapply metadata.ctxInMD_from context.backgroundCtxVal ctx
  iframe Hf
  iapply metadata.ctxInMD_background

abbrev rootMD (t : GoString) : GoString → Option (List GoString) :=
  fun k => if k = go!"token" then some [t] else none

abbrev rootCtxAt (q : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType context.valueCtx.ty) #q

def rootFields (ctx : GoInterfaceOk) (q : Loc) (v : GoInterface) : IProp GF :=
  iprop(context.vctxField q ↦□ (GoInterface.ok ctx) ∗
    structFieldRef context.valueCtx go!"key" q ↦□ metadata.mdIncomingKeyAny ∗
    structFieldRef context.valueCtx go!"val" q ↦□ v)

instance rootFields_persistent (ctx : GoInterfaceOk) (q : Loc) (v : GoInterface) :
    Persistent (rootFields (GF := GF) ctx q v) := by unfold rootFields; infer_instance

theorem root_incoming (ctx : GoInterfaceOk) (q : Loc) (v : GoInterface) (t : GoString) :
    rootFields ctx q v ∗ metadata.transportMDRaw (GF := GF) v (rootMD t) ⊢
      metadata.ctxInMD (rootCtxAt q) (some (rootMD t)) := by
  iintro ⟨#H, #Hm⟩
  iunfold rootFields at H
  icases H with ⟨#Hf, #Hk, #Hv⟩
  unfold metadata.ctxInMD
  iexists v
  isplitl []
  · iapply context.ctxValue_valueCtx q ctx metadata.mdIncomingKeyAny v
    iframe #
    isplitl []
    · unfold context.keyEqOk
      iintro !> %ki %kk %Φ %h HΦ
      obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
        simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
        simp only [decide_true] <;> wp_auto <;> iexact HΦ
    · simp only [↓reduceIte]
      ipureintro; trivial
  unfold metadata.incomingHeld
  iright; iexists rootMD t
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro k vs h
    unfold rootMD at h
    split at h
    · obtain rfl := Option.some.inj h; simp
    · cases h
  · iintro !>; iexact Hm

theorem root_value_nil (ctx : GoInterfaceOk) (q : Loc) (v : GoInterface)
    (k : GoInterfaceOk) (hk : context.notIntPtrKey (.ok k))
    (hne : k.ty ≠ google_golang_org.grpc.metadata.mdIncomingKey.ty) :
    rootFields (GF := GF) ctx q v ∗ context.ctxValueFrom context.backgroundCtxVal ctx ⊢
      context.ctxValue (rootCtxAt q) (.ok k) (· = GoInterface.nil) := by
  iintro ⟨#H, #Hval⟩
  iunfold rootFields at H
  icases H with ⟨#Hf, #Hk, #Hv⟩
  have h : GoInterface.ok k ≠ metadata.mdIncomingKeyAny := by
    intro heq; exact hne (congrArg GoInterfaceOk.ty (GoInterface.ok.inj heq))
  iapply context.ctxValue_valueCtx q ctx metadata.mdIncomingKeyAny v
  iframe #
  isplitl []
  · iapply context.keyEqOk_of_ty_ne
    intro ki kk h1 h2
    simp only [GoInterface.ok.injEq] at h1 h2
    subst h1; subst h2; exact hne
  · simp only [h, ↓reduceIte]
    unfold context.ctxValueFrom
    iapply Hval
    · ipureintro; exact hk
    iapply context.ctxValue_background

theorem rootCtx_token (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (q : Loc)
    (v : GoInterface) (t : GoString) (h : tokShape t) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.isContext ctx cd ∗
      context.innerCancelCtx ctx cd ∗ context.ctxValueFrom context.backgroundCtxVal ctx ∗
      rootFields ctx q v ∗ metadata.transportMDRaw v (rootMD t) ⊢
      rootCtx (rootCtxAt q) cd (some t) := by
  iintro ⟨#Hp, #Hc, #Hi, #Hval, #H, #Hm⟩
  ihave #Hin := root_incoming ctx q v t $$ [$H $Hm]
  ihave #Ho : context.ctxValue (rootCtxAt q) metadata.mdOutgoingKeyAny (· = GoInterface.nil) $$ []
  · iapply root_value_nil ctx q v _ metadata.mdOutgoingKey_notIntPtr (by
      simp [google_golang_org.grpc.metadata.mdOutgoingKey.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty])
    iframe #
  ihave #Hpeer : context.ctxValue (rootCtxAt q) peer.peerKeyAny (· = GoInterface.nil) $$ []
  · iapply root_value_nil ctx q v _ (context.libKeys_notIntPtr peer.peerKeyAny (by simp)) (by
      simp [google_golang_org.grpc.peer.peerKey.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty])
    iframe #
  ihave #Hspan : context.ctxValue (rootCtxAt q) trace.spanKeyVal (· = GoInterface.nil) $$ []
  · iapply root_value_nil ctx q v _ (context.libKeys_notIntPtr trace.spanKeyVal (by simp)) (by
      simp [go_opentelemetry_io.otel.trace.traceContextKeyType.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty])
    iframe #
  ihave #Ht : context.ctxValue (rootCtxAt q) startTimeKeyAny (· = GoInterface.nil) $$ []
  · iapply root_value_nil ctx q v _ startTimeKeyAny_notIntPtr (by
      simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, google_golang_org.grpc.metadata.mdIncomingKey.ty])
    iframe #
  iunfold rootFields at H
  icases H with ⟨#Hf, #Hk, #Hv⟩
  ihave ⟨#Hctx, -⟩ := context.isContext_valueCtx_notIntPtr q ctx _ v cd
    metadata.mdIncomingKey_notIntPtr $$ [$Hp $Hc $Hi $Hf $Hk $Hv]
  unfold rootCtx
  isplitl []
  · iexact Hctx
  isplitl []
  · unfold context.libCtxOk metadata.incomingCtxOk metadata.outgoingCtxOk peer.peerCtxOk
      trace.spanValOk
    isplitl []
    · iexists some (rootMD t); iexact Hin
    isplitl []
    · iexists GoInterface.nil, none
      isplitl []
      · iapply context.valueAt_of_ctxValue; iframe Hp Ho
      iapply metadata.outgoingHeld_nil
    isplitl []
    · iexists GoInterface.nil
      isplitl []
      · iapply context.valueAt_of_ctxValue; iframe Hp Hpeer
      iapply peer.peerHeld_nil
    iapply context.valueAt_mono _ _ (· = GoInterface.nil)
    · intro x hx; left; exact hx
    iapply context.valueAt_of_ctxValue; iframe Hp Hspan
  isplitl []
  · iapply trace.spanCtxOk_of_spanCtxOkC
    iframe Hp
    unfold trace.spanCtxOkC
    iexists (· = GoInterface.nil)
    isplitl []
    · iintro !> %u %hu; ileft; ipureintro; exact hu
    iexact Hspan
  isplitl []
  · iapply startTimeOk_of_ctxValue _ (· = GoInterface.nil) (fun u hu => Or.inl hu)
    iframe Hp Ht
  have ht : mdTokenOf (some (rootMD t)) = some t := by
    simp [mdTokenOf, rootMD, tokShape_trimBearer t h]
  rw [← ht]
  iapply ctxToken_of_ctxInMD _ _ $$ Hin

end auth
end EtcdGrove
end Perennial

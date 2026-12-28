/-
`context.WithCancel(&valCtx{inctx})` (etcd's never-done parent of the watch client's stream context)
returns a cancellable context and its `cancel`: proved since 2026-12-28 over Perennial's `WithCancel` for a
parent of unknown type (`isForeignParentX`); until then a trust-boundary axiom. Since 2026-11-04 (W1 of
Q1 (b), `notes/k8s-compactor-plan.md`, the user's approval) for any `inctx` the watch takes
(`watchCtx`), not only a model one: `valCtx.Done()` is etcd's own `valCtxCh` and never reads
`inctx`, and `parentCancelCtx(&valCtx{inctx})` calls `inctx.Value(&cancelCtxKey)` (promoted; go1.27.3
`context.go:388`) and fails: that call returns (`watchCtx`'s `"#HCC"`), and a `*cancelCtx` it returns
is a valid one (`isCancelCtxAny`, not a typed nil, which `p.done.Load()` would dereference), whose
`done` is other than `valCtxCh`; so Go's `propagateCancel` takes the same goroutine branch; `inctx`
reaches the result only through `Value` (the outgoing metadata, `metadata.outMD`).
(Corrected by the context sweep's fixes, 2026-11-13, decided by etcd-grove-81,
`notes/ctx-sweep-fixes.md`: until then `watchCtx` had no `"#HCC"` and this justification said
`parentCancelCtx` fails "whatever `inctx` is", overlooking the `Value` call; a context whose `Value`
panics at `&cancelCtxKey`, or answers a typed-nil `*cancelCtx`, met the premise and made `WithCancel`
panic, `examples/premisefix/watchctx`.)
-/
module

public import Spec.context.WithCancelValCtx
public import Proof.context.LibKeysChain
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.context.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- A result of `Value(&cancelCtxKey)` as `isContext` describes it, as a foreign parent's. -/
theorem context.foundCancelCtxX_of_any (v : GoInterface) :
    _root_.Perennial.context.isCancelCtxAny (GF := GF) v ⊢
      _root_.Perennial.context.foundCancelCtxX (_root_.Perennial.context.CtxErrs.std (fun _ => True))
        iprop(True) v := by
  iintro #H
  unfold _root_.Perennial.context.foundCancelCtxX _root_.Perennial.context.isCancelCtxAny
  cases v with
  | nil => itrivial
  | ok ii =>
    dsimp only
    split
    · icases H with ⟨%c, %hc, #Hc⟩
      iunfold _root_.Perennial.context.isCancelCtx at Hc
      iunfold _root_.Perennial.context.isCancelCtxOf at Hc
      icases Hc with ⟨%γp, %Pp, %Xp, #Hc, #Hs⟩
      iexists c, γp, Pp, Xp
      iframe #
      isplitl []
      · ipureintro; exact hc
      · imodintro; iintro -; itrivial
    · itrivial

/-- **`&valCtx{inctx}` as the parent of a context** (Perennial's `isForeignParentX`): its `Done()` is
`valCtxCh`, which nobody closes (`clientv3Init`), its `Deadline()` reports none, and its `Value` is
`inctx`'s (promoted), which `watchCtx` describes at `&cancelCtxKey`. -/
theorem context.valCtx_isForeignParent [go_etcd_io.etcd.client.v3.Assumptions] (p : Loc)
    (inctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      p ↦□ (go_etcd_io.etcd.client.v3.valCtx.mk (interface.ok inctx)) ∗
      EtcdGrove.context.watchCtx inctx cs ⊢
      ∃ γ : context.ContextNames,
        _root_.Perennial.context.isForeignParentX (_root_.Perennial.context.CtxErrs.std (fun _ => True))
          (interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) #p)
          { Values := ∅, Deadline := none, Done_gn := γ, PDone := iprop(True) } := by
  iintro ⟨#Hpkg, #Hp, #Hw⟩
  ihave Hi : (go_etcd_io.etcd.cache.v3.clientv3Init : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, ⟨%ch, %t, %d, #Hnever, #Hch, #Ht, -⟩, -⟩
  icases _root_.Perennial.context.isNeverDoneCh_done ch $$ Hnever with ⟨%γ, %γch, #Hdone, #Hopen⟩
  iexists γ
  unfold _root_.Perennial.context.isForeignParentX
  isplitl []
  · unfold _root_.Perennial.context.deadlineSpec
    imodintro
    iintro %Φ - HΦ
    dsimp only [interface.mk]
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
    ipureintro; trivial
  isplitl []
  · unfold _root_.Perennial.context.doneSpec
    imodintro
    iintro %Φ - HΦ
    dsimp only [interface.mk]
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ $$ %ch %γch
    iapply Hdone
  isplitl []
  · unfold _root_.Perennial.context.errDoneSpec
    imodintro
    iintro %Φ Hcl -
    iexfalso
    iapply Hopen $$ Hcl
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    dsimp only [interface.mk]
    iStructNamed Hp
    rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) (m := go!"Value")]
    wp_auto
    ihave #HV := EtcdGrove.context.watchCtx_cancelCtxKey inctx cs $$ Hw
    iapply HV
    · itrivial
    inext
    iintro %v #Hv
    iapply HΦ
    iapply context.foundCancelCtxX_of_any $$ Hv
  isplitl []
  · ipureintro
    refine ⟨?_, ?_⟩
    · simp [interface.mk, go_etcd_io.etcd.client.v3.valCtx.ty, _root_.Perennial.context.stopCtx.ty]
    · dsimp only [interface.mk]; go_type_set
  · unfold _root_.Perennial.context.CtxErrs.std
    imodintro
    iintro %e -
    itrivial

/-- **`context.WithCancel(&valCtx{inctx})`, with the new context's `Context` field**, over Perennial's
`WithCancel` for a parent of unknown type (`wp_WithCancel_foreign`). A trust-boundary axiom until
2026-12-28. -/
theorem context.WithCancelValCtx.wp_core [_root_.Perennial.context.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] :
  ∀ (p : Loc) (inctx : GoInterfaceOk) (cs : context.ContextDesc (IProp GF))
    (md : Option (GoString → Option (List GoString))),
  {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      p ↦□ (go_etcd_io.etcd.client.v3.valCtx.mk (interface.ok inctx)) ∗
      EtcdGrove.context.watchCtx inctx cs ∗ metadata.outMD inctx md }}
    (App (Val (@! _root_.Perennial.context.WithCancel))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) #p)))
  {{ (ctx' : GoInterfaceOk) (γ' : context.ContextNames) (cancel : GoFunc),
      RET (PairV #(interface.ok ctx') #cancel);
      ⌜ctx'.ty = go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty⌝ ∗
      context.cancelSpec cancel γ' iprop(True) ∗
      context.isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } ∗
      (∃ c : Loc, ⌜ctx' = interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c⌝ ∗
        _root_.Perennial.context.ctxField c ↦□
          (GoInterface.ok (interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) #p))) }} := by
  intro p inctx cs md
  iintro %Φ ⟨#Hpkg, #Hpkgc, #Hp, #Hw, -⟩ HΦ
  icases context.valCtx_isForeignParent p inctx cs $$ [$Hpkgc $Hp $Hw] with ⟨%γ, #Hpar⟩
  iapply (_root_.Perennial.context.wp_WithCancel_foreign
    (_root_.Perennial.context.CtxErrs.std (fun _ => True))
    (_root_.Perennial.context.CtxErrs.std (fun _ => True)) _ _ iprop(True)) $$ []
  · iframe #
    isplitl []
    · iapply _root_.Perennial.context.CtxErrs.sub_refl
    · iapply _root_.Perennial.context.CtxErrs.stdAll_hasCanceled $$ Hpkg
  inext
  iintro %c %γ' %cancel ⟨Hcancel, -, #Hf, #Hctx⟩
  iapply HΦ $$ %(interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c) %γ' %cancel
  isplitl []
  · ipureintro; rfl
  iframe Hcancel
  isplitl []
  · ihave #Hc := _root_.Perennial.context.isContext_isContextX_of _root_.Perennial.sync.atomic.Value.wp_Load _ _ $$ [$Hpkg $Hctx]
    iapply _root_.Perennial.context.isContext_weaken _ _ iprop(True) $$ [] Hc
    imodintro; iintro -; itrivial
  · iexists c
    iframe #
    ipureintro; rfl

/-- `valCtx`'s promoted `Value` is its embedded context's (go: `valCtx` embeds `context.Context` and
declares no `Value`): `&valCtx{inctx}` has `inctx`'s outgoing metadata, in the chain form. -/
theorem context.valCtx_outMD [go_etcd_io.etcd.client.v3.Assumptions] (p : Loc) (inctx : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      p ↦□ (go_etcd_io.etcd.client.v3.valCtx.mk (interface.ok inctx)) ∗
      metadata.outMD inctx md ⊢
      metadata.outMD (interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) #p) md := by
  iintro ⟨#Hpkg, #Hp, #Hmd⟩
  unfold metadata.outMD
  icases Hmd with ⟨%v, #Hv, #Hh⟩
  iexists v
  iframe Hh
  iapply _root_.Perennial.context.ctxValue_other
  · simp [_root_.Perennial.context.valueSpecialTypes, go_etcd_io.etcd.client.v3.valCtx.ty,
      _root_.Perennial.context.valueCtx.ty, _root_.Perennial.context.cancelCtx.ty,
      _root_.Perennial.context.withoutCancelCtx.ty, _root_.Perennial.context.timerCtx.ty,
      _root_.Perennial.context.backgroundCtx.ty, _root_.Perennial.context.todoCtx.ty]
  imodintro
  iintro %Φ HΦ
  dsimp only [interface.mk]
  iStructNamed Hp
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) (m := go!"Value")]
  wp_auto
  wp_apply (_root_.Perennial.context.ctxValue_Value inctx metadata.mdOutgoingKeyAny (· = v)) as %w %hw
  · iframe #
  iapply HΦ
  ipureintro; exact hw

/-- `context.WithCancelValCtx.spec` from `wp_core`: the outgoing metadata from the new
`*cancelCtx`'s `Context` field (`ctxValue_cancel`, then `context.valCtx_outMD`). -/
theorem context.WithCancelValCtx.wp_proof [_root_.Perennial.context.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] :
    context.WithCancelValCtx.spec (GF := GF) (hG := hG) := by
  intro p inctx cs md
  iintro %Φ Hpre HΦ
  icases Hpre with ⟨#Hpkg, #Hpkgc, #Hp, #Hw, #Hmd⟩
  iapply (context.WithCancelValCtx.wp_core p inctx cs md) $$ [] 
  · iframe #
  inext
  iintro %ctx' %γ' %cancel ⟨%hty, Hcancel, #Hctx, %c, %hc, #Hf⟩
  iapply HΦ
  ihave #Hmd' : metadata.outMD ctx' md $$ []
  · subst hc
    ihave #Hv := context.valCtx_outMD p inctx md $$ [$Hpkg $Hp $Hmd]
    iunfold metadata.outMD at Hv
    iunfold metadata.outMD
    icases Hv with ⟨%v, #Hv, #Hh⟩
    iexists v
    iframe Hh
    iapply _root_.Perennial.context.ctxValue_cancel c _ _ _ metadata.mdOutgoingKey_notIntPtr
    iframe #
  iframe %hty
  iframe Hcancel
  iframe #
  iapply metadata.outgoingCtxOkC_of_outMD
  iexact Hmd'


end proof

end EtcdGrove
end Perennial

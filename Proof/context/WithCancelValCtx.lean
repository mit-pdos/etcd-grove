/-
The trust boundary: `context.WithCancel(&valCtx{inctx})` (etcd's never-done parent of the watch
client's stream context) returns a cancellable context and its `cancel` (Perennial proves
`WithCancel` for a `*cancelCtx`-chain parent only; see the spec's file). Since 2026-11-04 (W1 of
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

/-- (TRUSTED) **`context.WithCancel(&valCtx{inctx})`, with the new context's `Context` field** (#94 `dyn`,
pinS ctx, 2026-12-16): `context.WithCancelValCtx.spec` with its outgoing metadata (`metadata.outMD ctx' md
∗ metadata.outgoingCtxOkC ctx'`) replaced by what the code does: `ctx'` is `withCancel`'s
`c := &cancelCtx{}` (go1.27.3 `src/context/context.go:278`), and `c.propagateCancel(parent, c)` writes
`c.Context = parent` first (`:477`; its goroutine branch does not write it again), `parent` being the
`*valCtx` `p`. The metadata is then a theorem (`context.WithCancelValCtx.wp_proof`, below, over
Perennial's chain: the `*cancelCtx` link, then `valCtx`'s promoted `Value`, which is `inctx`'s): the
old statement claimed it of the root of `inctx`'s chain (a context of a type nothing fixes), which it only
passes on. The rest is the old axiom's (see the spec's docstring for why it is faithful). -/
axiom context.WithCancelValCtx.wp_core [_root_.Perennial.context.Assumptions] :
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
          (GoInterface.ok (interface.mk (go.GoType.PointerType go_etcd_io.etcd.client.v3.valCtx.ty) #p))) }}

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

/-- `context.WithCancelValCtx.spec` from the core axiom: the outgoing metadata from the new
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

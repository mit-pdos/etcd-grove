/-
**`context.Background()` is a context the client's watch takes** (`watchCtx`): its `Done()` is nil (`doneOrNil`), its `Err()`
nil, its `Value()` nil at every key, and it has no outgoing metadata. `v3discovery`'s `waitPeers` watches under it.
Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.context.WatchCtx
public import Perennial.Proof.context.BackgroundCtx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace context

open Iris Iris.BI Iris.ProofMode _root_.Perennial.context

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **`Background()` is a context the watch takes**, at a description that is never done. -/
theorem watchCtx_background :
    ⊢ |==> ∃ s : ContextDesc (IProp GF), watchCtx (GF := GF) backgroundCtxVal s := by
  imod dghostVar_alloc (GF := GF) false with ⟨%γc, Hc⟩
  imod dghostVar_persist $$ Hc with #Hc
  imodintro
  iexists { Values := ∅, Deadline := none, Done_gn := ⟨γc, γc⟩, PDone := iprop(True) }
  unfold watchCtx
  isplitr
  · iintro !> %Φ - HΦ
    iapply wp_background_Done
    · itrivial
    inext
    iintro -
    iapply HΦ
    unfold doneOrNil
    ileft; ipureintro; rfl
  isplitr
  · iintro %cl !> %Φ Hcl HΦ
    cases cl with
    | Done =>
      iexfalso
      iunfold ContextClosed at Hcl
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Hc Hcl
      cases h
    | _ =>
      wp_method_call
      wp_auto
      wp_method_call
      wp_auto
      iapply HΦ
      · simp only [↓reduceIte]; itrivial
      · simp only [↓reduceIte]; itrivial
  isplitr
  · iapply metadata.outgoingCtxOkC_of_outMD
    iapply metadata.outMD_background
  · iintro !> %Φ - HΦ
    wp_method_call
    wp_auto
    wp_method_call
    wp_auto
    iapply HΦ
    simp only [isCancelCtxAny]
    itrivial

end defs

end context
end EtcdGrove
end Perennial

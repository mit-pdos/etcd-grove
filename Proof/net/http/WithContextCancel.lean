/-
**`r.WithContext(ctx)` with the copy's `Cancel` field lent** (#99, helper "http", 2026-12-19): the statement
`WithContextCancel_spec` and its proof from `Request.WithContext.wp_proofImplOk` (whose post lends the copy's `Cancel`
field once, so that a client can install its context's `Done` channel there, `cancelFromDone`, as
`etcdserver.HashByRev`'s `req.Cancel = ctx.Done()` does), at the method the `Assumptions` pin. No new trusted text:
`WithContext_spec` (`Request.WithContext.wp_proof`) is this with the field closed unchanged. Lean-first.
-/
module

public import Proof.net.http.AxiomsCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`r.WithContext(ctx)`, its copy's `Cancel` lent** (see the file header): the copy's body stream and context,
its header map (`R.hdr`, canonical), its `Cancel` field, and the right to close the copy (`reqRest`) once
`Cancel` holds its old value or the context's `Done` channel. -/
def WithContextCancel_spec : Prop :=
  ∀ (r : Loc) (R : HReq) (K : Body) (ctx : GoInterfaceOk),
    ⊢ {{ reqOwn (GF := GF) r R ∗ reqStream r K }}
        (App (Val (r @!! go.GoType.PointerType _root_.Perennial.net.http.Request.ty @!! go!"WithContext"))
          (Val #(GoInterface.ok ctx)))
      {{ (r' : Loc), RET #r';
          reqStream r' K ∗ reqCtx r' ctx ∗
          ∃ (hm : Loc) (old : GoChan),
            reqF go!"Header" r' ↦□ hm ∗ hdrOwn hm R.hdr ∗ ⌜hdrsCanon R.hdr⌝ ∗
            reqF go!"Cancel" r' ↦ old ∗
            (∀ ch : GoChan, reqF go!"Cancel" r' ↦ ch -∗
              (⌜ch = old⌝ ∨ cancelFromDone ctx ch) -∗
              |==> reqRest r' R) }}

end spec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [_root_.Perennial.net.http.Assumptions]

/-- `WithContextCancel_spec` from `Request.WithContext.wp_proofImplOk`, at the method's body. -/
theorem Request.WithContext.wp_proofCancel : WithContextCancel_spec (GF := GF) := by
  intro r R K ctx
  iintro %Φ !> Hpre HΦ
  wp_method_call
  wp_apply (Request.WithContext.wp_proofImplOk r R K ctx) $$ [Hpre] as %r' ⟨Hs, Hctx, %hm, %old, #Hf, Hhdr, %hc, Hcan, Hclose⟩
  · rw [reqOwnP_lit, reqStreamP_lit]; iexact Hpre
  iapply HΦ
  rw [reqStreamP_lit, reqCtxP_lit]
  iframe Hs Hctx
  iexists hm, old
  iframe Hf Hhdr Hcan
  isplitr
  · ipureintro; exact hc
  iintro %ch Hc Hor
  rw [← reqRestP_lit]
  iapply Hclose $$ Hc Hor

end proof

end http
end EtcdGrove
end Perennial

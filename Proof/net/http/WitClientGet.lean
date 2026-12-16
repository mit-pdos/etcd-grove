/-
**The interpreted error predicates, and `Client.Get`'s witness** (etcd-grove#94 pinH H1v, 2026-12-16; consistency-only,
`Interp.lean`): what `netErrP`/`transportErrP` at the interpreted record `httpPredsInterp` say of the model error
`deErr` (`InterpErr.lean`), and the witness of `http.ClientGet_implOk` (`AxiomsCore.lean`), whose model fails with the
dial's error: go1.27.3 `Client.Get` returns `(nil, err)`, `err` the `*url.Error` wrapping the transport's error
(`client.go:609-751`, `uerr`; the transport's `RoundTrip` returns the dial's error, `transport.go:714-718`); the model
returns the dial's error itself (what the axiom states of the error, `errStrOk`, holds of both). Light on purpose
(the interpretations and `AxiomsCore` only), so that `Axioms.lean` can import it; `WitErr.lean` and `WitTransport.lean`
build on it. Untrusted; the model is never run.
-/
module

public import Proof.net.http.InterpAll
public import Proof.net.http.AxiomsCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open scoped http

section models
variable [GooseExts] [GoGlobalContext]

/-- The model's failed request: `(nil, deErr)`, as a `(*Response, error)` pair. -/
def http.failedRespV : val := PairV #(null : Loc) #http.deErr

/-- `(*Client).Get`'s and `(*Client).Do`'s model (receiver, URL or request): `(nil, deErr)`. -/
def http.clientFailModel : val := LamV "c" (Lam "x" (Val http.failedRespV))

end models

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- An interpreted `netErr` is of `deadlineExceededError`'s type. -/
theorem http.netErrP_interp_ty (e : GoInterface) :
    http.netErrP (httpPredsInterp : http.HttpPreds GF) e ⊢
      ⌜∃ ii : GoInterfaceOk, e = GoInterface.ok ii ∧ ii.ty = _root_.Perennial.context.deadlineExceededError.ty⌝ := by
  unfold http.netErrP
  dsimp only
  unfold http.netErrRaw.interp
  iintro #H
  iapply http.modelErr_ty
  iexact H

/-- An interpreted `transportErr` is of `deadlineExceededError`'s type. -/
theorem http.transportErrP_interp_ty (ctx : GoInterfaceOk) (e : GoInterface) :
    http.transportErrP (httpPredsInterp : http.HttpPreds GF) ctx e ⊢
      ⌜∃ ii : GoInterfaceOk, e = GoInterface.ok ii ∧ ii.ty = _root_.Perennial.context.deadlineExceededError.ty⌝ := by
  unfold http.transportErrP
  dsimp only
  unfold http.transportErrRaw.interp
  iintro #H
  iapply http.modelErr_ty
  iexact H

/-- The model error is an interpreted `netErr`. -/
theorem http.netErrP_interp_deErr : ⊢ http.netErrP (httpPredsInterp : http.HttpPreds GF) http.deErr := by
  unfold http.netErrP
  dsimp only
  unfold http.netErrRaw.interp
  imodintro
  iapply http.modelErr_deErr

/-- The model error is an interpreted `transportErr`. -/
theorem http.transportErrP_interp_deErr (ctx : GoInterfaceOk) :
    ⊢ http.transportErrP (httpPredsInterp : http.HttpPreds GF) ctx http.deErr := by
  unfold http.transportErrP
  dsimp only
  unfold http.transportErrRaw.interp
  imodintro
  iapply http.modelErr_deErr

variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- **`http.ClientGet_implOk` under the shared reading**, of the model `http.clientFailModel`: `Get` fails with the
dial's error. -/
theorem http.ClientGet_implOk_witness [_root_.Perennial.net.http.Assumptions] (H : http.HttpNet GF) :
    http.ClientGet_implSpecP http.clientFailModel (httpPredsInterp : http.HttpPreds GF) H := by
  intro c rt ti tmo cr a path _ _ _ _ _ _
  iintro %Φ !> - HΦ
  unfold http.clientFailModel http.failedRespV
  wp_auto
  iapply HΦ
  ileft
  isplitr
  · ipureintro; exact http.deErr_ne_nil
  iapply http.errStrOk_deErr

end lemmas

end EtcdGrove
end Perennial

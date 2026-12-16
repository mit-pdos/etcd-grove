/-
**Witnesses of component-base tracing's `implOk` axioms** (etcd-grove#94 N9a, 2026-12-15): `X.implSpec` of a
concrete model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006). The span methods'
models return; `Start`'s returns the context it was given (whose `ctxOk`, `ctxErrClient`, `k8sCtxOk` and
`ctxNeverDone` are then the post's) and a fresh zero `Span` (non-nil).
-/
module

public import Proof.k8s_io.component_base.tracing.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.component_base.tracing.Assumptions]

/-- `Start`'s model: the context it was given, and a fresh zero `Span`. -/
theorem tracing.Start.implOk_witness :
    tracing.Start.implSpec (GF := GF) (hG := hG)
      (LamV "ctx" (Lam "name" (Lam "attrs"
        (Let "sp" (App (Val (GoInstruction (GoAlloc k8s_io.component_base.tracing.Span.ty)))
            (App (Val (GoInstruction (GoZeroVal k8s_io.component_base.tracing.Span.ty))) (Val #())))
          (Pair (Var "ctx") (Var "sp")))))) := by
  intro ci cd name attrs
  wp_start as ⟨Hok, Herr, Hk⟩
  wp_alloc sp as Hsp
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hsp
  wp_auto
  iapply HΦ
  iframe Hok Herr Hk
  isplitr
  · ipureintro; exact Hnn
  imodintro
  iintro H
  iexact H

/-- `(*Span).AddEvent`'s model: it returns. -/
theorem tracing.Span.AddEvent.implOk_witness :
    tracing.Span.AddEvent.implSpec (GF := GF) (hG := hG) (λ: "sp", λ: "name", λ: "attrs", #() : val) := by
  intro sp name attrs
  wp_start
  iapply HΦ
  itrivial

/-- `(*Span).End`'s model: it returns. -/
theorem tracing.Span.End.implOk_witness :
    tracing.Span.End.implSpec (GF := GF) (hG := hG) (λ: "sp", λ: "d", #() : val) := by
  intro sp d
  wp_start
  iapply HΦ
  itrivial

end witnesses

end EtcdGrove
end Perennial

/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/Get.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Get
public import Spec.go_opentelemetry_io.otel.trace.SpanFromContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]

-- The fresh empty trace `Get` returns when the context carries none (since etcd-io/etcd#22774
-- `&Trace{isEmpty: true, span: trace.SpanFromContext(ctx)}`), from the context's span fact.
set_option hygiene false in
/-- (as above) -/
local macro "get_fresh" : tactic => `(tactic| (
  icases Hsv with (%Hsome | #Hsv)
  · simp at Hsome
  (try wp_auto)
  wp_apply hSFC ctx $$ [] as %sp %Hsp
  · iframe #; (try iPkgInit)
  (try wp_auto)
  irename «$r0» => Ht
  generalize «$r0_ptr» = t at *
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ht
  (try wp_auto)
  iapply HΦ
  isplitr
  · ipureintro; exact Hnn
  iunfold traceutil.ownTrace
  iexists _, []
  iframe Ht
  isplitl []
  · iapply traceutil.ownFields_nil
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · iapply ownSliceCap_nil
  isplitl []
  · iapply BigSepL.bigSepL_nil.2
    iempintro
  isplitr
  · ipureintro; rfl
  isplitl []
  · iapply zapLoggerOrNil_null
  ipureintro; right; exact Hsp))

theorem traceutil.Get.wp_proof
    (hSFC : trace.SpanFromContext.specOtel (GF := GF) (hG := hG)) :
    traceutil.Get.spec (GF := GF) (hG := hG) := by
  intro ctx o
  wp_start as ⟨#Hctx, Hsv⟩
  wp_auto
  wp_bind (App (Val #(methods ctx.ty go!"Value" ctx.v)) _)
  iunfold traceutil.ctxTraceIs at Hctx
  iapply Hctx
  inext
  iintro %v %Hv
  cases o with
  | some t =>
    obtain ⟨Htn, rfl⟩ := Hv
    wp_auto
    rw [decide_eq_false Htn]
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact ⟨Htn, rfl⟩
  | none =>
    rcases Hv with rfl | ⟨ii, rfl, Hii⟩
    · wp_auto
      get_fresh
    · wp_auto
      by_cases hty : ii.ty = go.GoType.PointerType traceutil.Trace.ty
      · have hv : ii.v = #(null : Loc) := by
          rcases Hii with h | h
          · exact absurd hty h
          · exact h
        simp only [hty, hv, ↓reduceIte, _root_.decide_true]
        wp_auto
        get_fresh
      · simp only [hty, ↓reduceIte, decide_false]
        wp_auto
        get_fresh

end proof

end EtcdGrove
end Perennial

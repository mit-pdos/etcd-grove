/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/Trace__Step.lean`. Lean-first (no Rocq counterpart); unit P1b (2026-10-14).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Step
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.fieldsToAttributes
public import Spec.go_opentelemetry_io.otel.trace.WithAttributes
public import Proof.go_opentelemetry_io.otel.trace.OtelSpanM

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

set_option hygiene false in
/-- The trace with the new step, owned again. -/
local macro "step_close" h:term : tactic => `(tactic| (
  iapply HΦ
  iunfold traceutil.ownTrace
  iexists _, _
  (try simp only)
  iframe Ht Hfs Hss Hcap
  isplitl [Hsf Hf]
  · iapply BigSepL.bigSepL_snoc.2
    iframe
  (try iframe Hlz)
  ipureintro; exact ⟨He, $h⟩))

theorem traceutil.Trace.Step.wp_proof
    (hFA : traceutil.fieldsToAttributes.spec (GF := GF) (hG := hG))
    (hWA : trace.WithAttributes.spec (GF := GF) (hG := hG)) :
    traceutil.Trace.Step.spec (GF := GF) (hG := hG) := by
  intro t e msg fields
  wp_start as ⟨Ht, Hf⟩
  iunfold traceutil.ownTrace at Ht
  icases Ht with ⟨%v, %ss, Ht, Hfs, Hss, Hcap, Hsf, %He, #Hlz, %Hspk⟩
  wp_auto
  cases hd : v.stepDisabled'
  · wp_auto
    wp_apply time.wp_Now as %now -
    wp_apply wp_slice_literal (V := traceutil.step)
      [({ time' := now, msg' := msg, fields' := fields, isSubTraceStart' := false, isSubTraceEnd' := false } : traceutil.step)]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    (try wp_auto)
    wp_apply wp_slice_append (V := traceutil.step) _ _ _ _ _ $$ [$Hss $Hcap $Hsl2]
      as %sl3 ⟨Hss, Hcap, -⟩
    (try wp_auto)
    -- (etcd-io/etcd#22774) `if t.span != nil && t.span.IsRecording() { t.span.AddEvent(...) }`
    rcases Hspk with Hsn | Hso
    · rw [Hsn]
      wp_auto
      step_close (Or.inl rfl)
    · ihave #HM := trace.otelSpan_methods (GF := GF) _ Hso
      iunfold trace.otelSpanM at HM
      icases HM with ⟨%si, %Hsi, -, #HAE, -, #HIR, -⟩
      have Hso' : traceutil.spanOk (GoInterface.ok si) := Or.inr (Hsi ▸ Hso)
      rw [Hsi]
      wp_auto
      wp_apply HIR as %b -
      cases b
      · wp_auto
        step_close Hso'
      · wp_auto
        iunfold traceutil.ownFields at Hf
        icases Hf with ⟨%ffs, Hffs, Hfcap, %Hfwf⟩
        wp_apply hFA fields ffs _ $$ [Hffs] as %attrs Hffs
        · iframe #; iframe Hffs; ipureintro; exact Hfwf
        ihave Hf : traceutil.ownFields fields $$ [Hffs Hfcap]
        · iunfold traceutil.ownFields
          iexists _
          iframe
          ipureintro; exact Hfwf
        (try wp_auto)
        wp_apply hWA as %o -
        (try wp_auto)
        wp_apply wp_slice_literal
        (try (isplitr; · ipureintro; rfl))
        (try iintro %osl ⟨-, -⟩)
        (try wp_auto)
        wp_apply HAE
        (try wp_auto)
        step_close Hso'
  · wp_auto
    iapply HΦ
    iunfold traceutil.ownTrace
    iexists _, _
    (try simp only)
    iframe
    (try iframe Hlz)
    ipureintro; exact ⟨He, Hspk⟩

end proof

end EtcdGrove
end Perennial

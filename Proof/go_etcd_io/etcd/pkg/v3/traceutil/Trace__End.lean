/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/traceutil/Trace__End.lean`. Lean-first (no Rocq counterpart);
pr-nocrash/etcd-22774 (2026-11-27).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__End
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
/-- The trace, owned again. -/
local macro "end_close" : tactic => `(tactic| (
  iapply HΦ
  iunfold traceutil.ownTrace
  iexists v, ss
  iframe Ht Hfs Hss Hcap Hsf
  isplitr
  · ipureintro; exact He
  isplitr
  · iexact Hlz
  ipureintro; exact Hspk0))

theorem traceutil.Trace.End.wp_proof : traceutil.Trace.End.spec (GF := GF) (hG := hG) := by
  intro t e
  wp_start as Ht
  iunfold traceutil.ownTrace at Ht
  icases Ht with ⟨%v, %ss, Ht, Hfs, Hss, Hcap, Hsf, %He, #Hlz, %Hspk⟩
  have Hspk0 := Hspk
  wp_auto
  cases hie : v.isEmpty'
  · wp_auto
    rcases Hspk with Hsn | Hso
    · (try rw [Hsn])
      (try wp_auto)
      (try rw [Hsn])
      (try wp_auto)
      end_close
    · ihave #HM := trace.otelSpan_methods (GF := GF) _ Hso
      iunfold trace.otelSpanM at HM
      icases HM with ⟨%si, %Hsi, #HE, -, -, -, -⟩
      (try rw [Hsi])
      (try wp_auto)
      (try rw [Hsi])
      (try wp_auto)
      wp_apply HE
      (try wp_auto)
      end_close
  · wp_auto
    end_close

end proof

end EtcdGrove
end Perennial

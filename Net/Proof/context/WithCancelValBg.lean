/-
`context.WithCancel` on a chain of `*valueCtx`s over `Background()`
(`Net/Spec/context/WithCancelValBg.lean`, `context.WithCancel.specValBg`), proved from Perennial's
`context.wp_WithCancel_ctxBg` (an axiom until 2026-12-12).
-/
module

public import Net.Spec.context.WithCancelValBg
public import Perennial.Proof.context.Results

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : context.Assumptions]

/-- `context.WithCancel` meets `context.WithCancel.specValBg`: Perennial's `wp_WithCancel_ctxBg`
(`isParentCtx` widened to `*valueCtx` chains, Perennial `56232e2a4`) with `PDone' := True`, its
`ctxValueFrom` dropped. Until 2026-12-12 an interim trust-boundary axiom (made one on #18, 7144816148;
reviewed in `notes/axiom-review/context-interim-hypotheses.md`). -/
theorem context.WithCancel.wp_proofValBg : context.WithCancel.specValBg (GF := GF) (hG := hG) := by
  intro parent
  iintro %Φ Hpre HΦ
  iapply context.wp_WithCancel_ctxBg parent iprop(True) $$ Hpre
  inext
  iintro %ctx' %γ' %cancel ⟨Hc, Hctx, Hcc, -⟩
  iapply HΦ
  iframe

end proof

end Perennial

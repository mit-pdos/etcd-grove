/-
Proof of `Spec/go_uber_org/zap/zapcore/newJSONEncoder.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.zapcore.newJSONEncoder

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

theorem zapcore.newJSONEncoder.wp_proof : zapcore.newJSONEncoder.spec (GF := GF) (hG := hG) := by
  intro cfg spaced
  wp_start
  iapply wp_fupd
  ihave #Hi : (∃ f : GoFunc, typedPointsto (globalAddr zap.internal.bufferpool.Get) f DFrac.discard ∗
      zap.internal.pool.fnSpec f zap.ownBuffer : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨%f, #Hget, #Hf⟩
  unfold zap.internal.pool.fnSpec
  try wp_auto
  unfold zap.zapcore.DefaultLineEnding
  try wp_auto
  cases h1 : cfg.SkipLineEnding' <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> (try wp_auto) <;>
    repeat' (wp_if_destruct; try wp_auto)
  all_goals (first | (wp_apply Hf as %b Hb; try wp_auto) | skip)
  all_goals (
    unfold zap.ownBuffer
    icases Hb with ⟨%v, %bs, Hb, Hbs, -⟩
    ihave %hnn := typedPointsto_not_null $$ «$r0»
    iStructNamed «$r0»
    ipersist EncoderConfig
    ipersist spaced
    ipersist openNamespaces
    ipersist buf
    ipersist cfg
    ipersist Hb
    ipersist Hbs
    imodintro
    iapply HΦ
    isplitr
    · ipureintro; exact hnn
    unfold zapcore.isJSONEncoder
    iexists _, _, _, _, _
    iframe #
    ipureintro
    exact ⟨rfl, hnn, by first | rfl | (cases cfg; simp_all)⟩)

end proof

end EtcdGrove
end Perennial

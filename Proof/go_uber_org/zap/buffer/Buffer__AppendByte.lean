/-
Proof of `Spec/go_uber_org/zap/buffer/Buffer__AppendByte.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.Buffer__AppendByte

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
variable [package_sem : go_uber_org.zap.buffer.Assumptions]

theorem zap.buffer.Buffer.AppendByte.wp_proof :
    zap.buffer.Buffer.AppendByte.spec (GF := GF) (hG := hG) := by
  intro b c
  wp_start as Hb
  unfold zap.ownBuffer
  icases Hb with ⟨%v, %bs, Hb, Hbs, Hcap, #Hp⟩
  wp_auto
  wp_apply wp_slice_literal (V := w8) [c]
  isplitr
  · ipureintro; rfl
  iintro %t ⟨Ht, -⟩
  wp_auto
  wp_apply wp_slice_append (V := w8) $$ [$Hbs $Hcap $Ht] as %s' ⟨Hbs, Hcap, -⟩
  try wp_auto
  iapply HΦ
  iexists _, _
  iframe Hb Hbs Hcap Hp

end proof

end EtcdGrove
end Perennial

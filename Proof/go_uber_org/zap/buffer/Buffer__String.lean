/-
Proof of `Spec/go_uber_org/zap/buffer/Buffer__String.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.Buffer__String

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

theorem zap.buffer.Buffer.String.wp_proof :
    zap.buffer.Buffer.String.spec (GF := GF) (hG := hG) := by
  intro b
  wp_start as Hb
  unfold zap.ownBuffer
  icases Hb with ⟨%v, %bs, Hb, Hbs, Hcap, #Hp⟩
  wp_auto
  wp_apply wp_bytes_to_string _ bs _ $$ Hbs as Hbs
  try wp_auto
  iapply HΦ
  iexists _, _
  iframe Hb Hbs Hcap Hp

end proof

end EtcdGrove
end Perennial

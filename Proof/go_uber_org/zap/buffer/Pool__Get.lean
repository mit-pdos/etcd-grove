/-
Proof of `Spec/go_uber_org/zap/buffer/Pool__Get.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.Pool__Get
public import Spec.go_uber_org.zap.internal.pool.Pool__Get
public import Spec.go_uber_org.zap.buffer.Buffer__Reset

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

theorem zap.buffer.Pool.Get.wp_proof
    (wp_Get : zap.internal.pool.Pool.Get.spec (GF := GF) (hG := hG))
    (wp_Reset : zap.buffer.Buffer.Reset.spec (GF := GF) (hG := hG)) :
    zap.buffer.Pool.Get.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as #Hp
  wp_auto
  wp_apply wp_Get _ _ zap.buffer.pooledBuffer $$ [Hp] as %b Hb
  · unfold zap.buffer.isBufferPool; iexact Hp
  try wp_auto
  wp_apply wp_Reset $$ Hb as Hb
  try wp_auto
  unfold zap.buffer.pooledBuffer
  icases Hb with ⟨%v, %bs, Hb, Hbs, Hcap⟩
  wp_auto
  iapply HΦ
  unfold zap.ownBuffer
  iexists _, _
  iframe Hb Hbs Hcap
  iexact Hp

end proof

end EtcdGrove
end Perennial

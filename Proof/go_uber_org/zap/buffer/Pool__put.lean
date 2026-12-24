/-
Proof of `Spec/go_uber_org/zap/buffer/Pool__put.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.Pool__put
public import Spec.go_uber_org.zap.internal.pool.Pool__Put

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

theorem zap.buffer.Pool.put.wp_proof
    (wp_Put : zap.internal.pool.Pool.Put.spec (GF := GF) (hG := hG)) :
    zap.buffer.Pool.put.spec (GF := GF) (hG := hG) := by
  intro p b
  wp_start as ⟨#Hp, Hb⟩
  unfold zap.buffer.isBufferPool
  wp_auto
  wp_apply wp_Put _ _ _ b $$ [$Hp $Hb]
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

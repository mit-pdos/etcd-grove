/-
Proof of `Spec/go_uber_org/zap/buffer/NewPool.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.buffer.NewPool
public import Spec.go_uber_org.zap.internal.pool.New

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

theorem zap.buffer.NewPool.wp_proof
    (wp_New : zap.internal.pool.New.spec (GF := GF) (hG := hG)) :
    zap.buffer.NewPool.spec (GF := GF) (hG := hG) := by
  wp_start as -
  iapply wp_fupd
  wp_auto
  wp_func_lits
  wp_apply wp_New as %p Hp
  try wp_auto
  imod zap.internal.pool.ownPool_init _ p _ zap.buffer.pooledBuffer ⊤ $$ [$Hp] with #Hp
  · unfold zap.internal.pool.fnSpec
    iintro !> %Ψ - HΨ
    wp_auto
    wp_apply wp_slice_make3 (V := w8) (W64 0) (W64 1024) (by decide) as %sl ⟨Hsl, Hcap, -⟩
    try wp_auto
    iapply HΨ
    unfold zap.buffer.pooledBuffer
    iexists _, _
    iframe «$r0» Hsl Hcap
  imodintro
  iapply HΦ
  unfold zap.buffer.isBufferPool
  iexact Hp

end proof

end EtcdGrove
end Perennial

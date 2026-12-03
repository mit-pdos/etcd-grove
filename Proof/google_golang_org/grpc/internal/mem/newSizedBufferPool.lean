/-
Proof of `Spec/google_golang_org/grpc/internal/mem/newSizedBufferPool.lean` (grpc-mem, 2026-11-26).
-/
module

public import Spec.google_golang_org.grpc.internal.mem.newSizedBufferPool

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.internal.mem.Assumptions]

theorem grpc.internal.mem.newSizedBufferPool.wp_proof :
    grpc.internal.mem.newSizedBufferPool.spec (GF := GF) (hG := hG) := by
  intro size zero
  wp_start as #Hsync
  iapply wp_fupd
  wp_auto
  irename «$r0» => Hl
  iStructNamed Hl
  imod sync.init_Pool («$r0_ptr».[google_golang_org.grpc.internal.mem.sizedBufferPool, go!"pool"])
    (zeroValDef : sync.Pool) iprop(True) (grpc.internal.mem.sizedElem size) ⊤ rfl $$ [pool] with #Hpool
  · iframe pool
    iapply sync.newSpec_of_true
    ileft; ipureintro; rfl
  ipersist defaultSize
  ipersist shouldZero
  imodintro
  iapply HΦ
  unfold grpc.internal.mem.isSizedPool
  iexists _
  iframe #

end proof

end EtcdGrove
end Perennial

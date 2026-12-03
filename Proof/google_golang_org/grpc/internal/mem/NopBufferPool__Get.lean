/-
Proof of `Spec/google_golang_org/grpc/internal/mem/NopBufferPool__Get.lean` (grpc-mem, 2026-12-03).
-/
module

public import Spec.google_golang_org.grpc.internal.mem.NopBufferPool__Get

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

theorem grpc.internal.mem.NopBufferPool__Get.wp_proof :
    grpc.internal.mem.NopBufferPool__Get.spec (GF := GF) (hG := hG) := by
  intro v n Hn
  wp_start
  wp_auto
  wp_apply wp_slice_make2 (V := w8) n $$ [] as %sl ⟨Hsl, Hcap⟩
  · ipureintro; exact Hn
  iapply HΦ
  unfold grpc.internal.mem.ownBuf
  iexists _, _
  iframe
  ipureintro; simp

end proof

end EtcdGrove
end Perennial

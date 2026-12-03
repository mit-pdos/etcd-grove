/-
Proof of `Spec/google_golang_org/grpc/internal/mem/BinaryTieredBufferPool__Get.lean` (grpc-mem, 2026-12-03).
-/
module

public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__Get
public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__poolForGet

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

theorem grpc.internal.mem.BinaryTieredBufferPool__Get.wp_proof
    (wp_poolForGet : grpc.internal.mem.BinaryTieredBufferPool__poolForGet.spec (GF := GF) (hG := hG)) :
    grpc.internal.mem.BinaryTieredBufferPool__Get.spec (GF := GF) (hG := hG) := by
  intro l fm n Hn0 Hnm
  wp_start as #Hb
  wp_auto
  wp_apply wp_poolForGet l fm n Hn0 Hnm $$ [] as %p #Hp
  · iexact Hb
  unfold grpc.internal.mem.isPoolUpTo
  icases Hp with ⟨#HG, -⟩
  ihave #HGn := HG $$ %n []
  · ipureintro; exact ⟨Hn0, Int.le_refl _⟩
  wp_apply HGn as %d Hd
  iapply HΦ
  iexact Hd

end proof

end EtcdGrove
end Perennial

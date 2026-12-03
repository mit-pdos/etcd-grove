/-
Proof of `Spec/google_golang_org/grpc/mem/NewBinaryTieredBufferPool.lean` (grpc-mem, 2026-11-26).
-/
module

public import Spec.google_golang_org.grpc.mem.NewBinaryTieredBufferPool
public import Spec.google_golang_org.grpc.internal.mem.NewBinaryTieredBufferPool
public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__Get
public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__Put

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
variable [package_sem : google_golang_org.grpc.mem.Assumptions]

/-- A `*BinaryTieredBufferPool` whose fallback serves up to `fm` serves up to `fm`. -/
theorem grpc.internal.mem.isPoolUpTo_tiered
    (wp_Get : grpc.internal.mem.BinaryTieredBufferPool__Get.spec (GF := GF) (hG := hG))
    (wp_Put : grpc.internal.mem.BinaryTieredBufferPool__Put.spec (GF := GF) (hG := hG))
    (l : Loc) (fm : Int) :
    grpc.internal.mem.isBinaryTiered (GF := GF) l fm ⊢
      grpc.internal.mem.isPoolUpTo
        (interface.mk (go.GoType.PointerType google_golang_org.grpc.internal.mem.BinaryTieredBufferPool.ty) #l)
        fm := by
  iintro #Hp
  unfold grpc.internal.mem.isPoolUpTo
  isplitl
  · imodintro
    iintro %n %Hn %Φ
    imodintro
    iintro - HΦ
    wp_apply wp_Get l fm n Hn.1 Hn.2 $$ [] as %d Hd
    · iframe #
    iapply HΦ; iexact Hd
  · imodintro
    iintro %d %k %Φ
    imodintro
    iintro Hd HΦ
    wp_apply wp_Put l fm d k $$ [Hd]
    · iframe #; iexact Hd
    iapply HΦ; itrivial

theorem grpc.mem.NewBinaryTieredBufferPool.wp_proof
    (wp_NewBinaryTieredBufferPool :
      grpc.internal.mem.NewBinaryTieredBufferPool.spec (GF := GF) (hG := hG))
    (wp_Get : grpc.internal.mem.BinaryTieredBufferPool__Get.spec (GF := GF) (hG := hG))
    (wp_Put : grpc.internal.mem.BinaryTieredBufferPool__Put.spec (GF := GF) (hG := hG)) :
    grpc.mem.NewBinaryTieredBufferPool.spec (GF := GF) (hG := hG) := by
  intro s xs fm Hxs Hlen Hfm
  wp_start as Hs
  wp_auto
  wp_apply wp_NewBinaryTieredBufferPool s xs fm Hxs Hlen Hfm $$ [Hs] as %l #Hl
  · iexact Hs
  iapply HΦ
  iapply grpc.internal.mem.isPoolUpTo_tiered wp_Get wp_Put l fm $$ Hl

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/google_golang_org/grpc/mem/BufferSlice__Materialize.lean` (grpc-mem stage 2, 2026-12-03):
`Len`, then `nil` or `make` and `CopyTo`.
-/
module

public import Spec.google_golang_org.grpc.mem.BufferSlice__Materialize
public import Spec.google_golang_org.grpc.mem.BufferSlice__Len
public import Spec.google_golang_org.grpc.mem.BufferSlice__CopyTo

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

theorem grpc.mem.BufferSlice__Materialize.wp_proof
    (wp_Len : grpc.mem.BufferSlice__Len.spec (GF := GF) (hG := hG))
    (wp_CopyTo : grpc.mem.BufferSlice__CopyTo.spec (GF := GF) (hG := hG)) :
    grpc.mem.BufferSlice__Materialize.spec (GF := GF) (hG := hG) := by
  intro s k cs hlen
  wp_start as H
  wp_auto
  rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty)]
  wp_auto
  wp_apply wp_Len s k cs $$ H as H
  wp_if_destruct
  · have h0 : cs.flatten = [] := by
      apply List.eq_nil_of_length_eq_zero; word
    rw [h0]
    iapply HΦ
    iframe
    isplitl []
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  · wp_apply wp_slice_make2 (V := w8) (W64 (cs.flatten.length : Int)) $$ [] as %out ⟨Hout, Hcap⟩
    · ipureintro; word
    rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty)]
    wp_auto
    wp_apply wp_CopyTo s k cs out _ $$ [H Hout] as ⟨H, Hout⟩
    · iframe
    have hL : sint.nat (W64 (cs.flatten.length : Int)) = cs.flatten.length := by word
    simp only [List.length_replicate, hL, List.take_length, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/google_golang_org/grpc/mem/BufferSlice__Free.lean` (grpc-mem stage 2, 2026-12-03): a range
loop `Free`ing each buffer (`Buffer.Free`'s spec at every receiver).
-/
module

public import Spec.google_golang_org.grpc.mem.BufferSlice__Free
public import Spec.google_golang_org.grpc.mem.Buffer__Free
public import Proof.google_golang_org.grpc.mem.SliceLoop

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

attribute [-instance] pure_wp_slice_for_range

theorem grpc.mem.BufferSlice__Free.wp_proof
    (wp_Free : grpc.mem.Buffer__Free.spec (GF := GF) (hG := hG)) :
    grpc.mem.BufferSlice__Free.spec (GF := GF) (hG := hG) := by
  intro s k cs
  wp_start as H
  unfold grpc.mem.memSlice
  icases H with ⟨%bufs, %dq, Hs, %-, Hb⟩
  wp_auto
  ihave Hb := grpc.mem.bigSepL_ite_zero bufs
    (fun j b => grpc.mem.memBuf b k (cs.getD j [])) (fun _ _ => iprop(True)) $$ Hb
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ s (bufs.map GoInterface.ok) dq _
    (fun i => iprop(∃ v : GoInterface, b_ptr ↦ v ∗ [∗list] j ↦ b ∈ bufs,
      if j < i then iprop(True) else grpc.mem.memBuf b k (cs.getD j [])))) $$ Hs [b Hb]
  · iexists _
    iframe
  · imodintro
    iintro %i %x %hx ⟨%v, b, Hb⟩ Hs
    obtain ⟨bi, hbi, rfl⟩ := grpc.mem.getElem?_map_ok bufs i x hx
    icases grpc.mem.bigSepL_ite_step bufs
      (fun j b => grpc.mem.memBuf b k (cs.getD j [])) (fun _ _ => iprop(True))
      i bi hbi $$ Hb with ⟨Hbi, Hback⟩
    wp_auto
    wp_apply wp_Free bi k (cs.getD i []) $$ Hbi
    ihave Hb := Hback $$ []
    · itrivial
    isplitr
    · ipureintro; rfl
    iframe
  · iintro - -
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial

/-
Proof of `Spec/google_golang_org/grpc/internal/mem/sizedBufferPool__Get.lean` (grpc-mem, 2026-12-03), over
Perennial's linked `sync.Pool.Get`: a pooled buffer has capacity at least the pool's size, so `b[:size]`
is in range; a new one is `make([]byte, size, defaultSize)`, `size ≤ defaultSize`.
-/
module

public import Spec.google_golang_org.grpc.internal.mem.sizedBufferPool__Get
public import Perennial.Proof.sync.Link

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

theorem grpc.internal.mem.sizedBufferPool__Get.wp_proof :
    grpc.internal.mem.sizedBufferPool__Get.spec (GF := GF) (hG := hG) := by
  intro l size n Hn0 Hns
  wp_start as #Hp
  unfold grpc.internal.mem.isSizedPool
  icases Hp with ⟨%z, #Hds, #Hsz, #Hsync, #Hpool⟩
  wp_auto
  wp_apply sync.Pool.wp_Get $$ [] as %x ⟨(Hx | %Hnil), -⟩
  · iframe #
  · unfold grpc.internal.mem.sizedElem
    icases Hx with ⟨%d, %sl, %bs, %Hx, Hd, Hsl, Hcap, %Hc⟩
    subst Hx
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hsl
    ihave %Hcw := ownSliceCap_wf _ _ $$ Hcap
    icases ownSlice_slice_into_capacity (W64 0) sl.cap sl bs $$ [$Hsl $Hcap] with ⟨%vc, -, Hfull, Hfcap⟩
    · ipureintro; refine ⟨by word, by word, by word, by word⟩
    wp_auto
    have hn : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.cap :=
      ⟨by word, by word, by word⟩
    wp_if_destruct
    · rw [ite_eq_left hn]
      wp_auto
      iapply HΦ
      iapply grpc.internal.mem.ownBuf_reslice d sl _ n ⟨Hn0, by word⟩
      iframe
    · rw [ite_eq_left (⟨by word, by word, by word⟩ : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sl.cap ∧
        sint.Z sl.cap ≤ sint.Z sl.cap)]
      wp_auto
      wp_apply wp_slice_clear $$ Hfull as Hfull
      rw [ite_eq_left hn]
      wp_auto
      iapply HΦ
      iapply grpc.internal.mem.ownBuf_reslice d sl _ n ⟨Hn0, by word⟩
      iframe
  · obtain ⟨-, rfl⟩ := Hnil
    wp_auto
    wp_apply wp_slice_make3 (V := w8) n size ⟨Hn0, Hns⟩ as %sl ⟨Hsl, Hcap, -⟩
    iapply HΦ
    unfold grpc.internal.mem.ownBuf
    iexists _, _
    iframe
    ipureintro; simp

end proof

end EtcdGrove
end Perennial

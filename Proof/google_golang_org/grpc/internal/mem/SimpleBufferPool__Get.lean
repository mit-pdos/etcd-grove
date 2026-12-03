/-
Proof of `Spec/google_golang_org/grpc/internal/mem/SimpleBufferPool__Get.lean` (grpc-memget, 2026-12-03),
over Perennial's linked `sync.Pool.Get`/`Put` and its rule for `^` of an untyped integer constant
(`complement_untyped_int`, Perennial 547c21084): a pooled buffer of capacity at least `size` is cleared
(when `shouldZero`) and resliced to `size`; a smaller one goes back to the pool; a new one is
`make([]byte, size, (size + 4095) & ^4095)`, the rounded capacity being `(size + 4095) >>> 12 <<< 12`,
at least `size` as long as `size + 4095` does not wrap (`fallbackMax`).
-/
module

public import Spec.google_golang_org.grpc.internal.mem.SimpleBufferPool__Get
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

theorem grpc.internal.mem.SimpleBufferPool__Get.wp_proof :
    grpc.internal.mem.SimpleBufferPool__Get.spec (GF := GF) (hG := hG) := by
  intro l n Hn0 Hn1
  -- the page mask: `x & ^4095` clears the low twelve bits
  have hmask : ∀ x : w64, x &&& W64 (-4096) = (x >>> 12) <<< 12 := by
    intro x
    have hm : ∀ i : Fin 64, (W64 (-4096)).getLsbD i.val = decide (12 ≤ i.val) := by decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hm ⟨i, hi⟩, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 12 ≤ i
    · simp [h, hi, Nat.add_sub_cancel' h]
    · simp [h]
  have hcap : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z ((n + W64 4096 - W64 1) &&& W64 (-4096)) := by
    rw [hmask]; unfold grpc.internal.mem.fallbackMax at Hn1; exact ⟨Hn0, by word⟩
  wp_start as #Hp
  unfold grpc.internal.mem.isSimplePool
  icases Hp with ⟨%z, #Hsz, #Hsync, #Hpool⟩
  wp_auto
  wp_apply sync.Pool.wp_Get $$ [] as %x ⟨(Hx | %Hnil), -⟩
  · iframe #
  · unfold grpc.internal.mem.simpleElem
    icases Hx with ⟨%d, %sl, %bs, %Hx, Hd, Hsl, Hcap⟩
    subst Hx
    wp_auto
    wp_if_destruct
    · ihave %Hwf := ownSlice_wf _ _ _ $$ Hsl
      ihave %Hcw := ownSliceCap_wf _ _ $$ Hcap
      icases ownSlice_slice_into_capacity (W64 0) sl.cap sl bs $$ [$Hsl $Hcap] with ⟨%vc, -, Hfull, Hfcap⟩
      · ipureintro; refine ⟨by word, by word, by word, by word⟩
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
    · wp_apply sync.Pool.wp_Put $$ [Hd Hsl Hcap]
      · iframe #
        iexists d, sl, bs
        iframe
        ipureintro; rfl
      rw [show (-4095 - 1 : Int) = -4096 from rfl]
      wp_apply wp_slice_make3 (V := w8) n _ hcap as %sl' ⟨Hsl', Hcap', -⟩
      iapply HΦ
      unfold grpc.internal.mem.ownBuf
      iexists _, _
      iframe
      ipureintro; simp
  · obtain ⟨-, rfl⟩ := Hnil
    wp_auto
    rw [show (-4095 - 1 : Int) = -4096 from rfl]
    wp_apply wp_slice_make3 (V := w8) n _ hcap as %sl' ⟨Hsl', Hcap', -⟩
    iapply HΦ
    unfold grpc.internal.mem.ownBuf
    iexists _, _
    iframe
    ipureintro; simp

end proof

end EtcdGrove
end Perennial

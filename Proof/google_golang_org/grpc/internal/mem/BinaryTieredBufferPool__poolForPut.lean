/-
Proof of `Spec/google_golang_org/grpc/internal/mem/BinaryTieredBufferPool__poolForPut.lean` (grpc-mem,
2026-12-03): `NopBufferPool{}` for `0`, the fallback above `maxPoolCap`, else the previous-largest map at
`bits.Len(c) - 1` (in `[0, 62]`: `1 ≤ c ≤ 2^62`) is `-1` (`NopBufferPool{}`) or an index of a sized pool.
-/
module

public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__poolForPut
public import Spec.google_golang_org.grpc.internal.mem.NopBufferPool__Get
public import Spec.google_golang_org.grpc.internal.mem.NopBufferPool__Put
public import Proof.google_golang_org.grpc.internal.mem.LenZero
public import Perennial.Proof.math.bits.Link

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

/-- `NopBufferPool{}` serves any size. -/
theorem grpc.internal.mem.isPoolUpTo_nop
    (wp_NopGet : grpc.internal.mem.NopBufferPool__Get.spec (GF := GF) (hG := hG))
    (wp_NopPut : grpc.internal.mem.NopBufferPool__Put.spec (GF := GF) (hG := hG))
    (v : google_golang_org.grpc.internal.mem.NopBufferPool) (m : Int) :
    ⊢ grpc.internal.mem.isPoolUpTo (GF := GF)
      (interface.mk google_golang_org.grpc.internal.mem.NopBufferPool.ty #v) m := by
  unfold grpc.internal.mem.isPoolUpTo
  isplitl
  · imodintro
    iintro %n %Hn
    iapply wp_NopGet v n Hn.1
  · imodintro
    iintro %d %k %Φ
    imodintro
    iintro - HΦ
    wp_apply wp_NopPut v d
    iapply HΦ
    itrivial

theorem grpc.internal.mem.BinaryTieredBufferPool__poolForPut.wp_proof
    (wp_NopGet : grpc.internal.mem.NopBufferPool__Get.spec (GF := GF) (hG := hG))
    (wp_NopPut : grpc.internal.mem.NopBufferPool__Put.spec (GF := GF) (hG := hG)) :
    grpc.internal.mem.BinaryTieredBufferPool__poolForPut.spec (GF := GF) (hG := hG) := by
  intro l fm c Hc0
  wp_start as #Hb
  unfold grpc.internal.mem.isBinaryTiered
  icases Hb with ⟨%t1, %t2, %ps, %fb, %mt, %u1, %u2, %pools, %ts, #Hl, #Ht1, #Ht2, #Hps, %Hplen,
    #Hpools, #Hfb, #Hbits, %Hok⟩
  iStructNamed Hl
  wp_auto
  unfold grpc.internal.mem.isTier
  icases Hfb with ⟨%pi, %Hpi, #HP⟩
  subst Hpi
  wp_if_destruct
  · iapply HΦ
    iexists 0
    iapply grpc.internal.mem.isPoolUpTo_nop wp_NopGet wp_NopPut
  wp_if_destruct
  · iapply HΦ
    iexists _
    iexact HP
  rename_i Hz
  have Hc1 : 1 ≤ sint.Z c := by
    have : sint.Z c ≠ 0 := fun h => Hz (by word)
    omega
  obtain ⟨Hu1, Hu2, -, H2, -, -, -, Hmt62⟩ := Hok
  wp_apply math.bits.wp_Len as %L %HL
  obtain ⟨-, HL1, HL2⟩ := HL
  have hcz : c ≠ 0 := fun h => Hz (by rw [h]; rfl)
  have HL2' : 2 ^ uint.nat L ≤ 2 * uint.Z c := by
    rcases HL2 with h | h
    · exact absurd h hcz
    · exact h
  have hcu : uint.Z c = sint.Z c := by word
  rw [hcu] at HL1 HL2'
  have hcm : sint.Z c ≤ 2 ^ 62 := by omega
  have hL1 : 1 ≤ uint.nat L := by
    rcases Nat.lt_or_ge (uint.nat L) 1 with h | h
    · exfalso
      have : uint.nat L = 0 := by omega
      rw [this] at HL1; simp at HL1; omega
    · exact h
  have hL63 : uint.nat L ≤ 63 := by
    rcases Nat.lt_or_ge (uint.nat L) 64 with h | h
    · omega
    · exfalso
      have hp : (2:Int) ^ 64 ≤ 2 ^ uint.nat L := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) h
        exact_mod_cast this
      have e64 : (2:Int) ^ 64 = 18446744073709551616 := rfl
      have e62 : (2:Int) ^ 62 = 4611686018427387904 := rfl
      rw [e64] at hp; rw [e62] at hcm
      generalize (2:Int) ^ uint.nat L = P at hp HL2'
      omega
  ihave %Ht2l := ownSlice_len _ _ _ $$ Ht2
  ihave %Hpsl := ownSlice_len _ _ _ $$ Hps
  have hidx : 0 ≤ sint.Z (L - W64 1) ∧ sint.Z (L - W64 1) < sint.Z t2.len := ⟨by word, by word⟩
  rw [ite_eq_left hidx]
  have hn : (sint.Z (L - W64 1)).toNat < 63 := by word
  obtain ⟨v, hv⟩ : ∃ v, u2[(sint.Z (L - W64 1)).toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hvD : u2.getD (sint.Z (L - W64 1)).toNat 0 = v := by
    rw [List.getD_eq_getElem?_getD, hv]; rfl
  have Hv := H2 _ hn
  rw [hvD] at Hv
  wp_apply wp_load_slice_index t2 _ u2 DFrac.discard v hidx.1 $$ [] as -
  · iframe Ht2; ipureintro; exact hv
  wp_if_destruct
  · iapply HΦ
    iexists 0
    iapply grpc.internal.mem.isPoolUpTo_nop wp_NopGet wp_NopPut
  have hP : 0 ≤ sint.Z v ∧ sint.Z v < sint.Z ps.len := by
    rcases Hv with h | h
    · exfalso; apply Hif; word
    · have e1 : (sint.nat ps.len : Int) = sint.Z ps.len := by word
      have e2 := Hpsl.1
      constructor <;> omega
  rw [ite_eq_left hP]
  obtain ⟨p, hp⟩ : ∃ p, pools[(sint.Z v).toNat]? = some p :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  wp_apply wp_load_slice_index ps (sint.Z v) pools DFrac.discard p hP.1 $$ [] as -
  · iframe Hps; ipureintro; exact hp
  ihave Hp := BigSepL.bigSepL_lookup hp $$ Hpools
  icases Hp with ⟨%pi2, %Hpi2, #HP2⟩
  subst Hpi2
  iapply HΦ
  iexists _
  iexact HP2

end proof

end EtcdGrove
end Perennial

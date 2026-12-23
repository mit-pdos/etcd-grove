/-
Proof of `Spec/google_golang_org/grpc/internal/mem/BinaryTieredBufferPool__poolForGet.lean` (grpc-mem,
2026-12-03): the fallback for `0` and above `maxPoolCap`; else the next-largest map at `bits.Len(n - 1)` is
the index of a pool of size at least `n` (`tieredMapsOk_get`).
-/
module

public import Spec.google_golang_org.grpc.internal.mem.BinaryTieredBufferPool__poolForGet
public import Proof.google_golang_org.grpc.internal.mem.LenZero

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

theorem grpc.internal.mem.BinaryTieredBufferPool__poolForGet.wp_proof :
    grpc.internal.mem.BinaryTieredBufferPool__poolForGet.spec (GF := GF) (hG := hG) := by
  intro l fm n Hn0 Hnm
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
    iapply grpc.internal.mem.isPoolUpTo_mono _ _ _ (by word) $$ HP
  wp_if_destruct
  · iapply HΦ
    iapply grpc.internal.mem.isPoolUpTo_mono _ _ _ Hnm $$ HP
  have Hn1 : 1 ≤ sint.Z n := by
    have : sint.Z n ≠ 0 := fun h => Hif (by word)
    omega
  have Hnmt : sint.Z n ≤ sint.Z mt := by omega
  wp_apply grpc.internal.mem.bits.Len.wp_proofFull as %L %HL
  obtain ⟨He63, Hi0, Hi1, Hge⟩ :=
    grpc.internal.mem.tieredMapsOk_get u1 u2 ts mt n L Hok Hn1 Hnmt HL
  obtain ⟨Hu1, Hu2, -⟩ := Hok
  ihave %Ht1l := ownSlice_len _ _ _ $$ Ht1
  ihave %Hpsl := ownSlice_len _ _ _ $$ Hps
  have hL : 0 ≤ sint.Z L ∧ sint.Z L < sint.Z t1.len := ⟨by word, by word⟩
  rw [ite_eq_left hL]
  have hLn : (sint.Z L).toNat = uint.nat L := by word
  obtain ⟨v, hv⟩ : ∃ v, u1[(sint.Z L).toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by rw [hLn]; omega)⟩
  have hvD : u1.getD (uint.nat L) 0 = v := by
    rw [hLn] at hv; rw [List.getD_eq_getElem?_getD, hv]; rfl
  rw [hvD] at Hi0 Hi1 Hge
  wp_apply wp_load_slice_index t1 (sint.Z L) u1 DFrac.discard v hL.1 $$ [] as -
  · iframe Ht1; ipureintro; exact hv
  have e1 : (sint.nat ps.len : Int) = sint.Z ps.len := by word
  have e2 := Hpsl.1
  have hP : 0 ≤ sint.Z v ∧ sint.Z v < sint.Z ps.len := ⟨Hi0, by omega⟩
  rw [ite_eq_left hP]
  obtain ⟨p, hp⟩ : ∃ p, pools[(sint.Z v).toNat]? = some p :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  wp_apply wp_load_slice_index ps (sint.Z v) pools DFrac.discard p hP.1 $$ [] as -
  · iframe Hps; ipureintro; exact hp
  ihave Hp := BigSepL.bigSepL_lookup hp $$ Hpools
  icases Hp with ⟨%pi2, %Hpi2, #HP2⟩
  subst Hpi2
  iapply HΦ
  iapply grpc.internal.mem.isPoolUpTo_mono _ _ _ Hge $$ HP2

end proof

end EtcdGrove
end Perennial

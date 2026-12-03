/-
Proof of `Spec/google_golang_org/grpc/mem/BufferSlice__MaterializeToBuffer.lean` (grpc-mem stage 2,
2026-12-03): one buffer, `Ref`'d (one credit) and returned; else `Len`, then the empty buffer, or the
pool's `Get`, `CopyTo` and `NewBuffer` (whose `memRefMax` credits are cut to `k2`).
-/
module

public import Spec.google_golang_org.grpc.mem.BufferSlice__MaterializeToBuffer
public import Spec.google_golang_org.grpc.mem.BufferSlice__Len
public import Spec.google_golang_org.grpc.mem.BufferSlice__CopyTo
public import Spec.google_golang_org.grpc.mem.Buffer__Ref
public import Spec.google_golang_org.grpc.mem.NewBuffer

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

theorem grpc.mem.BufferSlice__MaterializeToBuffer.wp_proof
    (wp_Len : grpc.mem.BufferSlice__Len.spec (GF := GF) (hG := hG))
    (wp_CopyTo : grpc.mem.BufferSlice__CopyTo.spec (GF := GF) (hG := hG))
    (wp_Ref : grpc.mem.Buffer__Ref.spec (GF := GF) (hG := hG))
    (wp_NewBuffer : grpc.mem.NewBuffer.spec (GF := GF) (hG := hG)) :
    grpc.mem.BufferSlice__MaterializeToBuffer.spec (GF := GF) (hG := hG) := by
  intro s k1 k2 cs p hk2 hlen
  wp_start as ⟨H, #Hp⟩
  wp_auto
  wp_if_destruct
  · -- one buffer: `Ref` it and return it
    iunfold grpc.mem.memSlice at H
    icases H with ⟨%bufs, %dq, Hs, %Hl, Hb⟩
    ihave %Hsl := ownSlice_len _ _ _ $$ Hs
    obtain ⟨b0, rfl⟩ : ∃ b0, bufs = [b0] := by
      apply List.length_eq_one_iff.1; rw [List.length_map] at Hsl; rw [Hsl.1]; word
    obtain ⟨c0, rfl⟩ : ∃ c0, cs = [c0] := by
      apply List.length_eq_one_iff.1; rw [← Hl]; rfl
    icases BigSepL.bigSepL_singleton.1 $$ Hb with Hb0
    have hidx : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z s.len := by word
    simp only [hidx, and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := google_golang_org.grpc.mem.Buffer.ty) s (sint.Z (W64 0)) _ dq
      (GoInterface.ok b0) (by word)) $$ [Hs] as Hs
    · iframe; ipureintro; rfl
    wp_apply wp_Ref b0 k1 k2 _ $$ Hb0 as ⟨H1, H2⟩
    simp only [hidx, and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := google_golang_org.grpc.mem.Buffer.ty) s (sint.Z (W64 0)) _ dq
      (GoInterface.ok b0) (by word)) $$ [Hs] as Hs
    · iframe; ipureintro; rfl
    wp_auto
    iapply HΦ
    simp only [List.getD_cons_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    iframe H2
    unfold grpc.mem.memSlice
    iexists [b0], dq
    iframe Hs
    isplitr
    · ipureintro; rfl
    iapply BigSepL.bigSepL_singleton.2
    simp only [List.getD_cons_zero]
    iexact H1
  · rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty)]
    wp_auto
    wp_apply wp_Len s (k1 + k2 + 1) cs $$ H as H
    ihave H := grpc.mem.memSlice_mono s k1 (k1 + k2 + 1) cs (by omega) $$ H
    wp_if_destruct
    · -- empty: the empty buffer
      have h0 : cs.flatten = [] := by apply List.eq_nil_of_length_eq_zero; word
      iapply HΦ
      iframe H
      rw [h0]
      unfold grpc.mem.memBuf
      iright; ileft; ipureintro; exact ⟨rfl, rfl⟩
    · -- a fresh buffer from the pool
      ihave #Hp2 := Hp
      iunfold grpc.mem.isBufferPool at Hp2
      iunfold grpc.internal.mem.isPoolUpTo at Hp2
      icases Hp2 with ⟨#HG, -⟩
      have hz : sint.Z (W64 ((cs.flatten.length : Nat) : Int)) = cs.flatten.length := by
        generalize cs.flatten.length = n at hlen ⊢; word
      ihave #HGn := HG $$ %(W64 (cs.flatten.length : Int)) []
      · ipureintro
        rw [hz]; unfold grpc.internal.mem.fallbackMax; omega
      wp_apply HGn as %d Hd
      iunfold grpc.internal.mem.ownBuf at Hd
      icases Hd with ⟨%sl, %bs, Hdp, Hsl, Hcap, %Hbs⟩
      have hbs : bs.length = cs.flatten.length := by
        rw [Hbs, show sint.nat (W64 ((cs.flatten.length : Nat) : Int)) = (sint.Z (W64 ((cs.flatten.length : Nat) : Int))).toNat from rfl, hz]; simp
      wp_auto
      rw [method_unfold (t := go.GoType.PointerType google_golang_org.grpc.mem.BufferSlice.ty)]
      wp_auto
      wp_apply wp_CopyTo s k1 cs sl bs $$ [H Hsl] as ⟨H, Hsl⟩
      · iframe
      rw [hbs, List.take_length, List.drop_of_length_le (l := bs) (by omega), List.append_nil]
      wp_apply wp_NewBuffer d sl cs.flatten p $$ [Hdp Hsl Hcap] as %r Hr
      · iframe; iframe #
      iapply HΦ
      iframe H
      iapply grpc.mem.memBuf_mono r k2 grpc.mem.memRefMax _ hk2 $$ Hr

end proof

end EtcdGrove
end Perennial

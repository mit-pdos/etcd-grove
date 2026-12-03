/-
Proof of `Spec/google_golang_org/grpc/mem/BufferSlice__Ref.lean` (grpc-mem stage 2, 2026-12-03): a range
loop `Ref`ing each buffer (`Buffer.Ref`'s spec at every receiver); the slice's array is made read-only to be
shared by the two results.
-/
module

public import Spec.google_golang_org.grpc.mem.BufferSlice__Ref
public import Spec.google_golang_org.grpc.mem.Buffer__Ref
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

theorem grpc.mem.BufferSlice__Ref.wp_proof
    (wp_Ref : grpc.mem.Buffer__Ref.spec (GF := GF) (hG := hG)) :
    grpc.mem.BufferSlice__Ref.spec (GF := GF) (hG := hG) := by
  intro s k1 k2 cs
  wp_start as H
  unfold grpc.mem.memSlice
  icases H with ⟨%bufs, %dq, Hs, %Hl, Hb⟩
  wp_auto
  ihave Hb := grpc.mem.bigSepL_ite_zero bufs
    (fun j b => grpc.mem.memBuf b (k1 + k2 + 1) (cs.getD j []))
    (fun j b => iprop(grpc.mem.memBuf b k1 (cs.getD j []) ∗ grpc.mem.memBuf b k2 (cs.getD j []))) $$ Hb
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ s (bufs.map GoInterface.ok) dq _
    (fun i => iprop(∃ v : GoInterface, b_ptr ↦ v ∗ [∗list] j ↦ b ∈ bufs,
      if j < i then iprop(grpc.mem.memBuf b k1 (cs.getD j []) ∗ grpc.mem.memBuf b k2 (cs.getD j []))
      else grpc.mem.memBuf b (k1 + k2 + 1) (cs.getD j [])))) $$ Hs [b Hb]
  · iexists _
    iframe
  · imodintro
    iintro %i %x %hx ⟨%v, b, Hb⟩ Hs
    obtain ⟨bi, hbi, rfl⟩ := grpc.mem.getElem?_map_ok bufs i x hx
    icases grpc.mem.bigSepL_ite_step bufs
      (fun j b => grpc.mem.memBuf b (k1 + k2 + 1) (cs.getD j []))
      (fun j b => iprop(grpc.mem.memBuf b k1 (cs.getD j []) ∗ grpc.mem.memBuf b k2 (cs.getD j [])))
      i bi hbi $$ Hb with ⟨Hbi, Hback⟩
    wp_auto
    wp_apply wp_Ref bi k1 k2 (cs.getD i []) $$ Hbi as ⟨H1, H2⟩
    ihave Hb := Hback $$ [H1 H2]
    · iframe
    isplitr
    · ipureintro; rfl
    iframe
  · iintro ⟨%v, b, Hb⟩ Hs
    ihave Hb := grpc.mem.bigSepL_ite_len bufs
      (fun j b => grpc.mem.memBuf b (k1 + k2 + 1) (cs.getD j []))
      (fun j b => iprop(grpc.mem.memBuf b k1 (cs.getD j []) ∗ grpc.mem.memBuf b k2 (cs.getD j [])))
      _ (by rw [List.length_map]; exact Nat.le_refl _) $$ Hb
    icases BigSepL.bigSepL_sep_eqv.1 $$ Hb with ⟨Hb1, Hb2⟩
    imod ownSlice_persist s dq _ $$ Hs with #Hs
    wp_auto
    iapply HΦ
    isplitl [Hb1]
    · iexists bufs, DFrac.discard
      iframe
      iframe #
      ipureintro; exact Hl
    · iexists bufs, DFrac.discard
      iframe
      iframe #
      ipureintro; exact Hl

end proof

end EtcdGrove
end Perennial

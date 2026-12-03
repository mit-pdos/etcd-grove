/-
Proof of `Spec/google_golang_org/grpc/mem/BufferSlice__Len.lean` (grpc-mem stage 2, 2026-12-03): a range
loop summing each buffer's `Len` (`Buffer.Len`'s spec at every receiver).
-/
module

public import Spec.google_golang_org.grpc.mem.BufferSlice__Len
public import Spec.google_golang_org.grpc.mem.Buffer__Len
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

theorem grpc.mem.BufferSlice__Len.wp_proof
    (wp_Len : grpc.mem.Buffer__Len.spec (GF := GF) (hG := hG)) :
    grpc.mem.BufferSlice__Len.spec (GF := GF) (hG := hG) := by
  intro s k cs
  wp_start as H
  unfold grpc.mem.memSlice
  icases H with ⟨%bufs, %dq, Hs, %Hl, Hb⟩
  wp_auto
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ s (bufs.map GoInterface.ok) dq _
    (fun i => iprop(∃ v : GoInterface, length_ptr ↦ W64 ((cs.take i).flatten.length : Int) ∗
      b_ptr ↦ v ∗ [∗list] j ↦ b ∈ bufs, grpc.mem.memBuf b k (cs.getD j [])))) $$ Hs [length b Hb]
  · iexists _
    iframe
  · imodintro
    iintro %i %x %hx ⟨%v, length, b, Hb⟩ Hs
    rw [List.getElem?_map] at hx
    obtain ⟨bi, hbi, rfl⟩ : ∃ bi, bufs[i]? = some bi ∧ GoInterface.ok bi = x := by
      cases h : bufs[i]? with
      | none => rw [h] at hx; cases hx
      | some bi => rw [h] at hx; exact ⟨bi, rfl, Option.some.inj hx⟩
    have hi : i < bufs.length := (List.getElem?_eq_some_iff.1 hbi).1
    have hset : bufs.set i bi = bufs := by
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hbi; exact List.set_getElem_self _
    icases (BigSepL.bigSepL_lookup_acc hbi).1 $$ Hb with ⟨Hbi, Hback⟩
    wp_auto
    wp_apply wp_Len bi k (cs.getD i []) $$ Hbi as Hbi
    have hc : i < cs.length := Hl ▸ hi
    have hlen : (cs.take (i + 1)).flatten.length =
        (cs.take i).flatten.length + (cs.getD i []).length := by
      rw [List.take_add_one, List.flatten_append, List.length_append, List.getElem?_eq_getElem hc]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    have e : ∀ a b : Nat, W64 (a : Int) + W64 (b : Int) = W64 ((a + b : Nat) : Int) := by
      intro a b; word
    rw [hlen, e]
    ihave Hb := Hback $$ Hbi
    rw [hset]
    isplitr
    · ipureintro; rfl
    iframe
  · iintro ⟨%v, length, b, Hb⟩ Hs
    wp_auto
    rw [List.take_of_length_le (by rw [List.length_map]; omega)]
    iapply HΦ
    iexists bufs, dq
    iframe
    ipureintro; exact Hl

end proof

end EtcdGrove
end Perennial

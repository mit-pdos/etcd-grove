/-
`binary.Write(w, binary.BigEndian, v)` of a `uint8`, proved over Perennial's translation of `encoding/binary` (`Write`'s fast path:
`intDataSize`, `encodeFast`, `w.Write(bs)`), as `WriteUint64.lean`.
-/
module

public import Spec.encoding.binary.WriteUint8

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem binary.WriteUint8.wp_proof [_root_.Perennial.encoding.binary.Assumptions] :
    binary.WriteUint8.spec (GF := GF) (hG := hG) := by
  intro wi v P Q
  iintro #Hw
  wp_start as HP
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_slice_make2 (V := w8) $$ [] as %b ⟨Hb, -⟩
  · ipureintro; decide
  wp_func_call
  wp_call
  wp_auto
  ihave %Hbl := ownSlice_len $$ Hb
  simp only [List.length_replicate] at Hbl
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z b.len by
    refine ⟨by decide, by word⟩)]
  wp_apply wp_store_slice_index b (sint.Z (W64 0)) (List.replicate 1 (zero_val w8)) v $$ [Hb] as Hb
  · iframe; ipureintro; simp
  try wp_auto
  rw [show (List.replicate 1 (zero_val w8)).set 0 v = [v] from rfl]
  wp_apply Hw $$ %b [Hb HP] as %n %err HQ
  · iframe HP; iexact Hb
  iapply HΦ
  iexists n
  iexact HQ

end proof

end EtcdGrove
end Perennial

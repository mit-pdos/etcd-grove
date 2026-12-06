/-
Lean-first (no Rocq counterpart).

The proof of `enc.u64`: the loop appends `byte(x >> (8*i))`, the `i`-th byte of `u64Le x`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem enc.u64.wp_proof : enc.u64.spec (GF := GF) (hG := hG) := by
  intro e bs x
  wp_start as He
  unfold encOwn
  icases He with ⟨%sl, He, Hsl, Hcap⟩
  wp_auto
  ihave HI : (∃ (i : w64) (sl' : GoSlice), "i" ∷ i_ptr ↦ i ∗ "He" ∷ e ↦ ({ b' := sl' } : enc) ∗
      "Hsl" ∷ sl' ↦* (bs ++ (u64Le x).take (uint.nat i)) ∗ "Hcap" ∷ ownSliceCap w8 sl' (DFrac.own 1) ∗
      "%Hi" ∷ ⌜uint.nat i ≤ 8⌝ : IProp GF) $$ [i He Hsl Hcap]
  · iexists W64 0, sl
    rw [show uint.nat (W64 0) = 0 from rfl, List.take_zero, List.append_nil]
    iframe
    ipureintro; omega
  wp_for HI
  wp_if_destruct
  · cleanup_bool_decide
    have hi8 : uint.nat i < 8 := by word
    wp_apply wp_shiftCount_int
    · ipureintro; word
    wp_apply wp_slice_literal (V := w8) [W8 (uint.Z (x >>> (W64 8 * i)))]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl'' ⟨Hsl, Hcap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists i + W64 1, sl''
    have hs := uint_nat_succ_of_lt i 8 (by decide) hi8
    rw [hs, u64Le_take_succ x i hi8, List.append_assoc]
    iframe
    ipureintro; omega
  · cleanup_bool_decide
    have hi8 : uint.nat i = 8 := by word
    rw [hi8, List.take_of_length_le (by simp [u64Le_length])]
    wp_end
    iexists sl'
    iframe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

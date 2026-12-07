/-
Lean-first (no Rocq counterpart).

The proof of `dec.u64`: too short, the flag cleared; else the loop ORs in `uint64(b[i]) << (8*i)`,
the little-endian decoding of the first 8 bytes (`leToU64`), and `d.b` moves past them.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__u64
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem dec.u64.wp_proof : dec.u64.spec (GF := GF) (hG := hG) := by
  intro d dq bs ok
  wp_start as Hd
  unfold decOwn
  icases Hd with ⟨%sl, Hd, Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  ihave %Hwf := ownSlice_wf $$ Hsl
  try wp_auto
  wp_if_destruct
  · have hlt : ¬ 8 ≤ bs.length := by
      have h8 : sint.Z (W64 8) = 8 := by decide
      rw [h8] at Hif; rw [Hlen.1]; word
    try wp_auto
    iapply HΦ
    iexists bs, false
    iframe
    ipureintro
    simp [hlt]
  · have h8 : 8 ≤ bs.length := by
      have h8 : sint.Z (W64 8) = 8 := by decide
      rw [h8] at Hif; rw [Hlen.1]; word
    have h8s : sint.Z (W64 8) ≤ sint.Z sl.len := by
      have h := h8; rw [Hlen.1] at h
      have : sint.Z (W64 8) = 8 := by decide
      unfold sint.nat at h; omega
    clear Hif
    try wp_auto
    ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗ "x" ∷ x_ptr ↦ leToU64 (bs.take (uint.nat i)) ∗
        "%Hi" ∷ ⌜uint.nat i ≤ 8⌝ : IProp GF) $$ [i x]
    · iexists W64 0
      iframe
      ipureintro; simp
    wp_for HI
    wp_if_destruct
    · cleanup_bool_decide
      have hi8 : uint.nat i < 8 := by word
      have hs : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := by word
      rw [ite_eq_left hs]
      have hsn : (sint.Z i).toNat = uint.nat i := by word
      obtain ⟨v, hv⟩ : ∃ v, bs[uint.nat i]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      wp_apply wp_load_slice_index sl (sint.Z i) _ dq v (by word) $$ [Hsl] as Hsl
      · iframe Hsl; ipureintro; rw [hsn]; exact hv
      wp_apply wp_shiftCount_int
      · ipureintro; word
      try wp_auto
      wp_for_post
      iframe
      iexists i + W64 1
      rw [uint_nat_succ_of_lt i 8 (by decide) hi8, leToU64_take_succ' bs i v hi8 hv]
      iframe
      ipureintro; omega
    · cleanup_bool_decide
      have hi8 : uint.nat i = 8 := by word
      rw [hi8]
      have hb : 0 ≤ sint.Z (W64 8) ∧ sint.Z (W64 8) ≤ sint.Z sl.len ∧
          sint.Z sl.len ≤ sint.Z sl.cap := ⟨by decide, h8s, Hwf.2⟩
      try wp_auto
      rw [ite_eq_left hb]
      icases (ownSlice_slice (W64 8) sl.len sl dq bs ⟨hb.1, hb.2.1, Int.le_refl _⟩).1 $$ Hsl
        with ⟨-, Hmid, -⟩
      try wp_auto
      iapply HΦ
      iexists bs.drop 8, ok
      have hsub : subslice (sint.nat (W64 8)) (sint.nat sl.len) bs = bs.drop 8 := by
        simp only [subslice]; rw [show sint.nat (W64 8) = 8 from rfl, ← Hlen.1, List.take_length]
      rw [hsub]
      iframe
      ipureintro; simp [h8]

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

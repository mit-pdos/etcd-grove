/-
Lean-first (no Rocq counterpart).

The proof of `enc.pairs`: the count, then each key and value.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__pairs
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__str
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

theorem enc.pairs.wp_proof (wp_u64 : enc.u64.spec (GF := GF) (hG := hG))
    (wp_str : enc.str.spec (GF := GF) (hG := hG)) :
    enc.pairs.spec (GF := GF) (hG := hG) := by
  intro e bs ps es dq
  wp_start as ⟨He, Hps⟩
  unfold pairsOwn
  icases Hps with ⟨%pls, Hps, %Hpe⟩
  ihave %Hlp := ownSlice_len $$ Hps
  wp_auto
  wp_apply wp_u64 $$ [$He] as He
  try wp_auto
  ihave HI : (∃ (k : w64) (pv : EPair),
      "i" ∷ i_ptr ↦ k ∗ "p" ∷ p_ptr ↦ pv ∗ "Hps" ∷ ps ↦*{dq} pls ∗
      "He" ∷ encOwn e (bs ++ encU64 ps.len ++ encEnts (es.take (sint.nat k))) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z ps.len⌝ : IProp GF) $$ [i p Hps He]
  · iexists W64 0, _
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, show encEnts [] = [] from rfl,
      List.append_nil]
    iframe
    ipureintro; exact ⟨by decide, Hlp.2⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z ps.len := ⟨Hk.1, Hif⟩
    list_elem pls (sint.nat k) as pp
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ps (sint.Z k) pls _ pp Hk.1 $$ [Hps] as Hps
    · iframe; ipureintro; exact Hpp_lookup
    try wp_auto
    wp_apply wp_str $$ [$He] as He
    try wp_auto
    wp_apply wp_str $$ [$He] as He
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, pp
    have hs := sint_nat_succ_of_lt k ps.len Hk.1 Hif
    have hk' := sint_succ_le_of_lt k ps.len Hk.1 Hif
    have hes : es.take (sint.nat k + 1) = es.take (sint.nat k) ++ [entOf pp] := by
      rw [← Hpe, ← List.map_take, ← List.map_take, List.take_add_one, Hpp_lookup]; simp
    rw [hs, hes, encEnts_append, encEnts_singleton]
    simp only [entOf, List.append_assoc]
    iframe
    ipureintro; exact hk'
  · have hk : sint.nat k = es.length := by rw [← Hpe, List.length_map, Hlp.1]; word
    rw [hk, List.take_length]
    try wp_auto
    iapply HΦ
    unfold encPairs
    rw [w64_len_of_slice ps es (by rw [← Hpe, List.length_map]; exact Hlp), ← List.append_assoc]
    iframe
    ipureintro; exact Hpe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

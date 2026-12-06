/-
Lean-first (no Rocq counterpart).

The proof of `answer`: the code, the results' count and each result encoded (a `for range` over the
results, each one's `resOwn` lent by the `[∗list]`), which is `encAns (.txn code rs)`; then `send` of the
frame, whose result is dropped.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.answer
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__result
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.send
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem answer.wp_proof (wp_byte1 : enc.byte1.spec (GF := GF) (hG := hG))
    (wp_u64 : enc.u64.spec (GF := GF) (hG := hG)) (wp_result : enc.result.spec (GF := GF) (hG := hG))
    (wp_send : send.spec (GF := GF) (hG := hG)) :
    answer.spec (GF := GF) (hG := hG) := by
  intro c cn s a P W code rsl rs dq
  wp_start as ⟨#Hc, Hrs, Htok, HP⟩
  unfold resultsOwn
  icases Hrs with ⟨%xs, Hsl, Hxs⟩
  ihave %Hl := ownSlice_len $$ Hsl
  ihave %Hl2 := BigSepL2.bigSepL2_length $$ Hxs
  wp_auto
  ihave He : encOwn e_ptr [] $$ [e]
  · unfold encOwn
    iexists _
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply wp_byte1 $$ [$He] as He
  try wp_auto
  wp_apply wp_u64 $$ [$He] as He
  try wp_auto
  ihave HI : (∃ (k : w64) (rv : EResult),
      "i" ∷ i_ptr ↦ k ∗ "r" ∷ r_ptr ↦ rv ∗ "Hsl" ∷ rsl ↦*{dq} xs ∗
      "Hxs" ∷ ([∗list] r;ra ∈ xs;rs, resOwn dq r ra) ∗
      "He" ∷ encOwn e_ptr ([] ++ encByte code ++ encU64 rsl.len ++
        ((rs.take (sint.nat k)).map encResult).flatten) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z rsl.len⌝ : IProp GF) $$ [i r Hsl Hxs He]
  · iexists W64 0, _
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil, List.flatten_nil,
      List.append_nil]
    iframe
    ipureintro; exact ⟨by decide, Hl.2⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z rsl.len := ⟨Hk.1, Hif⟩
    list_elem xs (sint.nat k) as x
    list_elem rs (sint.nat k) as ra
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index rsl (sint.Z k) xs _ x Hk.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hx_lookup
    try wp_auto
    ihave Hx := BigSepL2.bigSepL2_lookup_acc (Φ := fun _ r ra => resOwn (GF := GF) dq r ra)
      Hx_lookup Hra_lookup $$ Hxs
    icases Hx with ⟨Hr1, Hxs⟩
    wp_apply wp_result $$ [$He $Hr1] as ⟨He, Hr1⟩
    try wp_auto
    ihave Hxs := Hxs $$ [Hr1]
    · iexact Hr1
    wp_for_post
    iframe
    iexists k + W64 1, x
    have hs := sint_nat_succ_of_lt k rsl.len Hk.1 Hif
    have hk' := sint_succ_le_of_lt k rsl.len Hk.1 Hif
    have hes : rs.take (sint.nat k + 1) = rs.take (sint.nat k) ++ [ra] := by
      rw [List.take_add_one, Hra_lookup]; simp
    rw [hs, hes, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
    simp only [List.append_assoc]
    iframe
    ipureintro; exact hk'
  · have hk : sint.nat k = rs.length := by rw [← Hl2, Hl.1]; word
    rw [hk, List.take_length]
    try wp_auto
    unfold encOwn
    icases He with ⟨%sl, He, Hbs, Hcap⟩
    try wp_auto
    have henc : [] ++ encByte code ++ encU64 rsl.len ++ (rs.map encResult).flatten =
        encAns (Ans.txn code rs) := by
      unfold encAns encResults
      simp only [List.nil_append, List.append_assoc]
      rw [w64_len_of_slice rsl rs (by rw [← Hl2]; exact Hl)]
    rw [henc]
    ihave %Hbl := ownSlice_len $$ Hbs
    ispecialize HP $$ %(by rw [Hbl.1]; have := Hbl.2; word)
    wp_apply wp_send c cn s a P W sl _ (DFrac.own 1) $$ [$Hc $Hbs $Htok $HP] as %ok ⟨%w, -, Htok, %Hw⟩
    try wp_auto
    iapply HΦ
    iexists w
    iframe Htok
    isplitl
    · iexists xs
      iframe
    · ipureintro; exact Hw.1

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

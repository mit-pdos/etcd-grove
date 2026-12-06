/-
Lean-first (no Rocq counterpart).

The proof of `enc.result`: the code, `Found`, `Val`, the pairs, then the dump's count and each
bucket's name and pairs (a `for range` over the dump; each bucket's `pairsOwn` lent by the `[∗list]`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__result
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__bool1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__str
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__pairs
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

theorem enc.result.wp_proof (wp_byte1 : enc.byte1.spec (GF := GF) (hG := hG))
    (wp_bool1 : enc.bool1.spec (GF := GF) (hG := hG)) (wp_str : enc.str.spec (GF := GF) (hG := hG))
    (wp_pairs : enc.pairs.spec (GF := GF) (hG := hG)) (wp_u64 : enc.u64.spec (GF := GF) (hG := hG)) :
    enc.result.spec (GF := GF) (hG := hG) := by
  intro e bs r ra dq
  wp_start as ⟨He, Hr⟩
  unfold resOwn
  icases Hr with ⟨%Hcfv, Hp, Hd⟩
  obtain ⟨Hc, Hf, Hv⟩ := Hcfv
  wp_auto
  wp_apply wp_byte1 $$ [$He] as He
  try wp_auto
  wp_apply wp_bool1 $$ [$He] as He
  try wp_auto
  wp_apply wp_str $$ [$He] as He
  try wp_auto
  wp_apply wp_pairs $$ [$He $Hp] as ⟨He, Hp⟩
  try wp_auto
  unfold dumpOwn
  icases Hd with ⟨%bks, Hd, Hbk⟩
  ihave %Hld := ownSlice_len $$ Hd
  ihave %Hbl := BigSepL2.bigSepL2_length $$ Hbk
  wp_apply wp_u64 $$ [$He] as He
  try wp_auto
  ihave HI : (∃ (k : w64) (bv : EBkt),
      "i" ∷ i_ptr ↦ k ∗ "b" ∷ b_ptr ↦ bv ∗ "Hd" ∷ r.Dump' ↦*{dq} bks ∗
      "He" ∷ encOwn e (bs ++ encByte r.Code' ++ encBool r.Found' ++ encStr r.Val' ++ encPairs ra.pairs ++
        encU64 r.Dump'.len ++ (((ra.dump.take (sint.nat k)).map fun b => encStr b.1 ++ encPairs b.2).flatten)) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z r.Dump'.len⌝ : IProp GF) $$ [i b Hd He]
  · iexists W64 0, _
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil, List.flatten_nil,
      List.append_nil]
    iframe
    ipureintro; exact ⟨by decide, Hld.2⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z r.Dump'.len := ⟨Hk.1, Hif⟩
    list_elem bks (sint.nat k) as bb
    list_elem ra.dump (sint.nat k) as de
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index r.Dump' (sint.Z k) bks _ bb Hk.1 $$ [Hd] as Hd
    · iframe; ipureintro; exact Hbb_lookup
    try wp_auto
    ihave Hx := BigSepL2.bigSepL2_lookup_acc (Φ := fun _ b e => bktOwn (GF := GF) dq b e)
      Hbb_lookup Hde_lookup $$ Hbk
    icases Hx with ⟨Hb1, Hbk⟩
    unfold bktOwn
    icases Hb1 with ⟨%Hn, Hbp⟩
    wp_apply wp_str $$ [$He] as He
    try wp_auto
    wp_apply wp_pairs $$ [$He $Hbp] as ⟨He, Hbp⟩
    try wp_auto
    ihave Hbk := Hbk $$ [Hbp]
    · iframe; ipureintro; exact Hn
    wp_for_post
    iframe
    iexists k + W64 1, bb
    have hs := sint_nat_succ_of_lt k r.Dump'.len Hk.1 Hif
    have hk' := sint_succ_le_of_lt k r.Dump'.len Hk.1 Hif
    have hes : ra.dump.take (sint.nat k + 1) = ra.dump.take (sint.nat k) ++ [de] := by
      rw [List.take_add_one, Hde_lookup]; simp
    rw [hs, hes, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton, Hn]
    simp only [List.append_assoc]
    iframe
    ipureintro; exact hk'
  · have hk : sint.nat k = ra.dump.length := by rw [← Hbl, Hld.1]; word
    rw [hk, List.take_length]
    try wp_auto
    iapply HΦ
    unfold encResult encDump
    rw [w64_len_of_slice r.Dump' ra.dump (by rw [← Hbl]; exact Hld), ← Hc, ← Hf, ← Hv]
    simp only [List.append_assoc]
    iframe
    ipureintro; exact ⟨trivial, trivial, trivial⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

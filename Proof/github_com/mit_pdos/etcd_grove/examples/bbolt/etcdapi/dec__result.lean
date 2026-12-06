/-
Lean-first (no Rocq counterpart).

The proof of `dec.result`: the code, `Found`, `Val`, the pairs, then the dump's count and a loop
of bucket names and pairs while the flag holds (as `dec.pairs`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__result
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__bool1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__str
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__pairs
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

theorem dec.result.wp_proof (wp_byte1 : dec.byte1.spec (GF := GF) (hG := hG))
    (wp_bool1 : dec.bool1.spec (GF := GF) (hG := hG)) (wp_str : dec.str.spec (GF := GF) (hG := hG))
    (wp_pairs : dec.pairs.spec (GF := GF) (hG := hG)) (wp_u64 : dec.u64.spec (GF := GF) (hG := hG)) :
    dec.result.spec (GF := GF) (hG := hG) := by
  intro d dq bs ok
  wp_start as Hd
  ihave %Hbl : ⌜bs.length < 2 ^ 63⌝ $$ [Hd]
  · unfold decOwn
    icases Hd with ⟨%sl, -, Hsl⟩
    ihave %Hlen := ownSlice_len $$ Hsl
    ipureintro; rw [Hlen.1]; word
  try wp_auto
  wp_apply wp_byte1 $$ [$Hd] as %k ⟨%r0, %ok0, Hd, %H0⟩
  try wp_auto
  wp_apply wp_bool1 $$ [$Hd] as %f ⟨%r1, %ok1, Hd, %H1⟩
  try wp_auto
  wp_apply wp_str $$ [$Hd] as %v ⟨%r2, %ok2, Hd, %H2⟩
  try wp_auto
  wp_apply wp_pairs $$ [$Hd] as %psl ⟨%r3, %ok3, %es, Hd, Hps, %H3⟩
  try wp_auto
  wp_apply wp_u64 $$ [$Hd] as %n ⟨%r4, %ok4, Hd, %H4⟩
  have D0 := byte1_step H0
  have D1 := bool1_step H1
  have D2 : DecStep encStr r1 ok1 v r2 ok2 := H2
  have D3 : DecStepOk encPairs r2 ok2 es r3 ok3 := H3
  have D4 := u64_step H4
  have Hsuf4 : r4 <:+ bs := D4.1.trans (D3.1.trans (D2.1.trans (D1.1.trans D0.1)))
  have Hok4 : ok4 = true → ok = true := fun h => D0.2.1 (D1.2.1 (D2.2.1 (D3.2.1 (D4.2.1 h))))
  try wp_auto
  ihave HI : (∃ (i : w64) (rv : EResult) (bks : List EBkt) (D : List (GoString × List BoltEnt))
      (r : List w8) (okc : Bool),
      "i" ∷ i_ptr ↦ i ∗ "r" ∷ r_ptr ↦ rv ∗ "Hdump" ∷ rv.Dump' ↦* bks ∗
      "Hcap" ∷ ownSliceCap EBkt rv.Dump' (DFrac.own 1) ∗
      "Hbk" ∷ ([∗list] b;e ∈ bks;D, bktOwn (DFrac.own 1) b e) ∗ "Hd" ∷ decOwn d dq r okc ∗
      "%Hinv" ∷ ⌜rv.Code' = k ∧ rv.Found' = f ∧ rv.Val' = v ∧ rv.Pairs' = psl ∧
        r <:+ bs ∧ (okc = true → ok = true) ∧ uint.nat i ≤ uint.nat n ∧
        ∀ (y : ResA) (rest : List w8), ok = true → bs = encResult y ++ rest →
          okc = true ∧ k = y.code ∧ f = y.found ∧ v = y.val ∧ es = y.pairs ∧
          n = W64 y.dump.length ∧ y.dump.length < 2 ^ 63 ∧ D = y.dump.take (uint.nat i) ∧
          r = encBkts (y.dump.drop (uint.nat i)) ++ rest⌝ : IProp GF) $$ [i r Hd]
  · iexists W64 0, _, [], [], r4, ok4
    iframe
    isplitl; · simp only; iapply ownSlice_nil
    isplitl; · simp only; iapply ownSliceCap_nil
    isplitl; · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro
    refine ⟨rfl, rfl, rfl, rfl, Hsuf4, Hok4, by simp, fun y rest hok h => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := result_init D0 D1 D2 D3 D4 Hbl hok h
    exact ⟨h5, h1, h2, h3, h4, h6, h8, by simp, by simp [h7]⟩
  wp_for HI
  obtain ⟨Hc, Hf, Hv, Hp, Hsuf, Hokc, Hin, Henc⟩ := Hinv
  unfold decOwn
  icases Hd with ⟨%sl, Hd, Hsl⟩
  wp_if_destruct
  · have hin : uint.Z i < uint.Z n := Hif
    try wp_auto
    rcases okc with _ | _
    · -- the flag is down: the loop ends
      rw [ite_eq_right (by simp [intoVal_eq_iff])]
      try wp_auto
      rw [ite_eq_left (by simp)]
      try wp_auto
      iapply HΦ
      iexists r, false, { code := k, found := f, val := v, pairs := es, dump := D }
      isplitl [Hd Hsl]
      · iexists sl; iframe
      isplitl [Hps Hdump Hbk]
      · unfold resOwn dumpOwn
        rw [Hp]
        iframe
        isplitr
        · ipureintro; exact Hc
        isplitr
        · ipureintro; exact Hf
        ipureintro; exact Hv
      ipureintro
      refine ⟨Hsuf, (fun h => by cases h), fun y rest hok h => ?_⟩
      exact absurd (Henc y rest hok h).1 (by simp)
    · rw [ite_eq_left (by simp)]
      try wp_auto
      ihave Hd : decOwn d dq r true $$ [Hd Hsl]
      · unfold decOwn; iexists sl; iframe
      wp_apply wp_str $$ [$Hd] as %s1 ⟨%r1', %o1, Hd, %E1⟩
      try wp_auto
      wp_apply wp_pairs $$ [$Hd] as %bpsl ⟨%r2', %o2, %es2, Hd, Hbps, %E2⟩
      try wp_auto
      wp_apply wp_slice_literal (V := EBkt) [{ Name' := s1, Pairs' := bpsl }]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hdump $Hcap $Hsl2] as %dsl' ⟨Hdump, Hcap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists i + W64 1, _, bks ++ [{ Name' := s1, Pairs' := bpsl }], D ++ [(s1, es2)], r2', o2
      iframe
      isplitl [Hbps]
      · iapply BigSepL2.bigSepL2_singleton.2
        unfold bktOwn
        iframe
        ipureintro; rfl
      unfold decOwn
      icases Hd with ⟨%sl', Hd, Hsl⟩
      isplitl [Hd Hsl]
      · iexists sl'; iframe
      ipureintro
      have hs := uint_nat_succ_of_ltw i n hin
      have hlt := uint_nat_lt_of_Z i n hin
      rw [hs]
      refine ⟨Hc, Hf, Hv, Hp, E2.1.trans (E1.1.trans Hsuf), (fun h => Hokc (E1.2.1 (E2.2.1 h))),
        by omega, fun y rest hok h => ?_⟩
      obtain ⟨-, h1, h2, h3, h4, hn, hy, he, hr⟩ := Henc y rest hok h
      have hk : uint.nat i < y.dump.length := by
        rw [← uint_nat_W64_len y.dump hy, ← hn]; exact hlt
      obtain ⟨ho, he', hr'⟩ := dump_step hk he hr rfl E1 E2
      exact ⟨ho, h1, h2, h3, h4, hn, hy, he', hr'⟩
  · have hin : uint.nat i = uint.nat n := by
      have : ¬ uint.Z i < uint.Z n := Hif
      word
    try wp_auto
    iapply HΦ
    iexists r, okc, { code := k, found := f, val := v, pairs := es, dump := D }
    isplitl [Hd Hsl]
    · iexists sl; iframe
    isplitl [Hps Hdump Hbk]
    · unfold resOwn dumpOwn
      rw [Hp]
      iframe
      isplitr
      · ipureintro; exact Hc
      isplitr
      · ipureintro; exact Hf
      ipureintro; exact Hv
    ipureintro
    refine ⟨Hsuf, Hokc, fun y rest hok h => ?_⟩
    obtain ⟨hokc, h1, h2, h3, h4, hn, hy, he, hr⟩ := Henc y rest hok h
    have hk : uint.nat i = y.dump.length := by rw [hin, hn]; exact uint_nat_W64_len y.dump hy
    obtain ⟨h5, h6⟩ := dump_exit hk he hr
    refine ⟨?_, h6, hokc⟩
    subst h1 h2 h3 h4 h5; rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

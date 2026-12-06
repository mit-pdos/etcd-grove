/-
Lean-first (no Rocq counterpart).

The proof of `dec.pairs`: `u64` of the count, then a loop of `str`s while the flag holds; on an
encoding (and `ok`), the `i`-th turn reads the `i`-th entry.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__pairs
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__str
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

theorem dec.pairs.wp_proof (wp_u64 : dec.u64.spec (GF := GF) (hG := hG))
    (wp_str : dec.str.spec (GF := GF) (hG := hG)) :
    dec.pairs.spec (GF := GF) (hG := hG) := by
  intro d dq bs ok
  wp_start as Hd
  ihave %Hbl : ⌜bs.length < 2 ^ 63⌝ $$ [Hd]
  · unfold decOwn
    icases Hd with ⟨%sl, -, Hsl⟩
    ihave %Hlen := ownSlice_len $$ Hsl
    ipureintro; rw [Hlen.1]; word
  try wp_auto
  wp_apply wp_u64 $$ [$Hd] as %n ⟨%rest1, %ok1, Hd, %Hn⟩
  have D := u64_step Hn
  try wp_auto
  ihave HI : (∃ (i : w64) (psl : GoSlice) (pl : List EPair) (r : List w8) (okc : Bool),
      "i" ∷ i_ptr ↦ i ∗ "ps" ∷ ps_ptr ↦ psl ∗ "Hpl" ∷ psl ↦* pl ∗
      "Hcap" ∷ ownSliceCap EPair psl (DFrac.own 1) ∗ "Hd" ∷ decOwn d dq r okc ∗
      "%Hinv" ∷ ⌜r <:+ bs ∧ (okc = true → ok = true) ∧ uint.nat i ≤ uint.nat n ∧
        ∀ (y : List BoltEnt) (rest : List w8), ok = true → bs = encPairs y ++ rest →
          okc = true ∧ n = W64 y.length ∧ y.length < 2 ^ 63 ∧ pl.map entOf = y.take (uint.nat i) ∧
          r = encEnts (y.drop (uint.nat i)) ++ rest⌝ : IProp GF) $$ [i ps Hd]
  · iexists W64 0, _, [], rest1, ok1
    iframe
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    ipureintro
    refine ⟨D.1, D.2.1, by simp, fun y rest hok h => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := pairs_init D Hbl h
    exact ⟨h1.trans hok, h2, h4, by simp, by simp [h3]⟩
  wp_for HI
  obtain ⟨Hsuf, Hokc, Hin, Henc⟩ := Hinv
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
      iexists r, false, pl.map entOf
      isplitl [Hd Hsl]
      · iexists sl; iframe
      isplitl [Hpl]
      · unfold pairsOwn; iexists pl; iframe; ipureintro; rfl
      ipureintro
      refine ⟨Hsuf, (fun h => by cases h), fun y rest hok h => ?_⟩
      exact absurd (Henc y rest hok h).1 (by simp)
    · rw [ite_eq_left (by simp)]
      try wp_auto
      ihave Hd : decOwn d dq r true $$ [Hd Hsl]
      · unfold decOwn; iexists sl; iframe
      wp_apply wp_str $$ [$Hd] as %s1 ⟨%r1, %o1, Hd, %D1⟩
      try wp_auto
      wp_apply wp_str $$ [$Hd] as %s2 ⟨%r2, %o2, Hd, %D2⟩
      try wp_auto
      wp_apply wp_slice_literal (V := EPair) [{ Key' := s1, Val' := s2 }]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hpl $Hcap $Hsl2] as %psl' ⟨Hpl, Hcap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists i + W64 1, psl', pl ++ [{ Key' := s1, Val' := s2 }], r2, o2
      iframe
      unfold decOwn
      icases Hd with ⟨%sl', Hd, Hsl⟩
      isplitl [Hd Hsl]
      · iexists sl'; iframe
      ipureintro
      have hs := uint_nat_succ_of_ltw i n hin
      have hlt := uint_nat_lt_of_Z i n hin
      rw [hs]
      refine ⟨D2.1.trans (D1.1.trans Hsuf), (fun h => Hokc (D1.2.1 (D2.2.1 h))), ?_,
        fun y rest hok h => ?_⟩
      · omega
      obtain ⟨-, hn, hy, he, hr⟩ := Henc y rest hok h
      have hk : uint.nat i < y.length := by
        rw [← uint_nat_W64_len y hy, ← hn]; exact hlt
      obtain ⟨ho, he', hr'⟩ := pairs_step hk he hr D1 D2
      refine ⟨ho, hn, hy, ?_, hr'⟩
      rw [List.map_append, ← he']; rfl
  · have hin : uint.nat i = uint.nat n := by
      have : ¬ uint.Z i < uint.Z n := Hif
      word
    try wp_auto
    iapply HΦ
    iexists r, okc, pl.map entOf
    isplitl [Hd Hsl]
    · iexists sl; iframe
    isplitl [Hpl]
    · unfold pairsOwn; iexists pl; iframe; ipureintro; rfl
    ipureintro
    refine ⟨Hsuf, Hokc, fun y rest hok h => ?_⟩
    obtain ⟨hokc, hn, hy, he, hr⟩ := Henc y rest hok h
    have hk : uint.nat i = y.length := by rw [hin, hn]; exact uint_nat_W64_len y hy
    obtain ⟨h1, h2⟩ := pairs_exit hk he hr
    exact ⟨h1, h2, hokc⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

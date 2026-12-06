/-
Lean-first (no Rocq counterpart).

The proof of `sameDump`: the lengths, then the loop's invariant is that the buckets before
the index are equal; each bucket by its name and `samePairs`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameDump
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.samePairs
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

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

theorem sameDump.wp_proof (wp_samePairs : samePairs.spec (GF := GF) (hG := hG)) :
    sameDump.spec (GF := GF) (hG := hG) := by
  intro a b d d' dqa dqb
  wp_start as ⟨Ha, Hb⟩
  unfold dumpOwn bktOwn
  icases Ha with ⟨%ba, Ha, Hba⟩
  icases Hb with ⟨%bb, Hb, Hbb⟩
  ihave %Hla := ownSlice_len $$ Ha
  ihave %Hlb := ownSlice_len $$ Hb
  ihave %Hda := BigSepL2.bigSepL2_length $$ Hba
  ihave %Hdb := BigSepL2.bigSepL2_length $$ Hbb
  try wp_auto
  wp_if_destruct
  · have Heq := Hif; clear Hif
    rename_i iu_ptr
    irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
    ihave HI : (∃ (i j : w64),
        "i" ∷ i_ptr ↦ i ∗ "Hiu" ∷ iu_ptr ↦ j ∗
        "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z a.len ∧
          d.take (sint.nat i) = d'.take (sint.nat i)⌝ : IProp GF) $$ [i Hiu]
    · iexists W64 0, _
      iframe
      ipureintro; refine ⟨by word, by word, rfl⟩
    wp_for HI
    wp_if_destruct
    · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.len := ⟨Hi.1, Hif⟩
      have Hb2' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z b.len := by rw [← Heq]; exact Hb'
      list_elem ba (sint.nat i) as w
      list_elem bb (sint.nat i) as w2
      list_elem d (sint.nat i) as e
      list_elem d' (sint.nat i) as e2
      simp only [Hb', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index a (sint.Z i) ba _ w Hi.1 $$ [Ha] as Ha
      · iframe; ipureintro; exact Hw_lookup
      try wp_auto
      simp only [Hb', Hb2', _root_.and_self, ↓reduceIte]
      ihave Hwa := ownSlice_elem_acc (V := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Bkt) (sint.Z i) w a dqa ba Hi.1 Hw_lookup $$ Ha
      icases Hwa with ⟨Hwa, Ha⟩
      ihave Hwb := ownSlice_elem_acc (V := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Bkt) (sint.Z i) w2 b dqb bb Hi.1 Hw2_lookup $$ Hb
      icases Hwb with ⟨Hwb, Hb⟩
      try wp_auto
      ihave Hx := bktName_acc _ w dqa $$ Hwa
      icases Hx with ⟨Hwan, Hwa⟩
      try wp_auto
      simp only [Hb2'.2, Hb2', Hi.1, _root_.and_self, ↓reduceIte, true_and]
      ihave Hx := bktName_acc _ w2 dqb $$ Hwb
      icases Hx with ⟨Hwbn, Hwb⟩
      try wp_auto
      ihave Hwa := Hwa $$ Hwan
      ihave Hwb := Hwb $$ Hwbn
      have Hset1 : ba.set (sint.Z i).toNat w = ba := set_self_of_get ba _ w Hw_lookup
      have Hset2 : bb.set (sint.Z i).toNat w2 = bb := set_self_of_get bb _ w2 Hw2_lookup
      ihave Hx := BigSepL2.bigSepL2_lookup_acc (Φ := fun _ b e => iprop(⌜b.Name' = e.1⌝ ∗
        pairsOwn (GF := GF) dqa b.Pairs' e.2)) Hw_lookup He_lookup $$ Hba
      icases Hx with ⟨⟨%Hna, Hpa⟩, Hba⟩
      ihave Hx := BigSepL2.bigSepL2_lookup_acc (Φ := fun _ b e => iprop(⌜b.Name' = e.1⌝ ∗
        pairsOwn (GF := GF) dqb b.Pairs' e.2)) Hw2_lookup He2_lookup $$ Hbb
      icases Hx with ⟨⟨%Hnb, Hpb⟩, Hbb⟩
      have Hdne : ∀ (P : Prop), ¬ P → (d = d' → P) → ¬ d = d' := fun _ h1 h2 h => h1 (h2 h)
      wp_if_destruct
      · have Hn := Hif; clear Hif
        try wp_auto
        try simp only [Hb'.2, Hb', Hi.1, _root_.and_self, ↓reduceIte, true_and]
        ihave Hx := bktPairs_acc _ w dqa $$ Hwa
        icases Hx with ⟨Hwap, Hwa⟩
        try wp_auto
        try simp only [Hb2'.2, Hb2', Hi.1, _root_.and_self, ↓reduceIte, true_and]
        ihave Hx := bktPairs_acc _ w2 dqb $$ Hwb
        icases Hx with ⟨Hwbp, Hwb⟩
        try wp_auto
        ihave Hwa := Hwa $$ Hwap
        ihave Hwb := Hwb $$ Hwbp
        wp_apply wp_samePairs $$ [$Hpa $Hpb] as %r ⟨Hpa, Hpb, %Hr⟩
        rcases r with _ | _
        · simp only [Bool.not_false]
          try wp_auto
          wp_for_post
          ihave Ha := Ha $$ Hwa
          ihave Hb := Hb $$ Hwb
          ihave Hba := Hba $$ [Hpa]
          · iframe; ipureintro; exact Hna
          ihave Hbb := Hbb $$ [Hpb]
          · iframe; ipureintro; exact Hnb
          rw [Hset1, Hset2, decide_eq_false (fun h => by subst h; rw [He_lookup] at He2_lookup; cases He2_lookup; simp at Hr)]
          iapply HΦ
          isplitl [Ha Hba]
          · iexists ba; iframe
          isplitl [Hb Hbb]
          · iexists bb; iframe
          ipureintro; rfl
        · have He : e = e2 := Prod.ext (by rw [← Hna, ← Hnb, Hn]) (of_decide_eq_true Hr.symm)
          simp only [Bool.not_true]
          try wp_auto
          wp_for_post
          ihave Ha := Ha $$ Hwa
          ihave Hb := Hb $$ Hwb
          ihave Hba := Hba $$ [Hpa]
          · iframe; ipureintro; exact Hna
          ihave Hbb := Hbb $$ [Hpb]
          · iframe; ipureintro; exact Hnb
          rw [Hset1, Hset2]
          iframe
          iexists i + W64 1, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word, List.take_add_one,
            List.take_add_one, Hi.2.2, He_lookup, He2_lookup, He]
      · wp_for_post
        ihave Ha := Ha $$ Hwa
        ihave Hb := Hb $$ Hwb
        ihave Hba := Hba $$ [Hpa]
        · iframe; ipureintro; exact Hna
        ihave Hbb := Hbb $$ [Hpb]
        · iframe; ipureintro; exact Hnb
        rw [Hset1, Hset2, decide_eq_false (fun h => by subst h; rw [He_lookup] at He2_lookup; cases He2_lookup; exact Hif (by rw [Hna, Hnb]))]
        iapply HΦ
        isplitl [Ha Hba]
        · iexists ba; iframe
        isplitl [Hb Hbb]
        · iexists bb; iframe
        ipureintro; rfl
    · have h1 : d.length = sint.nat i := by rw [← Hda]; word
      have h2 : d'.length = sint.nat i := by rw [← Hdb, Hlb.1, ← Heq]; word
      have heq : d = d' := by
        have := Hi.2.2
        rwa [← h1, List.take_length, h1, ← h2, List.take_length] at this
      rw [decide_eq_true heq]
      iapply HΦ
      isplitl [Ha Hba]
      · iexists ba; iframe
      isplitl [Hb Hbb]
      · iexists bb; iframe
      ipureintro; rfl
  · rw [decide_eq_false (fun h => Hif (by
      subst h; exact w64_eq_of_nat _ _ Hla.2 Hlb.2 (by rw [← Hla.1, ← Hlb.1, Hda, Hdb])))]
    iapply HΦ
    isplitl [Ha Hba]
    · iexists ba; iframe
    isplitl [Hb Hbb]
    · iexists bb; iframe
    ipureintro; rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

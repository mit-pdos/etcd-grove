/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `EntriesEqual`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem EntriesEqual.wp_proof : EntriesEqual.spec (GF := GF) (hG := hG) := by
  intro al a bl b
  wp_start as ⟨#Ha, #Hb⟩
  iunfold logRO at Ha Hb
  icases Ha with ⟨%es, #Hes, %Hae⟩
  icases Hb with ⟨%fs, #Hfs, %Hbf⟩
  ihave %Hel := ownSlice_len $$ Hes
  ihave %Hfl := ownSlice_len $$ Hfs
  have Hael := Hae.length_eq
  have Hbfl := Hbf.length_eq
  wp_auto
  wp_if_destruct
  · have hxy : es.length = fs.length := by rw [Hel.1, Hfl.1, Hif]
    have hab : a.length = b.length := by rw [← Hael, ← Hbfl, hxy]
    ihave IH : iprop(∃ (n kv : w64),
        "i" ∷ i_ptr ↦ n ∗ "k" ∷ k_ptr ↦ kv ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z al.len ∧ a.take (sint.nat n) = b.take (sint.nat n)⌝)
        $$ [i k]
    · iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
    wp_for IH
    obtain ⟨hn0, hn1, hnt⟩ := Hn
    wp_if_destruct
    · have Hlt : sint.nat n < es.length := by rw [Hel.1]; word
      have Hltf : sint.nat n < fs.length := hxy ▸ Hlt
      have Hla : sint.nat n < a.length := Hael ▸ Hlt
      have Hlb : sint.nat n < b.length := hab ▸ Hla
      obtain ⟨e, He⟩ : ∃ e, es[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
      obtain ⟨f, Hf⟩ : ∃ f, fs[sint.nat n]? = some f := ⟨_, List.getElem?_eq_getElem Hltf⟩
      have hx := forall₂_get? Hae He (List.getElem?_eq_getElem Hla)
      have hy := forall₂_get? Hbf Hf (List.getElem?_eq_getElem Hlb)
      have Hif' : sint.Z n < sint.Z bl.len := by
        have : sint.nat n < fs.length := Hltf
        rw [Hfl.1] at this; word
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z al.len from ⟨hn0, Hif⟩))]
      wp_apply wp_load_slice_index al (sint.Z n) es DFrac.discard e hn0 $$ [Hes] as -
      · isplitr
        · iexact Hes
        ipureintro; exact He
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z al.len from ⟨hn0, Hif⟩))]
      wp_apply wp_load_slice_index al (sint.Z n) es DFrac.discard e hn0 $$ [Hes] as -
      · isplitr
        · iexact Hes
        ipureintro; exact He
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z bl.len from ⟨hn0, Hif'⟩))]
      wp_apply wp_load_slice_index bl (sint.Z n) fs DFrac.discard f hn0 $$ [Hfs] as -
      · isplitr
        · iexact Hfs
        ipureintro; exact Hf
      try wp_auto
      have hiff := entryRel_fields_iff hx hy
      have hn' : (sint.Z n).toNat = sint.nat n := rfl
      wp_if_destruct
      · try wp_auto
        wp_if_destruct
        · try wp_auto
          wp_if_destruct
          · -- every field equal: on to `k+1`
            try wp_auto
            wp_for_post
            iframe
            iexists _, _
            iframe
            ipureintro
            refine ⟨by word, by word, ?_⟩
            rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word]
            exact take_succ_eq Hla Hlb hnt (hiff.2 ⟨by assumption, by assumption, by simpa using Hif⟩)
          · try wp_auto
            wp_for_post
            try wp_auto
            rw [entriesEqual_false_of Hla Hlb (fun h => Hif (by simpa using (hiff.1 h).2.2))]
            iapply HΦ; ipureintro; trivial
        · try wp_auto
          wp_for_post
          try wp_auto
          rw [entriesEqual_false_of Hla Hlb (fun h => Hif (hiff.1 h).2.1)]
          iapply HΦ; ipureintro; trivial
      · try wp_auto
        wp_for_post
        try wp_auto
        rw [entriesEqual_false_of Hla Hlb (fun h => Hif (hiff.1 h).1)]
        iapply HΦ; ipureintro; trivial
    · try wp_auto
      have hnx : sint.nat n = a.length := by rw [← Hael, Hel.1]; word
      rw [hnx, List.take_length, hab, List.take_length] at hnt
      rw [entriesEqual_true hnt]
      iapply HΦ; ipureintro; trivial
  · try wp_auto
    rw [entriesEqual_false_len (by
      intro h; apply Hif
      rw [← Hael, ← Hbfl, Hel.1, Hfl.1] at h; word)]
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `State.Garbage`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Garbage
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__isGarbage
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.GCLaws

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

theorem State.Garbage.wp_proof
    (wp_isGarbage : State.isGarbage.spec (GF := GF) (hG := hG)) :
    State.Garbage.spec (GF := GF) (hG := hG) := by
  intro p s gs
  wp_start as ⟨#Hs, %Ho⟩
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  ihave #Hv := HMsgs
  iunfold factsRO at Hv
  icases Hv with ⟨%items, #Hitems, #Hrel⟩
  ihave %Hil := ownSlice_len $$ Hitems
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
  rw [State.garbage, gcl_filterM_eq] at Ho
  iapply wp_fupd
  wp_auto
  ihave #Hnil := ownSlice_nil (V := G.Fact) (GF := GF) (DFrac.own 1)
  ihave Hcap0 := ownSliceCap_nil (V := G.Fact) (GF := GF)
  ihave #Hnil2 : iprop([∗list] g;f ∈ ([] : List G.Fact);([] : List Fact), factRO (GF := GF) g f) $$ []
  · iapply BigSepL2.bigSepL2_nil.2; iempintro
  ihave IH : iprop(∃ (k : w64) (vv : G.Fact) (osl : GoSlice) (L : List G.Fact) (acc : List Fact),
      "i" ∷ i_ptr ↦ k ∗ "m" ∷ m_ptr ↦ vv ∗ "out" ∷ out_ptr ↦ osl ∗ "Hout" ∷ osl ↦* L ∗
      "Hcap" ∷ ownSliceCap G.Fact osl (DFrac.own 1) ∗ "#HL" ∷ □ ([∗list] g;f ∈ L;acc, factRO g f) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z g.Msgs'.len ∧
        (s.msgs.drop (sint.nat k)).foldlM (gcl_fstep s.isGarbage) acc = .ok gs⌝) $$ [i m out Hcap0]
  · iexists _, _, slice.nil, [], []
    iframe
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap0
    isplitr
    · imodintro; iexact Hnil2
    ipureintro
    exact ⟨Int.le_refl _, Hil.2, by rw [show sint.nat (W64 0) = 0 from rfl]; simpa using Ho⟩
  wp_for IH
  obtain ⟨hk0, hk1, hkS⟩ := Hk
  wp_if_destruct
  · have Hlt : sint.nat k < s.msgs.length := by rw [← Hl, Hil.1]; word
    have Hlt' : sint.nat k < items.length := by rw [Hl]; exact Hlt
    have Hz : items[sint.nat k]? = some items[sint.nat k] := List.getElem?_eq_getElem Hlt'
    ihave #Hz0 : factRO items[sint.nat k] s.msgs[sint.nat k] $$ [Hrel]
    · iapply BigSepL2.bigSepL2_lookup (Φ := fun _ g f => factRO (GF := GF) g f) Hz
        (List.getElem?_eq_getElem Hlt)
      iexact Hrel
    obtain ⟨c, hc, hkS⟩ := gcl_fold_step Hlt hkS
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z g.Msgs'.len from ⟨hk0, Hif⟩))]
    wp_apply wp_load_slice_index g.Msgs' (sint.Z k) items DFrac.discard _ hk0 $$ [Hitems] as -
    · isplitr
      · iexact Hitems
      ipureintro; exact Hz
    try wp_auto
    have hk1' : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    have hnext : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ sint.Z g.Msgs'.len := by
      constructor <;> word
    wp_apply wp_isGarbage p s items[sint.nat k] s.msgs[sint.nat k] c $$ [Hs Hz0]
    · iframe Hs Hz0; ipureintro; exact hc
    cases c
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, _
      iframe
      isplitr
      · iexact HL
      ipureintro
      refine ⟨hnext.1, hnext.2, ?_⟩
      rw [hk1']; simpa using hkS
    · try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
      · iframe
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, _
      iframe
      isplitr
      · imodintro
        iapply BigSepL2.bigSepL2_snoc.2
        iframe HL Hz0
      ipureintro
      refine ⟨hnext.1, hnext.2, ?_⟩
      rw [hk1']; simpa using hkS
  · have hkn : sint.nat k = s.msgs.length := by rw [← Hl, Hil.1]; word
    rw [hkn] at hkS
    have hacc := gcl_fold_end hkS
    subst hacc
    try wp_auto
    imod ownSlice_persist $$ Hout with #Hout
    imodintro
    iapply HΦ
    iunfold factsRO
    iexists _
    iframe Hout HL

end proof

end HraftCheck
end EtcdGrove
end Perennial

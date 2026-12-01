/- Lean-first (no Rocq counterpart).

`paxosnet.PaxosAddrs`'s proof: three range loops appending, in turn, the acceptors', the learners' and
the clients' paxos addresses to a slice (vsrnet's `Deployment.Addrs` proof, the loops paxos's).
-/
module

public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.PaxosAddrs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.xiang90.paxos.examples.paxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open paxos_dist

theorem PaxosAddrs.wp_proof : PaxosAddrs.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  wp_auto
  iunfold deployRepr at Hd
  icases Hd with ⟨#Ha, #Hl, #Hc⟩
  ihave %Hla := ownSlice_len _ _ _ $$ Ha
  ihave %Hll := ownSlice_len _ _ _ $$ Hl
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  -- the acceptors' addresses
  ihave HI : (∃ (k : Nat) (mv : GoString) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* D.acceptors.take k ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.acceptors.length⌝ : IProp GF)
    $$ [i a «as»]
  · iexists 0, _, slice.nil
    iframe
    isplitl []
    · simp only [List.take_zero]
      iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.acceptors.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Acceptors'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.acceptors[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Acceptors' (sint.Z (W64 (k : Int))) D.acceptors
      DFrac.discard mm h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hmm
    wp_apply wp_slice_literal (V := GoString) [mm]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [hwk, List.take_add_one, hmm, Option.toList_some]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.acceptors.length := by word
    subst hkl
    rw [List.take_length]
    -- the learners' addresses
    ihave HI : (∃ (k : Nat) (mv : GoString) (asl : GoSlice),
        "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
        "Has" ∷ asl ↦* D.acceptors ++ D.learners.take k ∗
        "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
        "%Hk" ∷ ⌜k ≤ D.learners.length⌝ : IProp GF)
      $$ [i a Hasp Has Hcap]
    · iexists 0, _, _
      rw [List.take_zero, List.append_nil]
      iframe
      ipureintro
      omega
    wp_for HI
    wp_if_destruct
    · have hk : k < D.learners.length := by word
      have hc : sint.Z (W64 (k : Int)) < sint.Z v.Learners'.len := by word
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hc, and_self, ↓reduceIte]
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      obtain ⟨mm, hmm⟩ : ∃ mm, D.learners[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index v.Learners' (sint.Z (W64 (k : Int))) D.learners
        DFrac.discard mm h0) $$ [] as -
      · iframe #; ipureintro; rw [hsk]; exact hmm
      wp_apply wp_slice_literal (V := GoString) [mm]
      isplitr
      · ipureintro; rfl
      iintro %csl ⟨Hcsl, -⟩
      wp_apply (wp_slice_append asl _ _ [mm] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
      · iframe
      have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      wp_for_post
      iframe
      iexists (k + 1), _, asl2
      rw [hwk, List.take_add_one, hmm, Option.toList_some, ← List.append_assoc]
      iframe
      ipureintro
      exact hk
    · have hkl : k = D.learners.length := by word
      subst hkl
      rw [List.take_length]
      -- the clients' paxos addresses
      ihave HI : (∃ (k : Nat) (mv : github_com.xiang90.paxos.examples.paxosnet.ClientAddrs) (asl : GoSlice),
          "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
          "Has" ∷ asl ↦* D.acceptors ++ D.learners ++ (D.clients.take k).map paxos_dist.ClientAddrs.paxos ∗
          "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
          "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
        $$ [i c Hasp Has Hcap]
      · iexists 0, _, _
        rw [List.take_zero, List.map_nil, List.append_nil]
        iframe
        ipureintro
        omega
      wp_for HI
      wp_if_destruct
      · have hk : k < D.clients.length := by word
        have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
        have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
        simp only [h0, hc, and_self, ↓reduceIte]
        have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
        obtain ⟨mm, hmm⟩ : ∃ mm, D.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
        wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int))) (D.clients.map ClientAddrs.val)
          DFrac.discard mm.val h0) $$ [] as -
        · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
        wp_apply wp_slice_literal (V := GoString) [mm.paxos]
        isplitr
        · ipureintro; rfl
        iintro %csl ⟨Hcsl, -⟩
        wp_apply (wp_slice_append asl _ _ [mm.paxos] (DFrac.own 1)) $$ [Has Hcap Hcsl]
          as %asl2 ⟨Has, Hcap, -⟩
        · iframe
        have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
          rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
        wp_for_post
        iframe
        iexists (k + 1), _, asl2
        rw [hwk, List.take_add_one, hmm, Option.toList_some, List.map_append, ← List.append_assoc]
        iframe
        ipureintro
        exact hk
      · have hkl : k = D.clients.length := by word
        subst hkl
        rw [List.take_length]
        try wp_auto
        iapply HΦ
        unfold Deployment.paxosAddrs Deployment.cliPaxosAddrs
        iframe

end proof

end github_com.xiang90.paxos.examples.paxosnet

end Perennial

/- Lean-first (no Rocq counterpart).

`epaxosnet.Deployment.Addrs()`'s proof: the master's two addresses in a slice literal, then two range
loops appending each replica's two and each client's three addresses (vsrnet's `Deployment.Addrs`
proof, adapted).
-/
module

public import Epaxos.Spec.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.Deployment__Addrs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open epaxos_dist

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

theorem Deployment.Addrs.wp_proof : Deployment.Addrs.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  wp_auto
  iunfold deployRepr at Hd
  icases Hd with ⟨%Hm, #Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  wp_apply wp_slice_literal (V := GoString) [v.Master']
  isplitr
  · ipureintro; rfl
  iintro %msl ⟨Hmsl, Hmcap⟩
  wp_auto
  -- the replicas' addresses
  ihave HI : (∃ (k : Nat) (mv : GoString) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* [v.Master'] ++ D.replicas.take k ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.replicas.length⌝ : IProp GF)
    $$ [i a «as» Hmsl Hmcap]
  · iexists 0, _, _
    simp only [List.take_zero, List.append_nil]
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.replicas.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Replicas'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.replicas[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Replicas' (sint.Z (W64 (k : Int))) D.replicas
      DFrac.discard mm h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, hmm]
    wp_apply wp_slice_literal (V := GoString) [mm]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [w64_succ, List.take_add_one, hmm, Option.toList_some, List.append_assoc]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.replicas.length := by word
    subst hkl
    rw [List.take_length]
    -- the clients' addresses
    ihave HI : (∃ (k : Nat) (mv : GoString) (asl : GoSlice),
        "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
        "Has" ∷ asl ↦* [v.Master'] ++ D.replicas ++ D.clients.take k ∗
        "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
        "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
      $$ [i a Hasp Has Hcap]
    · iexists 0, _, _
      rw [List.take_zero, List.append_nil]
      iframe
      ipureintro
      omega
    wp_for HI
    wp_if_destruct
    · have hk : k < D.clients.length := by word
      have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      obtain ⟨mm, hmm⟩ : ∃ mm, D.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int))) D.clients
        DFrac.discard mm h0) $$ [] as -
      · iframe #; ipureintro; rw [hsk, hmm]
      wp_apply wp_slice_literal (V := GoString) [mm]
      isplitr
      · ipureintro; rfl
      iintro %csl ⟨Hcsl, -⟩
      wp_apply (wp_slice_append asl _ _ [mm] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
      · iframe
      wp_for_post
      iframe
      iexists (k + 1), _, asl2
      rw [w64_succ, List.take_add_one, hmm, Option.toList_some, List.append_assoc]
      iframe
      ipureintro
      exact hk
    · have hkl : k = D.clients.length := by word
      subst hkl
      rw [List.take_length]
      have hfin : [v.Master'] ++ D.replicas ++ D.clients = D.addrs := by
        rw [Hm]; rfl
      rw [hfin]
      iapply HΦ
      iframe

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial

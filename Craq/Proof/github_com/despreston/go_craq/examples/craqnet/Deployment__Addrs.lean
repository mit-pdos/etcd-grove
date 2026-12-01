/- Lean-first (no Rocq counterpart).

`craqnet.Deployment.Addrs()`'s proof: a slice of the coordinator's address, then four range loops
appending, in turn, the chain machines' net/rpc and configuration addresses and the clients' serve
and configuration addresses (vr's `Deployment.Addrs` proof, adapted).
-/
module

public import Craq.Spec.github_com.despreston.go_craq.examples.craqnet.Deployment__Addrs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.despreston.go_craq.examples.craqnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open craq_dist

theorem Deployment.Addrs.wp_proof : Deployment.Addrs.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  iunfold deployRepr at Hd
  icases Hd with ⟨%Hco, #Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls
  rw [List.length_map] at Hlc
  wp_auto
  wp_apply wp_slice_literal (V := GoString) [D.coordinator]
  isplitr
  · ipureintro; rw [Hco]
  iintro %asl0 ⟨Has0, Hcap0⟩
  wp_auto
  -- the nodes' rpc addresses
  ihave HI : (∃ (k : Nat) (mv : github_com.despreston.go_craq.examples.craqnet.NodeAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "n" ∷ n_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* [D.coordinator] ++
          (D.nodes.take k).map craq_dist.NodeAddrs.rpc ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.nodes.length⌝ : IProp GF)
    $$ [i n «as» Has0 Hcap0]
  · iexists 0, _, _
    rw [List.take_zero, List.map_nil, List.append_nil]
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.nodes.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Nodes'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.nodes[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Nodes' (sint.Z (W64 (k : Int))) (D.nodes.map NodeAddrs.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.rpc]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.rpc] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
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
  · have hkl : k = D.nodes.length := by word
    subst hkl
    rw [List.take_length]

    -- the nodes' conf addresses
    ihave HI : (∃ (k : Nat) (mv : github_com.despreston.go_craq.examples.craqnet.NodeAddrs) (asl : GoSlice),
        "i" ∷ i_ptr ↦ W64 k ∗ "n" ∷ n_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
        "Has" ∷ asl ↦* [D.coordinator] ++ (D.nodes.map craq_dist.NodeAddrs.rpc) ++
            (D.nodes.take k).map craq_dist.NodeAddrs.conf ∗
        "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
        "%Hk" ∷ ⌜k ≤ D.nodes.length⌝ : IProp GF)
      $$ [i n Hasp Has Hcap]
    · iexists 0, _, _
      rw [List.take_zero, List.map_nil, List.append_nil]
      iframe
      ipureintro
      omega
    wp_for HI
    wp_if_destruct
    · have hk : k < D.nodes.length := by word
      have hc : sint.Z (W64 (k : Int)) < sint.Z v.Nodes'.len := by word
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hc, and_self, ↓reduceIte]
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      obtain ⟨mm, hmm⟩ : ∃ mm, D.nodes[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index v.Nodes' (sint.Z (W64 (k : Int))) (D.nodes.map NodeAddrs.val)
        DFrac.discard mm.val h0) $$ [] as -
      · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
      wp_apply wp_slice_literal (V := GoString) [mm.conf]
      isplitr
      · ipureintro; rfl
      iintro %csl ⟨Hcsl, -⟩
      wp_apply (wp_slice_append asl _ _ [mm.conf] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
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
    · have hkl : k = D.nodes.length := by word
      subst hkl
      rw [List.take_length]

      -- the clients' serve addresses
      ihave HI : (∃ (k : Nat) (mv : github_com.despreston.go_craq.examples.craqnet.ClientAddrs) (asl : GoSlice),
          "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
          "Has" ∷ asl ↦* [D.coordinator] ++ (D.nodes.map craq_dist.NodeAddrs.rpc) ++ (D.nodes.map craq_dist.NodeAddrs.conf) ++
              (D.clients.take k).map craq_dist.ClientAddrs.serve ∗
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
        wp_apply wp_slice_literal (V := GoString) [mm.serve]
        isplitr
        · ipureintro; rfl
        iintro %csl ⟨Hcsl, -⟩
        wp_apply (wp_slice_append asl _ _ [mm.serve] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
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

        -- the clients' conf addresses
        ihave HI : (∃ (k : Nat) (mv : github_com.despreston.go_craq.examples.craqnet.ClientAddrs) (asl : GoSlice),
            "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
            "Has" ∷ asl ↦* [D.coordinator] ++ (D.nodes.map craq_dist.NodeAddrs.rpc) ++ (D.nodes.map craq_dist.NodeAddrs.conf) ++ (D.clients.map craq_dist.ClientAddrs.serve) ++
                (D.clients.take k).map craq_dist.ClientAddrs.conf ∗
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
          wp_apply wp_slice_literal (V := GoString) [mm.conf]
          isplitr
          · ipureintro; rfl
          iintro %csl ⟨Hcsl, -⟩
          wp_apply (wp_slice_append asl _ _ [mm.conf] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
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

          rw [show [D.coordinator] ++ (D.nodes.map craq_dist.NodeAddrs.rpc) ++ (D.nodes.map craq_dist.NodeAddrs.conf) ++ (D.clients.map craq_dist.ClientAddrs.serve) ++ (D.clients.map craq_dist.ClientAddrs.conf) = D.addrs from rfl]
          iapply HΦ
          iexact Has


end proof

end github_com.despreston.go_craq.examples.craqnet

end Perennial

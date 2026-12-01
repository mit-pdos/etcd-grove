/- Lean-first (no Rocq counterpart).

`vsrnet.Deployment.Addrs()`'s proof: five range loops appending, in turn, the servers' go-vsr
addresses, their configuration addresses, and the clients' serve, configuration and go-vsr
addresses to a slice (hraftnet's `Deployment.Addrs` proof, five times).
-/
module

public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment__Addrs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open vr_dist

theorem Deployment.Addrs.wp_proof : Deployment.Addrs.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  wp_auto
  iunfold deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls
  rw [List.length_map] at Hlc
  -- the servers' vsr addresses
  ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ServerAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.servers.take k).map vr_dist.ServerAddrs.vsr ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF)
    $$ [i s «as»]
  · iexists 0, _, slice.nil
    iframe
    isplitl []
    · simp only [List.take_zero, List.map_nil]
      iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.servers.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map ServerAddrs.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.vsr]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.vsr] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [hwk, List.take_add_one, hmm, Option.toList_some, List.map_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.servers.length := by word
    subst hkl
    rw [List.take_length]
    -- the servers' conf addresses
    ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ServerAddrs) (asl : GoSlice),
        "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
        "Has" ∷ asl ↦* (D.servers.map vr_dist.ServerAddrs.vsr) ++
            (D.servers.take k).map vr_dist.ServerAddrs.conf ∗
        "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
        "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF)
      $$ [i s Hasp Has Hcap]
    · iexists 0, _, _
      rw [List.take_zero, List.map_nil, List.append_nil]
      iframe
      ipureintro
      omega
    wp_for HI
    wp_if_destruct
    · have hk : k < D.servers.length := by word
      have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
      have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
      simp only [h0, hc, and_self, ↓reduceIte]
      have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
      obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
      wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map ServerAddrs.val)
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
    · have hkl : k = D.servers.length := by word
      subst hkl
      rw [List.take_length]
      -- the clients' serve addresses
      ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ClientAddrs) (asl : GoSlice),
          "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
          "Has" ∷ asl ↦* (D.servers.map vr_dist.ServerAddrs.vsr) ++ (D.servers.map vr_dist.ServerAddrs.conf) ++
              (D.clients.take k).map vr_dist.ClientAddrs.serve ∗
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
        ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ClientAddrs) (asl : GoSlice),
            "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
            "Has" ∷ asl ↦* (D.servers.map vr_dist.ServerAddrs.vsr) ++ (D.servers.map vr_dist.ServerAddrs.conf) ++ (D.clients.map vr_dist.ClientAddrs.serve) ++
                (D.clients.take k).map vr_dist.ClientAddrs.conf ∗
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
          -- the clients' vsr addresses
          ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ClientAddrs) (asl : GoSlice),
              "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
              "Has" ∷ asl ↦* (D.servers.map vr_dist.ServerAddrs.vsr) ++ (D.servers.map vr_dist.ServerAddrs.conf) ++ (D.clients.map vr_dist.ClientAddrs.serve) ++ (D.clients.map vr_dist.ClientAddrs.conf) ++
                  (D.clients.take k).map vr_dist.ClientAddrs.vsr ∗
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
            wp_apply wp_slice_literal (V := GoString) [mm.vsr]
            isplitr
            · ipureintro; rfl
            iintro %csl ⟨Hcsl, -⟩
            wp_apply (wp_slice_append asl _ _ [mm.vsr] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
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
            rw [show (D.servers.map vr_dist.ServerAddrs.vsr) ++ (D.servers.map vr_dist.ServerAddrs.conf) ++ (D.clients.map vr_dist.ClientAddrs.serve) ++ (D.clients.map vr_dist.ClientAddrs.conf) ++ (D.clients.map vr_dist.ClientAddrs.vsr) = D.addrs from rfl]
            iapply HΦ
            iexact Has

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet

end Perennial

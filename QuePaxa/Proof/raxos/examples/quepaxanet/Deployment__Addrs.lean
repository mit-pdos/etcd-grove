/- Lean-first (no Rocq counterpart).

`swiftnet.Deployment.Addrs()`'s proof: the master's two addresses in a slice literal, then two range
loops appending each replica's two and each client's three addresses (vsrnet's `Deployment.Addrs`
proof, adapted).
-/
module

public import QuePaxa.Spec.raxos.examples.quepaxanet.Deployment__Addrs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace raxos.examples.quepaxanet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open quepaxa_dist

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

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
  -- the servers' three addresses each
  ihave HI : (∃ (k : Nat) (mv : raxos.examples.quepaxanet.ServerAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.servers.take k).flatMap (fun s => [s.proxy, s.recorder, s.conf]) ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF)
    $$ [i s «as»]
  · iexists 0, _, slice.nil
    iframe
    isplitl []
    · simp only [List.take_zero, List.flatMap_nil]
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
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map ServerAddrs.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.proxy]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.proxy] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    wp_apply wp_slice_literal (V := GoString) [mm.recorder]
    isplitr
    · ipureintro; rfl
    iintro %csl2 ⟨Hcsl2, -⟩
    wp_apply (wp_slice_append asl2 _ _ [mm.recorder] (DFrac.own 1)) $$ [Has Hcap Hcsl2] as %asl3 ⟨Has, Hcap, -⟩
    · iframe
    wp_apply wp_slice_literal (V := GoString) [mm.conf]
    isplitr
    · ipureintro; rfl
    iintro %csl3 ⟨Hcsl3, -⟩
    wp_apply (wp_slice_append asl3 _ _ [mm.conf] (DFrac.own 1)) $$ [Has Hcap Hcsl3] as %asl4 ⟨Has, Hcap, -⟩
    · iframe
    wp_for_post
    iframe
    iexists (k + 1), _, asl4
    rw [w64_succ, List.take_add_one, hmm, Option.toList_some, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.servers.length := by word
    subst hkl
    rw [List.take_length]
    -- the clients' three addresses each
    ihave HI : (∃ (k : Nat) (mv : raxos.examples.quepaxanet.ClientAddrs) (asl : GoSlice),
        "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
        "Has" ∷ asl ↦* D.servers.flatMap (fun s => [s.proxy, s.recorder, s.conf]) ++
            (D.clients.take k).flatMap (fun c => [c.client, c.conf, c.serve]) ∗
        "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
        "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
      $$ [i c Hasp Has Hcap]
    · iexists 0, _, _
      rw [List.take_zero, List.flatMap_nil, List.append_nil]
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
      wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int))) (D.clients.map ClientAddrs.val)
        DFrac.discard mm.val h0) $$ [] as -
      · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
      wp_apply wp_slice_literal (V := GoString) [mm.client]
      isplitr
      · ipureintro; rfl
      iintro %csl ⟨Hcsl, -⟩
      wp_apply (wp_slice_append asl _ _ [mm.client] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
      · iframe
      wp_apply wp_slice_literal (V := GoString) [mm.conf]
      isplitr
      · ipureintro; rfl
      iintro %csl2 ⟨Hcsl2, -⟩
      wp_apply (wp_slice_append asl2 _ _ [mm.conf] (DFrac.own 1)) $$ [Has Hcap Hcsl2] as %asl3 ⟨Has, Hcap, -⟩
      · iframe
      wp_apply wp_slice_literal (V := GoString) [mm.serve]
      isplitr
      · ipureintro; rfl
      iintro %csl3 ⟨Hcsl3, -⟩
      wp_apply (wp_slice_append asl3 _ _ [mm.serve] (DFrac.own 1)) $$ [Has Hcap Hcsl3] as %asl4 ⟨Has, Hcap, -⟩
      · iframe
      wp_for_post
      iframe
      iexists (k + 1), _, asl4
      rw [w64_succ, List.take_add_one, hmm, Option.toList_some, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append]
      iframe
      ipureintro
      exact hk
    · have hkl : k = D.clients.length := by word
      subst hkl
      rw [List.take_length]
      have hfin : D.servers.flatMap (fun s => [s.proxy, s.recorder, s.conf]) ++
          D.clients.flatMap (fun c => [c.client, c.conf, c.serve]) = D.addrs := rfl
      rw [hfin]
      iapply HΦ
      iframe

end proof

end raxos.examples.quepaxanet

end Perennial

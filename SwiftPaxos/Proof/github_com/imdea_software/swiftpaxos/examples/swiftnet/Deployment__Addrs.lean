/- Lean-first (no Rocq counterpart).

`swiftnet.Deployment.Addrs()`'s proof: the master's two addresses in a slice literal, then two range
loops appending each replica's two and each client's three addresses (vsrnet's `Deployment.Addrs`
proof, adapted).
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.Deployment__Addrs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open swiftpaxos_dist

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
  rw [List.length_map] at Hls
  rw [List.length_map] at Hlc
  wp_apply wp_slice_literal (V := GoString) [v.Master'.Addr', v.Master'.Conf']
  isplitr
  · ipureintro; rfl
  iintro %msl ⟨Hmsl, Hmcap⟩
  wp_auto
  -- the replicas' two addresses each
  ihave HI : (∃ (k : Nat) (mv : github_com.imdea_software.swiftpaxos.examples.swiftnet.ServerAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* [v.Master'.Addr', v.Master'.Conf'] ++
          (D.replicas.take k).flatMap (fun s => [s.addr, s.conf]) ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.replicas.length⌝ : IProp GF)
    $$ [i s «as» Hmsl Hmcap]
  · iexists 0, _, _
    simp only [List.take_zero, List.flatMap_nil, List.append_nil]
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
    wp_apply (wp_load_slice_index v.Replicas' (sint.Z (W64 (k : Int))) (D.replicas.map ServerAddrs.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.addr]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.addr] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    wp_apply wp_slice_literal (V := GoString) [mm.conf]
    isplitr
    · ipureintro; rfl
    iintro %csl2 ⟨Hcsl2, -⟩
    wp_apply (wp_slice_append asl2 _ _ [mm.conf] (DFrac.own 1)) $$ [Has Hcap Hcsl2] as %asl3 ⟨Has, Hcap, -⟩
    · iframe
    wp_for_post
    iframe
    iexists (k + 1), _, asl3
    rw [w64_succ, List.take_add_one, hmm, Option.toList_some, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.replicas.length := by word
    subst hkl
    rw [List.take_length]
    -- the clients' three addresses each
    ihave HI : (∃ (k : Nat) (mv : github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientAddrs) (asl : GoSlice),
        "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
        "Has" ∷ asl ↦* [v.Master'.Addr', v.Master'.Conf'] ++
            D.replicas.flatMap (fun s => [s.addr, s.conf]) ++
            (D.clients.take k).flatMap (fun c => [c.serve, c.conf, c.start]) ∗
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
      wp_apply wp_slice_literal (V := GoString) [mm.serve]
      isplitr
      · ipureintro; rfl
      iintro %csl ⟨Hcsl, -⟩
      wp_apply (wp_slice_append asl _ _ [mm.serve] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
      · iframe
      wp_apply wp_slice_literal (V := GoString) [mm.conf]
      isplitr
      · ipureintro; rfl
      iintro %csl2 ⟨Hcsl2, -⟩
      wp_apply (wp_slice_append asl2 _ _ [mm.conf] (DFrac.own 1)) $$ [Has Hcap Hcsl2] as %asl3 ⟨Has, Hcap, -⟩
      · iframe
      wp_apply wp_slice_literal (V := GoString) [mm.start]
      isplitr
      · ipureintro; rfl
      iintro %csl3 ⟨Hcsl3, -⟩
      wp_apply (wp_slice_append asl3 _ _ [mm.start] (DFrac.own 1)) $$ [Has Hcap Hcsl3] as %asl4 ⟨Has, Hcap, -⟩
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
      have hfin : [v.Master'.Addr', v.Master'.Conf'] ++ D.replicas.flatMap (fun s => [s.addr, s.conf]) ++
          D.clients.flatMap (fun c => [c.serve, c.conf, c.start]) = D.addrs := by
        rw [Hm]; rfl
      rw [hfin]
      iapply HΦ
      iframe

end proof

end github_com.imdea_software.swiftpaxos.examples.swiftnet

end Perennial

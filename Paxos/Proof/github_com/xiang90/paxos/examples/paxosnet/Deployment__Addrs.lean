/- Lean-first (no Rocq counterpart).

`paxosnet.Deployment.Addrs()`'s proof: `PaxosAddrs(d)` (its spec), then a range loop appending the
clients' serve addresses.
-/
module

public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.Deployment__Addrs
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

theorem Deployment.Addrs.wp_proof (wp_PaxosAddrs : PaxosAddrs.spec (GF := GF) (hG := hG)) :
    Deployment.Addrs.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  wp_auto
  wp_apply (wp_PaxosAddrs v D) as %psl ⟨Hpsl, Hpcap⟩
  · iframe #
  iunfold deployRepr at Hd
  icases Hd with ⟨#Ha, #Hl, #Hc⟩
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  ihave HI : (∃ (k : Nat) (mv : github_com.xiang90.paxos.examples.paxosnet.ClientAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* D.paxosAddrs ++ (D.clients.take k).map paxos_dist.ClientAddrs.serve ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
    $$ [i c «as» Hpsl Hpcap]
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
    try wp_auto
    iapply HΦ
    unfold Deployment.addrs Deployment.serveAddrs
    iframe

end proof

end github_com.xiang90.paxos.examples.paxosnet

end Perennial

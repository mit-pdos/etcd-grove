/- Lean-first (no Rocq counterpart).

vr's functions over the deployment value (`vsrnet.go`): `replicas(d)` (the members: every server's
go-vsr address) and `serveAddrs(d)` (the clients' serve addresses), each a range loop appending to a
new slice (as `Deployment.Addrs()`'s proof).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployRepr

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

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

/-- `replicas(d)`: a new slice of the members (every server's go-vsr address). -/
theorem replicas.wp_proof (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment) (D : vr_dist.Deployment) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ vr_dist.deployRepr v D }}
      (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.replicas)) (Val #v))
    {{ (sl : GoSlice), RET #sl; sl ↦* D.members }} := by
  wp_start as #Hd
  wp_auto
  iunfold vr_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hl
  ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ServerAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗ "Hasp" ∷ ms_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.servers.take k).map vr_dist.ServerAddrs.vsr ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF)
    $$ [i s «ms»]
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
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map vr_dist.ServerAddrs.val)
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
    iapply HΦ
    rw [show D.members = D.servers.map vr_dist.ServerAddrs.vsr from rfl]
    iexact Has

/-- `serveAddrs(d)`: a new slice of the clients' serve addresses. -/
theorem serveAddrs.wp_proof (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment) (D : vr_dist.Deployment) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ vr_dist.deployRepr v D }}
      (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.serveAddrs)) (Val #v))
    {{ (sl : GoSlice), RET #sl; sl ↦* D.serveAddrs }} := by
  wp_start as #Hd
  wp_auto
  iunfold vr_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hl := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hl
  ihave HI : (∃ (k : Nat) (mv : github_com.tangledbytes.go_vsr.examples.vsrnet.ClientAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.clients.take k).map vr_dist.ClientAddrs.serve ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
    $$ [i c «as»]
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
  · have hk : k < D.clients.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int))) (D.clients.map vr_dist.ClientAddrs.val)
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
    rw [hwk, List.take_add_one, hmm, Option.toList_some, List.map_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.clients.length := by word
    subst hkl
    rw [List.take_length]
    iapply HΦ
    rw [show D.serveAddrs = D.clients.map vr_dist.ClientAddrs.serve from rfl]
    iexact Has

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial

/- Lean-first (no Rocq counterpart).

`serveAddrs(d)`: a range loop appending each client's serve address (`Deployment.Addrs`' client loop,
`Deployment__Addrs.lean`): a new slice of `D.serveAddrs`.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.DeployRepr

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace raxos.examples.quepaxanet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open quepaxa_dist

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

/-- Of a Go value `v` holding `D`, `serveAddrs(v)` returns a new slice of the clients' serve
addresses. -/
theorem serveAddrs.wp_proof (v : raxos.examples.quepaxanet.Deployment) (D : quepaxa_dist.Deployment) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet ∗ deployRepr v D }}
      (App (Val (@! raxos.examples.quepaxanet.serveAddrs)) (Val #v))
    {{ (sl : GoSlice), RET #sl; sl ↦* D.serveAddrs ∗ ownSliceCap GoString sl (DFrac.own 1) }} := by
  wp_start as #Hd
  wp_auto
  iunfold deployRepr at Hd
  icases Hd with ⟨#Hs, #Hc⟩
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  ihave HI : (∃ (k : Nat) (mv : raxos.examples.quepaxanet.ClientAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.clients.take k).map ClientAddrs.serve ∗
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
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [w64_succ, List.take_add_one, hmm, Option.toList_some, List.map_append]
    simp only [List.map_cons, List.map_nil]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.clients.length := by word
    subst hkl
    rw [List.take_length]
    iapply HΦ
    iframe

end proof

end raxos.examples.quepaxanet

end Perennial

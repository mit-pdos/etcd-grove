/-
`rserver.peers`'s proof (hraft_robust; the copy of hraftnet's, `peers.lean`): the range over the deployment's servers, inserting server `i + 1`'s raft
address to its net/rpc address.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.peers
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.serverAddr

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

set_option goose.wp.extras true

attribute [-instance] pure_wp_slice_for_range

theorem peers.wp_proof (wp_serverAddr : serverAddr.spec (GF := GF)) : peers.spec (GF := GF) := by
  intro v D
  wp_start as #Hrepr
  iunfold hraft_dist.deployRepr at Hrepr
  icases Hrepr with ⟨#Hsv, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsv
  simp only [List.length_map] at Hlen
  have hL : (D.ns : Int) = sint.Z v.Servers'.len := by
    rw [show D.ns = D.servers.length from rfl, Hlen.1]; exact Int.toNat_of_nonneg Hlen.2
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoString) github_com.hashicorp.raft.ServerAddress.ty
    go.string) as %mp Hm
  try wp_auto
  irename i => Hiv
  unfold slice.forRange
  try wp_auto
  rename_i ip0
  ihave HI : (∃ (k : Nat) (sv : github_com.hashicorp.raft.examples.hraftnet.Member) (iv : w64), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "s" ∷ s_ptr ↦ sv ∗
      "Hiv" ∷ ip0 ↦ iv ∗ "Hm" ∷ mp ↦$ peersUpTo D.srvA k ∗ "%Hk" ∷ ⌜k ≤ D.ns⌝ : IProp GF) $$ [i s Hiv Hm]
  · iexists 0, _, _
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hk : k < D.ns
  · have hkl : (k : Int) < sint.Z v.Servers'.len := by omega
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    try wp_auto
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ x, D.servers[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    have hx : (D.servers.map hraft_dist.Member.val)[k]? = some (hraft_dist.Member.val mm) := by simp [hmm]
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map hraft_dist.Member.val)
      DFrac.discard (hraft_dist.Member.val mm) h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hx
    try wp_auto
    wp_apply wp_serverAddr
    wp_apply (wp_mapInsert github_com.hashicorp.raft.ServerAddress.ty mp _ _ _) $$ [$Hm] as Hm
    wp_for_post
    iframe
    iexists k + 1, _, _
    have hw : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
    rw [hw]
    have hga : D.srvA.getD k go!"" = mm.rpc := by
      simp [hraft_dist.Deployment.srvA, List.getD_eq_getElem?_getD, hmm]
    have hsid : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := hw
    simp only [peersUpTo, hga]
    iframe
    ipureintro; omega
  · have hkl : (k : Int) ≥ sint.Z v.Servers'.len := by omega
    have hc : ¬ sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hkl : k = D.ns := by omega
    subst hkl
    try wp_auto
    iapply HΦ
    iframe

end proof

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial

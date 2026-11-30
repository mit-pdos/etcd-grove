/-
`hraftnet.serverConns`'s proof: `NewConn` of each server's net/rpc address in `d` (a range loop over
`d.Servers`), appended.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.serverConns
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rpctransport.NewConn

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.hraftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : Net.NetProtoGS]
variable [rpcsem : rpctransport.Assumptions] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem serverConns.wp_proof
    (wp_NewConn : rpctransport.NewConn.spec (GF := GF) (hG := hG)) :
    serverConns.spec (GF := GF) (hG := hG) := by
  intro W v D
  wp_start as ⟨#Hd, #Has, %Hrb⟩
  wp_auto
  iunfold hraft_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, -⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  ihave HI : (∃ (k : Nat) (mv : Member), "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗
      "Hcs" ∷ (∃ (cs : GoSlice) (ps : List Loc), cs_ptr ↦ cs ∗ cs ↦* ps ∗
        ownSliceCap Loc cs (DFrac.own 1) ∗ ⌜ps.length = k⌝ ∗
        [∗list] k ↦ p ∈ ps, rpctransport.isConn p W (D.srvA.getD k go!"")) ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF) $$ [i s cs]
  · iexists 0, _
    iframe
    isplitl [cs]
    · iexists slice.nil, []
      iframe cs
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_nil
      isplitr
      · ipureintro; rfl
      iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro; omega
  wp_for HI
  wp_if_destruct
  · icases Hcs with ⟨%cs, %ps, Hcp, Hps, Hcap, %Hpl, #Hpcs⟩
    have hk : k < D.servers.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map hraft_dist.Member.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    have had : D.srvA[k]? = some mm.rpc := by
      simp [hraft_dist.Deployment.srvA, hmm]
    ihave #Hra := BigSepL.bigSepL_lookup had $$ Has
    (try wp_auto)
    wp_apply (wp_NewConn W mm.rpc) $$ [$Hra] as %p #Hp
    · ipureintro; exact Hrb
    wp_apply wp_slice_literal (V := Loc) [p]
    isplitr
    · ipureintro; rfl
    iintro %lp ⟨Hl, -⟩
    wp_apply wp_slice_append (V := Loc) $$ [$Hps $Hcap $Hl] as %cs2 ⟨Hcs2, Hcap2, -⟩
    (try wp_auto)
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _
    rw [hwk]
    iframe
    isplitl [Hcp Hcs2 Hcap2]
    · iexists cs2, ps ++ [p]
      iframe
      isplitr
      · ipureintro; simp [Hpl]
      iapply BigSepL.bigSepL_snoc.2
      iframe Hpcs
      rw [Hpl]
      have ha : mm.rpc = D.srvA.getD k go!"" := by simp [List.getD_eq_getElem?_getD, had]
      rw [← ha]
      iexact Hp
    ipureintro; omega
  · icases Hcs with ⟨%cs, %ps, Hcp, Hps, Hcap, %Hpl, #Hpcs⟩
    have hkl : k = D.servers.length := by word
    (try wp_auto)
    iapply HΦ
    iexists ps
    iframe Hps Hpcs
    ipureintro; rw [Hpl, hkl]

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial

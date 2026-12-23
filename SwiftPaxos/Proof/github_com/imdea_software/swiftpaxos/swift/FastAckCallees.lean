/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/swift/FastAckCallees.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
`fastAckFromLeader`'s acceptance path's callees and facts (round 11, notes/prove-swift.md §17):
* `sp.depsIn_not_self`, `sp.preacc_notSelf`, `swift.preacc_notSelf_row`: a pre-acceptance's
  dependencies do not contain the command (`PInv.pre_ok`: `D = depsIn … y`), so a follower's
  `depsOk` (which allows `d = x`) gives N2 (`swift.depsOk_N2`);
* `swift.SHashesEq.specAny`: the comparison on any lists returns some Boolean (its value only
  decides what is sent; any is safe for the proof), as `swift.Dep.Equals.specAnyV` (DepEqualsV.lean);
* `swift.Batcher.SendLightSlowAck.specI`/`SendLightSlowAckClient.specI`: the batcher's slow-ack
  operations (`batchSlowP`, read-only ack).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.RecSync
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.NewSpecs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.AcceptLDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.SeqBound
public import Perennial.Proof.bytes
import all SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.swift.Inv
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.swift.FastAckCalleesDefs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace sp

section ghost
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [π : NetProtoGS] [GobFmt] [SwCfg]
variable {γ : Names} {γc γm γl : GName}

end ghost
end sp

section dstep
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwCfg]
variable [swift.Assumptions]

end dstep

section specs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwiftKitDeps] [SwCfg]
variable [swift.Assumptions]

end specs

section proofs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwiftKitDeps] [SwCfg]
variable [swift.Assumptions]

theorem swift.Batcher.SendLightSlowAck.wp_proof : swift.Batcher.SendLightSlowAck.specI (hG := hG) := by
  intro γ γc γm rp b l
  wp_start as ⟨#Hb, Hop⟩
  iunfold swift.batcherH at Hb
  icases Hb with ⟨%fa, %ls, %γ1, %γ2, #Hbs, #Hfa, #Hls⟩
  ihave #Hbs2 := Hbs
  iStructNamedPrefix Hbs2 "B"
  wp_auto
  wp_apply wp_bag_send (t := swift.BatcherOp.ty) γ2 ls _ (swift.batchSlowP γ γc γm rp) $$ [Hop]
  · iframe Hls
    iunfold swift.slowOpP at Hop
    icases Hop with ⟨%N, %me, %sa, %s, #Hc, #Hl, %Hs, #Hok⟩
    iunfold swift.batchSlowP
    iexists N, me, l, sa, s
    iframe Hc Hl Hok
    ipureintro; exact ⟨rfl, Hs⟩
  iapply HΦ; itrivial

theorem swift.Batcher.SendLightSlowAckClient.wp_proof :
    swift.Batcher.SendLightSlowAckClient.specI (hG := hG) := by
  intro γ γc γm rp b l cid
  wp_start as ⟨#Hb, Hop⟩
  iunfold swift.batcherH at Hb
  icases Hb with ⟨%fa, %ls, %γ1, %γ2, #Hbs, #Hfa, #Hls⟩
  ihave #Hbs2 := Hbs
  iStructNamedPrefix Hbs2 "B"
  wp_auto
  wp_apply wp_bag_send (t := swift.BatcherOp.ty) γ2 ls _ (swift.batchSlowP γ γc γm rp) $$ [Hop]
  · iframe Hls
    iunfold swift.slowOpP at Hop
    icases Hop with ⟨%N, %me, %sa, %s, #Hc, #Hl, %Hs, #Hok⟩
    iunfold swift.batchSlowP
    iexists N, me, l, sa, s
    iframe Hc Hl Hok
    ipureintro; exact ⟨rfl, Hs⟩
  iapply HΦ; itrivial

theorem swift.SHashesEq.wp_proofAny [bytes.Assumptions] (wp_Equal : bytes.Equal.spec (GF := netDistGF)) :
    swift.SHashesEq.specAny (hG := hG) := by
  intro s1 s2 l1 l2
  wp_start as ⟨#Hs1, #Hs2⟩
  ihave %Hl1 := ownSlice_len $$ Hs1
  ihave %Hl2 := ownSlice_len $$ Hs2
  wp_auto
  wp_if_destruct
  rotate_left
  · iapply HΦ; itrivial
  ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z s1.len⌝ : IProp netDistGF) $$ [i]
  · iexists _; iframe; ipureintro; refine ⟨by word, by word⟩
  wp_for HI
  wp_if_destruct
  · have hil : sint.nat i < l1.length := by word
    obtain ⟨x, hx⟩ : ∃ x, l1[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem hil⟩
    rw [if_pos (by word)]
    wp_apply (wp_load_slice_index (V := swift.SHash) s1 (sint.Z i) l1 _ x
      Hi.1) $$ [Hs1] as -
    · iframe #; ipureintro; rw [show (sint.Z i).toNat = sint.nat i by word, hx]
    have Hleq : s1.len = s2.len := by assumption
    icases typedPointsto_split _ _ _ $$ h with h
    simp only [TypedPointsto.typedPointstoDef]
    icases h with ⟨H, -⟩
    ipersist H
    ihave #Hh := swift.slice_array_dq' _ 32 _ DFrac.discard (by decide) $$ H
    ihave HJ : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s2.len⌝ : IProp netDistGF) $$ [i]
    · iexists _; iframe; ipureintro; word
    wp_for HJ
    wp_if_destruct
    · have hkl : sint.nat k < l2.length := by word
      obtain ⟨y, hy⟩ : ∃ y, l2[sint.nat k]? = some y := ⟨_, List.getElem?_eq_getElem hkl⟩
      rw [if_pos (by word)]
      wp_apply (wp_load_slice_index (V := swift.SHash) s2 (sint.Z k) l2 _ y
        Hk.1) $$ [Hs2] as -
      · iframe #; ipureintro; rw [show (sint.Z k).toNat = sint.nat k by word, hy]
      icases typedPointsto_split _ _ _ $$ g with g
      simp only [TypedPointsto.typedPointstoDef]
      icases g with ⟨G, -⟩
      ipersist G
      ihave #Hg := swift.slice_array_dq' _ 32 _ DFrac.discard (by decide) $$ G
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0, go.arrayIndexRef_0,
        show W64 32 - W64 0 = W64 32 from rfl]
      wp_apply wp_Equal $$ [Hh Hg] as -
      · iframe #
      wp_if_destruct
      · wp_for_post
        wp_for_post
        iframe
        iexists _
        iframe
        ipureintro
        refine ⟨by word, by word⟩
      · wp_for_post
        iframe
        iexists _
        iframe
        ipureintro; word
    · wp_for_post
      iapply HΦ; itrivial
  · iapply HΦ; itrivial

end proofs

end Perennial.github_com.imdea_software.swiftpaxos

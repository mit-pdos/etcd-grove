/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/swiftnet/OrchNew.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
The orchestrator's `configure(d, conf, cs)` (`swiftnet.go`), over the deployment `d`: it sends the
configuration to the master (`d.Master.Conf`) and to every replica (`d.Replicas[i].Conf`)
(`Conf.encode(nil)`, protocol `conf.dialP`) and to every client machine (`d.Clients[c].Conf`,
`Conf.encode(mine(cs, c))`, protocol `conf.dialPC`), each until it acknowledges. The configuration
is written (`conf.write`, by `Orch`) before; each acknowledgment of a replica's or a client
machine's configuration address carries its prediction's registration (`conf.ackQP`), so after the
third loop every registration of the configuration holds (`sp.allPredsReg`); then it sends the
configuration again to every client machine's start address (`d.Clients[c].Start`, `conf.startP`,
which carries the registrations: the client machines connect only after it). `sendConf` is a callee
(`sendConf.spec`, `OrchSend.lean`). (Until B3b-os, 2026-12-01, `New(addrs)` over the kit's literal
addresses, `at(addrs, k)`.)
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.OrchPartsDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Deps
public import Perennial.Proof.time
public import Perennial.Proof.log
public import Net.Spec.log.Println

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace orch


/-! ## `configure` -/

section proofs
variable [go_gctx : GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC netDistGF] [sem : go.Semantics] [SwiftNetPkgState netDistGF] [SwiftHyps netDistGF] [SwiftBufioDeps netDistGF] [SwiftNetDeps netDistGF] [SwCfg]
variable [examples.swiftnet.Assumptions]

set_option goose.wp.extras true

local notation "swiftnetPkg" => pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet

/-- Every predicted node of the configuration `c` registered. -/
theorem allPredsReg_of (γ : SwiftNames netDistGF) (c : Conf) :
    conf.is γ c ∗ ([∗list] k ∈ List.range c.n, sp.predReg γ.sp (sp.PNode.rep k)) ∗
      ([∗list] cl ∈ List.range nClients, sp.predReg γ.sp (sp.PNode.cl cl)) ⊢
      sp.allPredsReg γ.sp γ.conf := by
  iintro ⟨#Hc, #Hr, #Hcl⟩
  unfold sp.allPredsReg
  iexists c
  iframe Hr Hcl
  iapply (conf.is_confIs γ c).1
  iexact Hc

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

private theorem lt_of_toNat {k n : Nat} {L : Int} (hL : n = L.toNat) (h : (k : Int) < L) :
    k < n := by omega

private theorem eq_of_toNat {k n : Nat} {L : Int} (hL : n = L.toNat) (hk : k ≤ n)
    (h : ¬ (k : Int) < L) : k = n := by omega

theorem configure.wp_proof (γ : SwiftNames netDistGF) (wp_send : sendConf.spec (hG := hG))
    (wp_Println : log.Println.spec (GF := netDistGF) (hG := hG))
    (wp_String : Conf.String.spec (hG := hG)) (wp_encode : Conf.encode.spec (hG := hG))
    (wp_mine : mine.spec (hG := hG)) :
    configure.spec γ := by
  intro v csl c cs hc hcn hcs hok
  wp_start as ⟨#Hd, Hcsl, #Hconfis, #Henv⟩
  ihave %Hlens := swiftpaxos_dist.deployRepr_lens $$ Hd
  ihave %Hmst := swiftpaxos_dist.deployRepr_master $$ Hd
  have hlr : SwCfg.cfgD.replicas.length = (sint.Z v.Replicas'.len).toNat := Hlens.1
  have hlr0 : 0 ≤ sint.Z v.Replicas'.len := Hlens.2.1
  have hlc : SwCfg.cfgD.clients.length = (sint.Z v.Clients'.len).toNat := Hlens.2.2.1
  have hlc0 : 0 ≤ sint.Z v.Clients'.len := Hlens.2.2.2
  iunfold swiftpaxos_dist.deployRepr at Hd
  icases Hd with ⟨-, #Hrs, #Hcls⟩
  wp_auto
  wp_apply wp_String conf_ptr (confV c) (DFrac.own 1) $$ [conf] as %str conf
  · iexact conf
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType (go.GoType.InterfaceType [])))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := GoInterface) (t := go.GoType.InterfaceType [])
    [interface.mkOk go.string #(go!"swiftnet: configuration: " ++ str)]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  wp_auto
  wp_apply wp_Println _ _ _ (fmt.ArgsWf.cons_string _ _ fmt.ArgsWf.nil) $$ [Hlit] as -
  · iexact Hlit
  iunfold confEnv at Henv
  icases Henv with ⟨#HconfP, #HclP, #HstP⟩
  have hnr := nReplicas_bounds
  have hnc := nClients_bounds
  -- the master
  have hm0 : confAddrs[0]? = some v.Master'.Conf' := by rw [Hmst.2]; rfl
  ihave #Hpm := BigSepL.bigSepL_lookup
    (Φ := fun k a => addrProto a (conf.dialP γ) (srvAckQ γ k)) hm0 $$ HconfP
  wp_for
  ihave Hnil := ownSlice_nil (V := examples.swiftnet.change) (GF := netDistGF) (DFrac.own 1)
  wp_apply wp_encode conf_ptr c (DFrac.own 1) slice.nil (DFrac.own 1) [] hc
    (by simp) $$ [conf Hnil] as %bsl ⟨Hb, conf, -⟩
  · iframe conf Hnil
  wp_apply wp_send v.Master'.Conf' bsl c.encode
    (conf.dialP γ) (srvAckQ γ 0) $$ [Hb] as %ok Hok
  · iframe Hpm
    isplitr [Hb]
    · imodintro
      iintro %cid
      unfold conf.dialP
      iright
      iexists c
      iframe Hconfis
      ipureintro; exact List.prefix_refl _
    simp only [List.map_nil]
    unfold Conf.encode
    iexact Hb
  cases ok
  · iclear Hok
    rw [if_pos (by simp)]
    wp_auto
    wp_apply time.wp_Sleep
    wp_for_post
    iframe
  iclear Hok
  rw [if_neg (by
    intro h
    have h' := of_decide_eq_true h
    simp only [Bool.not_true] at h'
    exact absurd (go.intoVal_inj h') (by decide))]
  rw [if_pos (by simp)]
  wp_auto
  -- the replicas
  ihave HI : (∃ (k : Nat) (mv : examples.swiftnet.ServerAddrs),
      "i" ∷ i_ptr ↦ W64 k ∗ "r" ∷ r_ptr ↦ mv ∗
      "Hregs" ∷ ([∗list] j ∈ List.range k, sp.predReg γ.sp (sp.PNode.rep j)) ∗
      "%Hk" ∷ ⌜k ≤ nReplicas⌝ : IProp netDistGF) $$ [i r]
  · iexists 0, _
    iframe
    isplitl
    · rw [List.range_zero]
      iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; omega
  wp_for HI
  wp_if_destruct
  · have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by have := hnr.2; word
    have hc' : sint.Z (W64 (k : Int)) < sint.Z v.Replicas'.len := by
      first | exact Hif | simpa using Hif
    have hk : k < nReplicas := lt_of_toNat hlr (hkz ▸ hc')
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc', _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm, -, hconf, -⟩ := replica_get hk
    wp_apply (wp_load_slice_index v.Replicas' (sint.Z (W64 (k : Int)))
      (SwCfg.cfgD.replicas.map swiftpaxos_dist.ServerAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    ihave #Hpr := BigSepL.bigSepL_lookup
      (Φ := fun k a => addrProto a (conf.dialP γ) (srvAckQ γ k)) hconf $$ HconfP
    wp_for
    ihave Hnil := ownSlice_nil (V := examples.swiftnet.change) (GF := netDistGF) (DFrac.own 1)
    wp_apply wp_encode conf_ptr c (DFrac.own 1) slice.nil (DFrac.own 1) [] hc
      (by simp) $$ [conf Hnil] as %bsl ⟨Hb, conf, -⟩
    · iframe conf Hnil
    wp_apply wp_send mm.conf bsl c.encode
      (conf.dialP γ) (srvAckQ γ (k + 1)) $$ [Hb] as %ok Hok
    · iframe Hpr
      isplitr [Hb]
      · imodintro
        iintro %cid
        unfold conf.dialP
        iright
        iexists c
        iframe Hconfis
        ipureintro; exact List.prefix_refl _
      simp only [List.map_nil]
      unfold Conf.encode
      iexact Hb
    cases ok
    · iclear Hok
      rw [if_pos (by simp)]
      wp_auto
      wp_apply time.wp_Sleep
      wp_for_post
      iframe
    · rw [if_pos (rfl : true = true)]
      icases Hok with ⟨%cid, %ext, %Hext, #HQ⟩
      rw [if_neg (by
        intro h
        have h' := of_decide_eq_true h
        simp only [Bool.not_true] at h'
        exact absurd (go.intoVal_inj h') (by decide))]
      rw [if_pos (by simp)]
      wp_for_post
      iframe
      iexists (k + 1), _
      rw [w64_succ]
      iframe
      isplitl [Hregs]
      · unfold srvAckQ
        rw [if_neg (show k + 1 ≠ 0 by omega), Nat.add_sub_cancel]
        ihave #Hr := ackQP_reg γ _ cid ext Hext $$ HQ
        rw [List.range_succ]
        iapply BigSepL.bigSepL_append.2
        iframe Hregs
        iapply BigSepL.bigSepL_singleton.2
        iexact Hr
      ipureintro
      omega
  have hkl : k = nReplicas := by
    have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by have := hnr.2; word
    have hc' : ¬ sint.Z (W64 (k : Int)) < sint.Z v.Replicas'.len := by
      first | exact Hif | simpa using Hif | (intro h; apply Hif; simp [h])
    exact eq_of_toNat hlr Hk (hkz ▸ hc')
  subst hkl
  rw [← hcn]
  -- the clients' configurations
  ihave HJ : (∃ (k : Nat) (mv : examples.swiftnet.ClientAddrs) (cv : w64),
      "i" ∷ i_ptr ↦ W64 k ∗ "cl" ∷ cl_ptr ↦ mv ∗ "c" ∷ c_ptr ↦ cv ∗ "Hcsl" ∷ csl ↦* cs ∗
      "Hcregs" ∷ ([∗list] j ∈ List.range k, sp.predReg γ.sp (sp.PNode.cl j)) ∗
      "%Hk" ∷ ⌜k ≤ nClients⌝ : IProp netDistGF) $$ [i cl c Hcsl]
  · iexists 0, _, _
    iframe
    isplitl
    · rw [List.range_zero]
      iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; omega
  wp_for HJ
  wp_if_destruct
  · have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by have := hnc.2; word
    have hc' : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by
      first | exact Hif | simpa using Hif
    have hk : k < nClients := lt_of_toNat hlc (hkz ▸ hc')
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc', _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm, -, hconf, -⟩ := client_get hk
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int)))
      (SwCfg.cfgD.clients.map swiftpaxos_dist.ClientAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    ihave #Hpr := BigSepL.bigSepL_lookup
      (Φ := fun k a => addrProto a (conf.dialPC γ) (conf.ackQP γ (sp.PNode.cl k)))
      hconf $$ HclP
    wp_for
    wp_apply wp_mine csl (DFrac.own 1) cs (W64 (k : Int)) $$ [Hcsl] as %msl ⟨Hm, Hcsl⟩
    · iexact Hcsl
    have hmok := mineL_ok c cs (W64 (k : Int)) hcs hok
    wp_apply wp_encode conf_ptr c (DFrac.own 1) msl (DFrac.own 1) (mineL cs (W64 (k : Int))) hc
      (by simpa using hmok.1) $$ [conf Hm] as %bsl ⟨Hb, conf, -⟩
    · iframe conf Hm
    wp_apply wp_send mm.conf bsl
      (c.encodeC ((mineL cs (W64 (k : Int))).map toChange))
      (conf.dialPC γ) (conf.ackQP γ (sp.PNode.cl k)) $$ [Hb] as %ok Hok
    · iframe Hpr Hb
      imodintro
      iintro %cid
      unfold conf.dialPC
      iright
      iexists c, (mineL cs (W64 (k : Int))).map toChange
      iframe Hconfis
      ipureintro; exact ⟨hmok, List.prefix_refl _⟩
    cases ok
    · iclear Hok
      rw [if_pos (by simp)]
      wp_auto
      wp_apply time.wp_Sleep
      wp_for_post
      iframe
    · rw [if_pos (rfl : true = true)]
      icases Hok with ⟨%cid, %ext, %Hext, #HQ⟩
      rw [if_neg (by
        intro h
        have h' := of_decide_eq_true h
        simp only [Bool.not_true] at h'
        exact absurd (go.intoVal_inj h') (by decide))]
      rw [if_pos (by simp)]
      wp_for_post
      iframe
      iexists (k + 1), _, _
      rw [w64_succ]
      iframe
      isplitl [Hcregs]
      · ihave #Hr := ackQP_reg γ _ cid ext Hext $$ HQ
        rw [List.range_succ]
        iapply BigSepL.bigSepL_append.2
        iframe Hcregs
        iapply BigSepL.bigSepL_singleton.2
        iexact Hr
      ipureintro
      omega
  have hkl : k = nClients := by
    have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by have := hnc.2; word
    have hc' : ¬ sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by
      first | exact Hif | simpa using Hif | (intro h; apply Hif; simp [h])
    exact eq_of_toNat hlc Hk (hkz ▸ hc')
  subst hkl
  ihave #Hall := allPredsReg_of γ c $$ [Hregs Hcregs]
  · iframe Hconfis Hregs Hcregs
  -- the clients' start messages
  ihave HK : (∃ (k : Nat) (mv : examples.swiftnet.ClientAddrs),
      "i" ∷ i_ptr ↦ W64 k ∗ "cl" ∷ cl_ptr ↦ mv ∗
      "%Hk" ∷ ⌜k ≤ nClients⌝ : IProp netDistGF) $$ [i cl]
  · iexists 0, _
    iframe
    ipureintro; omega
  wp_for HK
  wp_if_destruct
  · have hkz : sint.Z (W64 (k : Int)) = (k : Int) := by have := hnc.2; word
    have hc' : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by
      first | exact Hif | simpa using Hif
    have hk : k < nClients := lt_of_toNat hlc (hkz ▸ hc')
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc', _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm, -, -, hst⟩ := client_get hk
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int)))
      (SwCfg.cfgD.clients.map swiftpaxos_dist.ClientAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    ihave #Hpr := BigSepL.bigSepL_lookup
      (Φ := fun _ a => addrProto a (conf.startP γ) conf.ackQ) hst $$ HstP
    wp_for
    ihave Hnil := ownSlice_nil (V := examples.swiftnet.change) (GF := netDistGF) (DFrac.own 1)
    wp_apply wp_encode conf_ptr c (DFrac.own 1) slice.nil (DFrac.own 1) [] hc
      (by simp) $$ [conf Hnil] as %bsl ⟨Hb, conf, -⟩
    · iframe conf Hnil
    wp_apply wp_send mm.start bsl c.encode
      (conf.startP γ) conf.ackQ $$ [Hb] as %ok Hok
    · iframe Hpr
      isplitr [Hb]
      · imodintro
        iintro %cid
        unfold conf.startP
        iright
        iexists c
        iframe Hconfis Hall
        ipureintro; exact List.prefix_refl _
      simp only [List.map_nil]
      unfold Conf.encode
      iexact Hb
    cases ok
    · iclear Hok
      rw [if_pos (by simp)]
      wp_auto
      wp_apply time.wp_Sleep
      wp_for_post
      iframe
    · rw [if_pos (rfl : true = true)]
      iclear Hok
      rw [if_neg (by
        intro h
        have h' := of_decide_eq_true h
        simp only [Bool.not_true] at h'
        exact absurd (go.intoVal_inj h') (by decide))]
      rw [if_pos (by simp)]
      wp_for_post
      iframe
      iexists (k + 1), _
      rw [w64_succ]
      iframe
      ipureintro
      omega
  iapply HΦ
  iexact Hall

end proofs

end orch

end Perennial.github_com.imdea_software.swiftpaxos

/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/swiftnet/ClientNodeShare.lean (lab master
915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md); over the deployment (`SwCfg`, for every
client `c < nClients`: notes/swiftpaxos-plain-plan.md §8, "B3b-cl").

Client node `c`'s share (`clientNodeShare γ c`), split as `newClient` uses it: the configuration
port's protocols (`conf.dialPC γ`, `conf.ackQP γ (cl c)`), the start port's (`conf.startP γ`,
`conf.ackQ`), the client's protocol share (sequence number 0 of the id `c + 1`), the registration
token, and the run's facts the node's operations need (the rpc listeners' protocols, the
services, the replicas' ports' protocols, `sp.inv`).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientNodeDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Deps
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Start
public import GooseLang.Ext.Net.Decide

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

namespace cnode

/-- Client node `c`'s configuration port. -/
abbrev confAddrC [SwCfg] (c : Nat) : GoString := clientConfAddrs.getD c go!""

/-- Client node `c`'s start port. -/
abbrev startAddrC [SwCfg] (c : Nat) : GoString := clientStartAddrs.getD c go!""

section addrs
variable [SwCfg]

theorem confAddrC_get {c : Nat} (hc : c < nClients) : clientConfAddrs[c]? = some (confAddrC c) := by
  obtain ⟨ca, -, -, h, -⟩ := client_get hc
  simp [confAddrC, List.getD_eq_getElem?_getD, h]

theorem startAddrC_get {c : Nat} (hc : c < nClients) : clientStartAddrs[c]? = some (startAddrC c) := by
  obtain ⟨ca, -, -, -, h⟩ := client_get hc
  simp [startAddrC, List.getD_eq_getElem?_getD, h]

/-- Replica `k`'s peer address is one its wildcard listener takes. -/
theorem replicaLis_acc : ∀ (k : Nat) (a : GoString), replicaAddrs[k]? = some a →
    ∃ la, replicaLis[k]? = some la ∧ addrOk a = true ∧ lisAccepts la a := by
  intro k a h
  have hok := replicaAddrs_ok a (List.mem_of_getElem? h)
  refine ⟨wildOfAddr a, ?_, hok, Or.inr ⟨_, swiftpaxos_dist.wildPort_zero _,
    swiftpaxos_dist.portOf_addrOk hok⟩⟩
  rw [show replicaLis = replicaAddrs.map wildOfAddr from rfl, List.getElem?_map, h]
  rfl

/-! ## Slice lengths and indices of the deployment's Go value -/

/-- A slice's length `x` whose count `n` is at most `m`. -/
theorem len_le {x : w64} {n m : Nat} (h1 : n = sint.nat x) (h2 : 0 ≤ sint.Z x) (h3 : n ≤ m) :
    0 ≤ sint.Z x ∧ sint.Z x ≤ m := by
  have h4 : (sint.nat x : Int) = sint.Z x := Int.toNat_of_nonneg h2
  omega

/-- An index `i` below a slice's length `x` (its count `n`) is in bounds. -/
theorem idx_lt {i x : w64} {n : Nat} (h1 : n = sint.nat x) (h2 : 0 ≤ sint.Z x) (h3 : uint.nat i < n) :
    0 ≤ sint.Z i ∧ sint.Z i < sint.Z x ∧ (sint.Z i).toNat = uint.nat i := by
  have h5 : (sint.nat x : Int) = sint.Z x := Int.toNat_of_nonneg h2
  have h6 : (uint.nat i : Int) < sint.Z x := by omega
  have h7 : sint.Z x < 2 ^ 63 := by word
  refine ⟨?_, ?_, ?_⟩ <;> word

/-- A client's index as a `uint64`. -/
theorem uint_nat_W64_lt {c : Nat} (hc : c < nClients) : uint.nat (W64 (c : Int)) = c := by
  have := nClients_bounds
  have : c < 2 ^ 64 := by omega
  word

/-- A slice's length `x` of count `n` is `W64 n`. -/
theorem len_eq {x : w64} {n : Nat} (h1 : n = sint.nat x) (h2 : 0 ≤ sint.Z x) : x = W64 (n : Int) := by
  have h5 : (sint.nat x : Int) = sint.Z x := Int.toNat_of_nonneg h2
  subst h1
  rw [h5]
  word

end addrs

section share
variable [GoGlobalContext] [G : GooseGlobalGS .hasLC netDistGF] [SwiftNetPkgState netDistGF]
variable [SwCfg]

/-- The replicas' peer addresses' protocols, from their wildcard listeners'. -/
theorem lis_replicaAddrs (P Q : Proto netDistGF) :
    (□ [∗list] la ∈ replicaLis, lisProto la P Q) ⊢ [∗list] a ∈ replicaAddrs, addrProto a P Q :=
  BigSepL.bigSepL_intro (P := iprop(□ [∗list] la ∈ replicaLis, lisProto la P Q))
    (fun k a ha => by
      obtain ⟨la, hla, hok, hacc⟩ := replicaLis_acc k a ha
      exact BI.intuitionistically_elim.trans
        ((BigSepL.bigSepL_lookup (Φ := fun _ la => lisProto la P Q) hla).trans
          (lisProto_addr la a P Q hok hacc)))

variable [RpcHttpAddr netDistGF]

/-- Client node `c`'s share, split. -/
theorem clientNodeShare_split (γ : SwiftNames netDistGF) (c : Nat) (hc : c < nClients) :
    clientNodeShare γ c ⊢
      addrProto (confAddrC c) (conf.dialPC γ) (conf.ackQP γ (sp.PNode.cl c)) ∗
      addrProto (startAddrC c) (conf.startP γ) conf.ackQ ∗
      sp.clientSeq γ.sp (W32 (((c : Nat) + 1 : Nat) : Int)) 0 ∗ sp.predTok γ.sp (sp.PNode.cl c) ∗
      RpcHttpAddr.rpcAddrP γ.W masterAddr (connectReq defaultRPCPath) connectAns ∗
      ([∗list] a ∈ replicaRpcAddrs,
        RpcHttpAddr.rpcAddrP γ.W a (connectReq defaultRPCPath) connectAns) ∗
      ⌜γ.W.SS = services γ.conf γ.mem⌝ ∗
      ([∗list] a ∈ replicaAddrs,
        addrProto a (sp.inP γ.sp γ.conf γ.mem) (sp.outQ γ.sp γ.conf γ.mem)) ∗
      sp.inv γ.sp γ.conf γ.mem γ.lin := by
  unfold clientNodeShare
  iintro ⟨-, -, Hst, Hpt, Hcom⟩
  ihave Hseq := sp.clientStart_elim (γ := γ.sp) c $$ Hst
  unfold common
  icases Hcom with ⟨#Hps, #Hlis, %HSS, #Hrpc, #Hinv⟩
  have hcg := confAddrC_get hc
  have hsg := startAddrC_get hc
  have hp : confAddrC c ∈ plainAddrs := by
    have := List.mem_of_getElem? hcg
    simp only [plainAddrs, List.mem_append]
    exact Or.inl (Or.inl this)
  have hs : startAddrC c ∈ plainAddrs := by
    have := List.mem_of_getElem? hsg
    simp only [plainAddrs, List.mem_append]
    exact Or.inl (Or.inr this)
  ihave #Hcp : addrProto (confAddrC c) (conf.dialPC γ) (conf.ackQP γ (sp.PNode.cl c))
    $$ [Hps]
  · rw [← (protoP_clientConf γ c _ hcg).1, ← (protoP_clientConf γ c _ hcg).2]
    iapply BigSepL.bigSepL_mem (Φ := fun a => addrProto a (protoP γ a) (protoQ γ a))
      hp $$ Hps
  ihave #Hsp : addrProto (startAddrC c) (conf.startP γ) conf.ackQ $$ [Hps]
  · rw [← (protoP_clientStart γ c _ hsg).1, ← (protoP_clientStart γ c _ hsg).2]
    iapply BigSepL.bigSepL_mem (Φ := fun a => addrProto a (protoP γ a) (protoQ γ a))
      hs $$ Hps
  iframe Hcp Hsp Hseq Hpt Hinv
  unfold rpcLis
  icases BigSepL.bigSepL_cons.1 $$ Hrpc with ⟨#Hm, #Hr⟩
  isplitr
  · iapply RpcHttpAddr.rpcLisP_addr γ.W masterLis _ _ masterAddr masterAddr_ok masterLis_master $$ Hm
  isplitr
  · iapply BigSepL.bigSepL_mono ?_ $$ Hr
    intro k x hx
    iintro #H
    iapply RpcHttpAddr.rpcLisP_addr γ.W x _ _ x
      (replicaRpcAddrs_ok x (List.mem_of_getElem? hx))
      ((lisAccepts_addrOk (replicaRpcAddrs_ok x (List.mem_of_getElem? hx))).2 rfl) $$ H
  isplitr
  · ipureintro; exact HSS
  iapply lis_replicaAddrs $$ Hlis

end share

end cnode

end Perennial.github_com.imdea_software.swiftpaxos

/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/master/RunDefs.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
Facts the run goroutine uses: the replicas' rpc addresses from the registrations, the decoded
`BeTheLeader` reply, `rpcAddr`'s persistence.
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.master.Defs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.master.Addr

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv Perennial.fmt

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256

/-- Registration `i`'s rpc address: `addrList[i]:portList[i]+1000` is replica node `k`'s rpc
address (`RPCAddr`). -/
theorem master.rpc_of_reg [SwCfg] {N : Nat} {nodes addrs : List GoString} {ports : List w64} {i : Nat}
    (h : master.regOk N nodes addrs ports) (hi : i < nodes.length) :
    ∃ (k : Nat) (ip : GoString) (p : w64), addrs[i]? = some ip ∧ ports[i]? = some p ∧
      replicaRpcAddrs[k]? =
        some (ip ++ go!":" ++ decimal (sint.Z (p + W64 1000))) := by
  obtain ⟨h1, h2, -, h4, -, h6⟩ := h
  have hai : i < addrs.length := by omega
  have hpi : i < ports.length := by omega
  have hn : nodes[i]? = some (sp.addrPort addrs[i] ports[i]) := by
    rw [h4]; simp [List.getElem?_zipWith, List.getElem?_eq_getElem hai, List.getElem?_eq_getElem hpi]
  have hmem : sp.addrPort addrs[i] ports[i] ∈ replicaAddrs :=
    List.mem_of_mem_take (h6 _ (List.mem_of_getElem? hn))
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨-, hip, hport, hle⟩ := master.addrPort_replica hk
  refine ⟨k, addrs[i], ports[i], List.getElem?_eq_getElem hai, List.getElem?_eq_getElem hpi, ?_⟩
  rw [replicaRpcAddrs_get hk, ← hip, ← hport]
  congr 1
  have : sint.Z (ports[i] + W64 1000) = ((ports[i].toNat + 1000 : Nat) : Int) := by
    word
  rw [this, decimal_natCast]
  simp [List.append_assoc]

theorem master.signExtend_inj {x y : w32} (h : BitVec.signExtend 64 x = BitVec.signExtend 64 y) :
    x = y := by
  ext i hi
  have := congrArg (fun z => z[i]'(by omega)) h
  simpa [BitVec.getElem_signExtend, hi] using this

end Perennial.github_com.imdea_software.swiftpaxos

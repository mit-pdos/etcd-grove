/-
**A started member's store answers the cluster's hash contract** (#99 boot8, 2026-12-19; the lead's design (b)):
from the server's peer footprint (`srvPeerServeOk`, its read view's KV invariant, as `etcd_dist.hkvAnsSrc_trivial`
reads it), at request names whose read names are the cluster's history's (`v3rpc.memberOf γ γk`) on a chain that
compacts, the source of the peer hashKV route's answer contract `CorruptionCheck.hkvMemberAns γ γk`
(`CorruptionCheck.hkvAnsSrc_of_store`). What `MainLogger.wp_proofRunC`'s `hSrc` is at the dist member's run (the
`NewServer` step's `ReqOK` carries the `memberOf`). Untrusted: a proved lemma. Lean-first. A defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVTrivialSrc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVPeerSample

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [txnAsm : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- See the file header. -/
theorem hkvAnsSrc_member (hp : persistent.law (GF := GF)) (γ : ServerRaftNames) (γk : KVNames) (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (hm : v3rpc.memberOf γ γk ρ.rd) (hc : apply.chainCompacts γk.ch0 = true) :
    srvPeerServeOk s E ρ ⊢ hkvAnsSrc E.γ (CorruptionCheck.hkvMemberAns γ γk) := by
  haveI := fun σ => hp.2.2.2.2.2.1 E.γ σ
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) E.kv E.γ ρ.rd false E.γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp E.kv E.γ _ _ E.γs
  iintro #Hpso
  ihave ⟨%on, #Hr⟩ := srvPeerServeOk_read s E ρ $$ Hpso
  iunfold isServerReadM at Hr
  icases Hr with ⟨%v, #Hf⟩
  iunfold srvReadFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hki, -⟩
  iunfold srvKVInvsU at Hki
  icases Hki with ⟨Hki, -⟩
  iunfold srvKVInvs at Hki
  icases Hki with ⟨-, -, -, -, #Hstore, %hcp, %hnx, -⟩
  ihave #Hk : srvApi.kvStoreInv (GF := GF) E.kv E.γ ρ.rd false E.γs $$ []
  · rw [srvApi.kvStoreInv_eq, show srvApi.kvNx (GF := GF) ρ.rd = E.Nx from hnx.symm,
      show srvApi.crevOk (GF := GF) ρ.rd = E.Cp from hcp.2.symm]
    iexact Hstore
  iapply (CorruptionCheck.hkvAnsSrc_of_store hp γ γk ρ.rd hm E.kv E.γ E.γs)
  isplitr
  · iexact Hk
  ipureintro
  rw [hm.2.2.1]; exact hc

end Perennial.EtcdGrove.etcd_dist

end

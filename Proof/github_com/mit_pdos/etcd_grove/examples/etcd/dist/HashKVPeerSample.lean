/- Peer HashKV uses the same atomic sample as the Maintenance RPC. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVPeerAns
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashKVRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerSource
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.KVBuild

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A cached answer need not be at the current revision. It must
match a positive request, and both observed revisions must be bounded
by the same committed prefix. -/
theorem hkvSample_of_read (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (rev : w64) (σ : MvccState) :
    srvApi.kvNx (GF := GF) γr σ.log ∗ compactCommitted γr σ.crev ⊢
      hkvSample (hkvMemberAns γ γk) rev σ := by
  iintro ⟨#Hnx, #Hc⟩
  iunfold srvApi.kvNx at Hnx
  icases Hnx with ⟨%A, #HA, %hA⟩
  iunfold hkvSample
  imodintro
  iintro %kh %cur %ha
  iunfold hkvMemberAns
  iintro %hr
  rw [← hA.1] at ha
  icases hashAnswerOk_of_sample γ γk γr hm A σ.crev rev kh cur hr ha $$ [$HA $Hc]
    with ⟨#Hanswer, Hbounds⟩
  iframe Hanswer Hbounds
  ipureintro
  intro hne
  have h := (ha.2.resolve_left (Int.not_lt.mpr hr)).2
  rw [ite_eq_right hne] at h
  exact h.1

variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [txnAsm : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- Install this once per member generation, with the cluster names
fixed by the peer protocol. No member state is opened until the read. -/
theorem hkvAnsSrc_of_store (hp : persistent.law (GF := GF))
    (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames) (hm : v3rpc.memberOf γ γk γr)
    (kv : GoInterface) (g : MvccName) (γs : srvApi.KVSNames) :
    hashStoreInv (GF := GF) kv g γr γs ⊢ hkvAnsSrc g (hkvMemberAns γ γk) := by
  haveI : Persistent (srvApi.kvStoreInv (GF := GF) kv g γr false γs) := by
    rw [srvApi.kvStoreInv_eq]
    exact srvApi.kvStoreInvG_persistent hp kv g _ _ γs
  iintro #Hk
  iunfold hkvAnsSrc
  imodintro
  iintro %rev
  ihave Hau := hashKV_read hp kv g γr γs $$ Hk
  iapply apply.auRead_wand $$ Hau
  iintro %σ
  iapply hkvSample_of_read γ γk γr hm rev σ

end Perennial.EtcdGrove.CorruptionCheck
end

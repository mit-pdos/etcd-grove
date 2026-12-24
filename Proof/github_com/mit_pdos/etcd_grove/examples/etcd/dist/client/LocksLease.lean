/- Lease grants and expiry revocations in RunLocks use the fence history invariant. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.KMLease

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode concurrency EtcdGrove.client

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem locksWriteAu (γ : KMNames) (P : GoString → Prop) (hW : γ.W = onePutLog P)
    (op : KVOp) (hop : fenceOp P op) :
    kmInv (GF := GF) γ ⊢ kvOpAu γ.kv op (fun _ => iprop(True)) :=
  kmWriteAu_ignore γ op (fun σ _ => by rw [hW]; exact onePutLog_step P op hop σ)

/-- Grant and revoke both preserve the protected keys' history. The lease right
therefore uses the same KV half as the contenders' transactions. -/
theorem locksLeaseRight (γ : KMNames) (P : GoString → Prop) (hW : γ.W = onePutLog P) :
    kmInv (GF := GF) γ ⊢ kvLeaseRight γ.kv :=
  kvLeaseRight_of_keep γ
    (fun id ttl σ _ => by rw [hW]; exact onePutLog_step P (.leaseGrant id ttl) trivial σ)
    (fun id σ _ => by rw [hW]; exact onePutLog_step P (.leaseRevoke id) trivial σ)

end Perennial.EtcdGrove.etcd_dist_client

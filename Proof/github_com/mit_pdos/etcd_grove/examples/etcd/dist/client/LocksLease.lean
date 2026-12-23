/- Lease grants and expiry revocations in RunLocks use the fence history invariant. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseReqOn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode concurrency EtcdGrove.client

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A retry can use a fresh write update when it needs no result. In particular,
no linear revision token has to survive the commit. -/
theorem kmWriteAu_ignore (γ : KMNames) (op : KVOp)
    (hkeep : ∀ σ : KVState, γ.W σ.changes → γ.W (kvOpStep op σ).changes) :
    kmInv (GF := GF) γ ⊢ kvOpAu γ.kv op (fun _ => iprop(True)) := by
  iintro #Hinv
  unfold kvOpAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γ.ch) with #Hlb
  ihave Hau := km_write_au γ [] op hkeep $$ [$Hinv $Hlb]
  iunfold kvOpAu1 at Hau
  iunfold kvAu1 at Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with ⟨%x, Hσ, Hclose⟩
  imodintro
  iexists x
  iframe Hσ
  isplit
  · icases Hclose with ⟨Habort, -⟩
    iintro Hσ
    imod Habort $$ Hσ with -
    imodintro
    itrivial
  · icases Hclose with ⟨-, Hcommit⟩
    iintro %y Hσ
    imod Hcommit $$ %y Hσ with -
    imodintro
    obtain ⟨σ, u⟩ := x
    cases y
    dsimp only [Std.Tele.app, ULift.down]
    imodintro
    itrivial

theorem locksWriteAu (γ : KMNames) (P : GoString → Prop) (hW : γ.W = onePutLog P)
    (op : KVOp) (hop : fenceOp P op) :
    kmInv (GF := GF) γ ⊢ kvOpAu γ.kv op (fun _ => iprop(True)) :=
  kmWriteAu_ignore γ op (by rw [hW]; exact onePutLog_step P op hop)

/-- Grant and revoke both preserve the protected keys' history. The lease right
therefore uses the same KV half as the contenders' transactions. -/
theorem locksLeaseRight (γ : KMNames) (P : GoString → Prop) (hW : γ.W = onePutLog P) :
    kmInv (GF := GF) γ ⊢ kvLeaseRight γ.kv := by
  iintro #Hinv
  iunfold kvLeaseRight
  isplit
  · iintro %id %ttl
    iapply locksWriteAu γ P hW (.leaseGrant id ttl) trivial
    iexact Hinv
  · iintro !> - %id
    iapply kvOpAu_kvRevokeDep _ _ (fun _ => iprop(True))
    iapply locksWriteAu γ P hW (.leaseRevoke id) trivial
    iexact Hinv

end Perennial.EtcdGrove.etcd_dist_client

/-
**The lease right at the clients' adapter**: a cluster that grants leases revokes them on its own, at any time, so its
lease service needs the right to grant and revoke any lease (`kvLeaseRight`). `kmInv` gives it when its property of
the changes survives both. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseReqOn

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.client

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A persistent update from fresh ones**: an update that can be made again at any time, each fired at most once,
gives a persistent update whose result is dropped. -/
theorem kvOpAu_of_fresh (γk : KVNames) (op : KVOp) :
    □ (|={((⊤ : CoPset) \ ↑srvRaftN) \ ↑kvN}=> ∃ Q : KVState → IProp GF, kvOpAu1 γk op Q) ⊢
      kvOpAu γk op (fun _ => iprop(True)) := by
  iintro #Hfresh
  unfold kvOpAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  imod Hfresh with ⟨%Q, Hau⟩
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

/-- A retry can use a fresh write update when it needs no result. In particular,
no linear revision token has to survive the commit. -/
theorem kmWriteAu_ignore (γ : KMNames) (op : KVOp)
    (hkeep : ∀ σ : KVState, KMStateOk σ → γ.W σ.changes → γ.W (kvOpStep op σ).changes) :
    kmInv (GF := GF) γ ⊢ kvOpAu γ.kv op (fun _ => iprop(True)) := by
  iintro #Hinv
  iapply kvOpAu_of_fresh
  iintro !>
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γ.ch) with #Hlb
  imodintro
  iexists (kmWriteQ γ [] op)
  iapply km_write_au_ok γ [] op hkeep $$ [$Hinv $Hlb]

/-- **The right to grant and revoke any lease**, from an adapter whose property survives both. -/
theorem kvLeaseRight_of_keep (γ : KMNames)
    (hg : ∀ (id ttl : w64) (σ : KVState), KMStateOk σ → γ.W σ.changes →
      γ.W (kvOpStep (.leaseGrant id ttl) σ).changes)
    (hr : ∀ (id : w64) (σ : KVState), KMStateOk σ → γ.W σ.changes →
      γ.W (kvOpStep (.leaseRevoke id) σ).changes) :
    kmInv (GF := GF) γ ⊢ kvLeaseRight γ.kv := by
  iintro #Hinv
  iunfold kvLeaseRight
  isplit
  · iintro %id %ttl
    iapply kmWriteAu_ignore γ (.leaseGrant id ttl) (hg id ttl)
    iexact Hinv
  · iintro !> - %id
    iapply kvOpAu_kvRevokeDep _ _ (fun _ => iprop(True))
    iapply kmWriteAu_ignore γ (.leaseRevoke id) (hr id)
    iexact Hinv

end Perennial.EtcdGrove.client

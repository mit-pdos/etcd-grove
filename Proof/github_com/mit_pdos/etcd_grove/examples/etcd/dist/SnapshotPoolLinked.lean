/- A restart can publish the restored writer for the lifetime of a
single-voter server. A different server keeps its full install resources. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.BootImageLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentMode
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotSlotsLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

set_option maxHeartbeats 4000000
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

def eligible (γ : SrvRaft) : Prop :=
  (∃ voter, γ.vs = [voter]) ∧
  (∃ id, γ.cl.leaderIds = GMap.listToSet [id])

open Classical in
def snapshotReady (γ : SrvRaft) (E : apply.AEnv GF) : IProp GF :=
  if eligible γ then
    iprop(∃ (d : mvcc.KBReal) (g : EpochNames) (q : Qp),
      srvBeRO d ∗ observedBackend d restore.bootImage ∗
      isEpochSlots E.γlv g
        (callResources E d (.own (epochShare (1 : Qp).half.half.half)) (epochShare q)))
  else iprop(True)

instance snapshotReady_persistent (γ : SrvRaft) (E : apply.AEnv GF) :
    Persistent (snapshotReady γ E) := by
  unfold snapshotReady
  split <;> infer_instance

/-- Before publishing the defrag cell, split its key with the snapshot
slots if recovery found a positive one-voter prefix. The backend's open share stays the stop's: it takes the slots back
once it has the whole live flag (`srvEpochOpen_stop`). -/
theorem reserve (γ : SrvRaft) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (qo : Qp) :
    dghostVar E.γbe (.own (1 : Qp).half.half) (bkKey d) ∗ bOpen d.γB qo ∗
    srvBeRO d ∗
    (⌜∃ voter, γ.vs = [voter]⌝ -∗ observedBackend d restore.bootImage) ⊢
    |={⊤}=> ∃ qd : Qp, ⌜(¬ ∃ id, γ.cl.leaderIds = GMap.listToSet [id]) →
      qd = (1 : Qp).half.half⌝ ∗ dghostVar E.γbe (.own qd) (bkKey d) ∗
      srvEpochOpen true γ.cl E.γlv d.γB qo ∗ snapshotReady γ E := by
  iintro ⟨Hkey, Ho, #Hro, Hobs⟩
  unfold snapshotReady
  by_cases he : eligible γ
  · rw [if_pos he]
    ihave #Hobs := Hobs $$ %he.1
    icases (dghostVar_split (GF := GF) E.γbe (bkKey d)
        (.own (1 : Qp).half.half.half) (.own (1 : Qp).half.half.half)) $$ [Hkey] with ⟨Hd, Hk⟩
    · rw [DFrac.op_own, Qp.half_add_half]; iexact Hkey
    imod init_snapshot_slots E d (1 : Qp).half.half.half qo ⊤ $$ [$Ho $Hk] with ⟨%g, #Hpool, Hback⟩
    imodintro
    iexists (1 : Qp).half.half.half
    iframe Hd
    isplitr; · ipureintro; exact fun hn => absurd he.2 hn
    isplitl [Hback]
    · simp only [srvEpochOpen, he.2, ↓reduceIte]
      iright
      iunfold srvEpochLent
      iexists g, dghostVar E.γbe (.own (epochShare (1 : Qp).half.half.half)) (bkKey d)
      iframe Hback
      isplitr; · ipureintro; infer_instance
      iExactEq Hpool; rfl
    iexists d, g, qo
    iframe Hro Hobs Hpool
  rw [if_neg he]
  imodintro
  iexists (1 : Qp).half.half
  iframe Hkey
  isplitr; · ipureintro; exact fun _ => rfl
  isplitl [Ho]
  · iapply srvEpochOpen_of_open; iexact Ho
  itrivial

end Perennial.EtcdGrove.backend.SnapshotPipe

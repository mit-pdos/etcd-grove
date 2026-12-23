/- A restart can publish the restored writer for the lifetime of a
single-voter server. A different server keeps its full install resources. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.ObserveOneVoterLinked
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

def eligible (γ : SrvRaft) (i : w64) : Prop :=
  (1 ≤ uint.nat i ∧ ∃ voter, γ.vs = [voter]) ∧
  (∃ id, γ.cl.leaderIds = GMap.listToSet [id])

open Classical in
def snapshotReady (γ : SrvRaft) (i : w64) (E : apply.AEnv GF) : IProp GF :=
  if eligible γ i then
    iprop(∃ (d : mvcc.KBReal) (N : Namespace) (g : GName) (q : Qp),
      srvBeRO d ∗ observedBackend d restore.oneVoterImage ∗
      threadPool.isThreadPoolL N 3 g
        (callResources E d (.own (epochShare (1 : Qp).half.half.half)) (epochShare q)))
  else iprop(True)

instance snapshotReady_persistent (γ : SrvRaft) (i : w64) (E : apply.AEnv GF) :
    Persistent (snapshotReady γ i E) := by
  unfold snapshotReady
  split <;> infer_instance

/-- Before publishing the defrag cell, split its key with the snapshot
pool if recovery found a positive one-voter prefix. The retained live
flag prevents a concurrent close from assembling the whole flag. -/
theorem reserve (γ : SrvRaft) (i : w64) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (qo : Qp) (h : threadBound GF ≤ 2 ^ 28) :
    dghostVar E.γbe (.own (1 : Qp).half.half) (bkKey d) ∗ bOpen d.γB qo ∗
    dghostVar E.γlv .discard false ∗ srvBeRO d ∗
    (⌜1 ≤ uint.nat i ∧ ∃ voter, γ.vs = [voter]⌝ -∗ observedBackend d restore.oneVoterImage) ⊢
    |={⊤}=> ∃ qd : Qp, ⌜(¬ ∃ id, γ.cl.leaderIds = GMap.listToSet [id]) →
      qd = (1 : Qp).half.half⌝ ∗ dghostVar E.γbe (.own qd) (bkKey d) ∗
      srvEpochOpen true γ.cl E.γlv d.γB qo ∗ snapshotReady γ i E := by
  iintro ⟨Hkey, Ho, #Hlive, #Hro, Hobs⟩
  unfold snapshotReady
  by_cases he : eligible γ i
  · rw [if_pos he]
    ihave #Hobs := Hobs $$ %he.1
    icases (dghostVar_split (GF := GF) E.γbe (bkKey d)
        (.own (1 : Qp).half.half.half) (.own (1 : Qp).half.half.half)) $$ [Hkey] with ⟨Hd, Hk⟩
    · rw [DFrac.op_own, Qp.half_add_half]; iexact Hkey
    have hn : 0 < srvRevokePoolN := by unfold srvRevokePoolN rdPoolN; omega
    have ht : threadBound GF ≤ srvRevokePoolN + 1 := by unfold srvRevokePoolN rdPoolN; omega
    imod init_snapshot_slots E d (1 : Qp).half.half.half qo (nroot .@ "srvBackup") ⊤
      srvRevokePoolN hn ht $$ [$Ho $Hk] with ⟨%g, #Hpool⟩
    imodintro
    iexists (1 : Qp).half.half.half
    iframe Hd
    isplitr; · ipureintro; exact fun hn => absurd he.2 hn
    isplitr
    · simp only [srvEpochOpen, he.2, ↓reduceIte]
      iright; iexact Hlive
    iexists d, (nroot .@ "srvBackup"), g, qo
    iframe Hro Hobs
    iExactEq Hpool; rfl
  rw [if_neg he]
  imodintro
  iexists (1 : Qp).half.half
  iframe Hkey
  isplitr; · ipureintro; exact fun _ => rfl
  isplitl [Ho]
  · iapply srvEpochOpen_of_open; iexact Ho
  itrivial

end Perennial.EtcdGrove.backend.SnapshotPipe

/- Snapshot read slots for a fixed backend epoch. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotAccessLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

set_option maxHeartbeats 4000000
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
abbrev callResources (E : apply.AEnv GF) (d : mvcc.KBReal) (dq : DFrac)
    (qo : Qp) : IProp GF :=
  iprop(bOpen d.γB qo ∗ dghostVar E.γbe dq (bkKey d))

/-- Split the open share and the current backend's name across callers.
The read transaction and database mutex have independent reader pools. -/
theorem init_snapshot_slots (E : apply.AEnv GF) (d : mvcc.KBReal)
    (q qo : Qp) (N : Namespace) (Em : CoPset)
    (n : Nat) (hn : 0 < n) (ht : threadBound GF ≤ n + 1) :
    bOpen d.γB qo ∗ dghostVar E.γbe (DFrac.own q) (bkKey d) ⊢
    |={Em}=> ∃ γ : GName, threadPool.isThreadPoolL N 3 γ
      (callResources E d (DFrac.own (q.divide_even n hn)) (qo.divide_even n hn)) := by
  letI : Fractional (bOpen (GF := GF) d.γB) := ⟨bOpen_add d.γB⟩
  iintro ⟨Ho, Hk⟩
  ihave Hos := replicate_fractional (bOpen (GF := GF) d.γB) qo n hn $$ Ho
  ihave Hks := replicate_fractional (fun a => dghostVar (GF := GF) E.γbe (DFrac.own a) (bkKey d))
    q n hn $$ Hk
  ihave Hslots := replicate_pair (bOpen (GF := GF) d.γB (qo.divide_even n hn))
    (dghostVar E.γbe (DFrac.own (q.divide_even n hn)) (bkKey d)) n $$ [Hos Hks]
  · isplitl [Hos]
    · iexact Hos
    · iexact Hks
  iapply threadPool.initL N 3 (callResources E d (DFrac.own (q.divide_even n hn)) (qo.divide_even n hn))
    Em n ht $$ Hslots

def epochShare (q : Qp) : Qp :=
  q.divide_even srvRevokePoolN (by unfold srvRevokePoolN rdPoolN; omega)

/-- Use the existing server thread bound to size the fixed epoch pool.
A swap or close still requires recovering both shares. -/
theorem init_snapshot_stock (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (q qo : Qp) (N : Namespace) (Em : CoPset) :
    srvRevokeBuilt s E ∗ bOpen d.γB qo ∗ dghostVar E.γbe (DFrac.own q) (bkKey d) ⊢
    |={Em}=> ∃ γ : GName, threadPool.isThreadPoolL N 3 γ
      (callResources E d (DFrac.own (epochShare q)) (epochShare qo)) := by
  iintro ⟨#Hb, Ho, Hk⟩
  ihave %Hbd := srvRevokeBuilt_bound s E $$ Hb
  unfold epochShare
  have hn : 0 < srvRevokePoolN := by unfold srvRevokePoolN rdPoolN; omega
  iapply init_snapshot_slots E d q qo N Em srvRevokePoolN
    hn
    (by simp only [srvRevokePoolN, rdPoolN] at Hbd ⊢; omega) $$ [$Ho $Hk]

end Perennial.EtcdGrove.backend.SnapshotPipe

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
  iprop(mvcc.bkRT d.γB d.P d.be qo ∗ dghostVar E.γbe dq (bkKey d))

/-- Install the Snapshot slots for a single backend epoch. Reserve one
read token and open share per possible caller. Split one share of the
current-backend name across those same slots. The auth and bemu
readers are borrowed separately at dispatch. -/
theorem init_snapshot_slots (E : apply.AEnv GF) (d : mvcc.KBReal)
    (q : Qp) (N : Namespace) (Em : CoPset)
    (n r o : Nat) (hn : 0 < n) (ht : threadBound GF ≤ n + 1)
    (hr : n ≤ r) (ho : n ≤ o) :
    ([∗list] _x ∈ List.replicate r (), rdTok d.γB d.P d.be) ∗
      ([∗list] _x ∈ List.replicate o (), bOpen d.γB rdOpen) ∗
      dghostVar E.γbe (DFrac.own q) (bkKey d) ⊢
    |={Em}=> ∃ γ : GName, threadPool.isThreadPoolL N 1 γ
      (callResources E d (DFrac.own (q.divide_even n hn)) rdOpen) ∗
      ([∗list] _x ∈ List.replicate (r - n) (), rdTok d.γB d.P d.be) ∗
      ([∗list] _x ∈ List.replicate (o - n) (), bOpen d.γB rdOpen) := by
  iintro ⟨Hr, Ho, Hk⟩
  icases replicate_takeN (rdTok (GF := GF) d.γB d.P d.be) n r hr $$ Hr with ⟨Hr, Hr'⟩
  icases replicate_takeN (bOpen (GF := GF) d.γB rdOpen) n o ho $$ Ho with ⟨Ho, Ho'⟩
  ihave Hks := replicate_fractional (fun a => dghostVar (GF := GF) E.γbe (DFrac.own a) (bkKey d))
    q n hn $$ Hk
  ihave Hrs := replicate_pair (rdTok (GF := GF) d.γB d.P d.be)
    (bOpen d.γB rdOpen) n $$ [Hr Ho]
  · isplitl [Hr]
    · iexact Hr
    · iexact Ho
  ihave Hslots := replicate_pair (mvcc.bkRT (GF := GF) d.γB d.P d.be rdOpen)
    (dghostVar E.γbe (DFrac.own (q.divide_even n hn)) (bkKey d)) n $$ [Hrs Hks]
  · isplitl [Hrs]
    · unfold mvcc.bkRT; iexact Hrs
    · iexact Hks
  imod threadPool.initL N 1 (callResources E d (DFrac.own (q.divide_even n hn)) rdOpen)
    Em n ht $$ Hslots with ⟨%γ, #Hpool⟩
  imodintro
  iexists γ
  iframe Hpool Hr' Ho'

def epochShare (q : Qp) : Qp :=
  q.divide_even srvRevokePoolN (by unfold srvRevokePoolN rdPoolN; omega)

/-- The constructor's stocks suffice for the server's existing thread bound.
The pool reserves a fraction of the backend key and open shares. This is
for a fixed epoch. Swapping or closing the backend would require recovering
those shares. -/
theorem init_snapshot_stock (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (q : Qp) (N : Namespace) (Em : CoPset) :
    srvRevokeBuilt s E ∗ rdStock d.γB d.P d.be ∗ bkRPool d.γB d.P d.be ∗
      dghostVar E.γbe (DFrac.own q) (bkKey d) ⊢
    |={Em}=> ∃ γ : GName, threadPool.isThreadPoolL N 1 γ
      (callResources E d (DFrac.own (epochShare q)) rdOpen) ∗
      rdPool d.γB d.P d.be ∗
      ([∗list] _x ∈ List.replicate (rdStockN - srvRevokePoolN) (), rdTok d.γB d.P d.be) ∗
      ([∗list] _x ∈ List.replicate (rdPoolN + authRdN - 1 - 1 - srvRevokePoolN) (), bOpen d.γB rdOpen) := by
  iintro ⟨#Hb, Hr, Ho, Hk⟩
  ihave %Hbd := srvRevokeBuilt_bound s E $$ Hb
  iunfold rdStock at Hr
  iunfold bkRPool at Ho
  icases Ho with ⟨#Hp, Ho⟩
  imod init_snapshot_slots E d q N Em srvRevokePoolN rdStockN (rdPoolN + authRdN - 1 - 1)
    (by unfold srvRevokePoolN rdPoolN; omega)
    (by simp only [srvRevokePoolN, rdPoolN] at Hbd ⊢; omega)
    (by rw [rdStockN_val]; unfold srvRevokePoolN rdPoolN; omega)
    (by unfold srvRevokePoolN authRdN rdPoolN; omega)
    $$ [Hr Ho Hk] with ⟨%γ, #Hpool, Hrest⟩
  · isplitl [Hr]
    · iexact Hr
    isplitl [Ho]
    · iexact Ho
    iexact Hk
  imodintro
  iexists γ
  isplitr
  · unfold epochShare; iexact Hpool
  isplitr
  · iexact Hp
  iexact Hrest

end Perennial.EtcdGrove.backend.SnapshotPipe

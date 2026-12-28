/- Snapshot read slots for a fixed backend epoch, held against a share of the live flag. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvEpochSlots
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotAccessLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

set_option maxHeartbeats 4000000
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

abbrev callResources (E : apply.AEnv GF) (d : mvcc.KBReal) (dq : DFrac)
    (qo : Qp) : IProp GF :=
  iprop(bOpen d.γB qo ∗ dghostVar E.γbe dq (bkKey d))

instance callResources_timeless (E : apply.AEnv GF) (d : mvcc.KBReal) (dq : DFrac) (qo : Qp) :
    Timeless (callResources E d dq qo) := by
  unfold callResources bOpen; infer_instance

/-- A share, split over the slots a snapshot borrows from (`isEpochSlots`). -/
def epochShare (q : Qp) : Qp := q.divide_even epochSlotN epochSlotN_pos

/-- Split the open share and the current backend's name across callers, who hold a slot against a share
of the live flag. `epochRight` takes the shares back at the stop. The read transaction and database mutex have independent reader pools. -/
theorem init_snapshot_slots (E : apply.AEnv GF) (d : mvcc.KBReal) (q qo : Qp) (Em : CoPset) :
    bOpen d.γB qo ∗ dghostVar E.γbe (DFrac.own q) (bkKey d) ⊢
    |={Em}=> ∃ γ : EpochNames,
      isEpochSlots E.γlv γ (callResources E d (DFrac.own (epochShare q)) (epochShare qo)) ∗ epochRight γ := by
  letI : Fractional (bOpen (GF := GF) d.γB) := ⟨bOpen_add d.γB⟩
  iintro ⟨Ho, Hk⟩
  ihave Hos := replicate_fractional (bOpen (GF := GF) d.γB) qo epochSlotN epochSlotN_pos $$ Ho
  ihave Hks := replicate_fractional (fun a => dghostVar (GF := GF) E.γbe (DFrac.own a) (bkKey d))
    q epochSlotN epochSlotN_pos $$ Hk
  ihave Hslots := replicate_pair (bOpen (GF := GF) d.γB (epochShare qo))
    (dghostVar E.γbe (DFrac.own (epochShare q)) (bkKey d)) epochSlotN $$ [Hos Hks]
  · isplitl [Hos]
    · iExactEq Hos; rfl
    · iExactEq Hks; rfl
  iapply epochSlots_init E.γlv (callResources E d (DFrac.own (epochShare q)) (epochShare qo)) Em $$ Hslots

/-- **A slot for a share of the live flag** (`srvVerPool`'s, which a request of a member that never stops borrows). -/
theorem snapshot_slot_borrow (E : apply.AEnv GF) (d : mvcc.KBReal) (dq : DFrac) (qo : Qp) (γs : EpochNames) :
    isEpochSlots E.γlv γs (callResources E d dq qo) ∗ dghostVar E.γlv (DFrac.own lvPoolShare) false ⊢
      |={⊤}=> callResources E d dq qo ∗ ownToks γs.ln 1 := by
  iintro ⟨#Hs, Hlv⟩
  iapply epochSlots_borrow E.γlv γs (callResources E d dq qo)
  iframe Hs; iunfold epochLend; iexact Hlv

/-- The slot back, for the share. -/
theorem snapshot_slot_giveBack (E : apply.AEnv GF) (d : mvcc.KBReal) (dq : DFrac) (qo : Qp) (γs : EpochNames) :
    isEpochSlots E.γlv γs (callResources E d dq qo) ∗ callResources E d dq qo ∗ ownToks γs.ln 1 ⊢
      |={⊤}=> dghostVar E.γlv (DFrac.own lvPoolShare) false := by
  iintro ⟨#Hs, HR, Ht⟩
  imod epochSlots_giveBack E.γlv γs (callResources E d dq qo) $$ [HR Ht] with Hlv
  · iframe Hs HR Ht
  imodintro
  iunfold epochLend at Hlv; iexact Hlv

end Perennial.EtcdGrove.backend.SnapshotPipe

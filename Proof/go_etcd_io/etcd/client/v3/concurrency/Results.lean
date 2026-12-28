/-
The exported results of `client/v3/concurrency`'s `Mutex`, restated at top level, with the trust
base of each printed in the build log (`#print axioms`). Every function of `mutex.go` and
`key.go` has a `Spec`/`Proof` pair and a linked result (`Link.lean`, generated).

* **`TryLock`** (`mutex_TryLock`): `nil` means the mutex's key holds the lock at the
  transaction's revision `r` (`lockedAt pfx key rev r`: present with create revision `rev`, no key
  under the prefix created earlier); `ErrLocked` means it deleted its key.
* **`Lock`** (`mutex_Lock`): `nil` means `lockedAt pfx key rev R` at the revision `R` of its last
  `Get` — or that the key was deleted and re-created since `rev` (`keyRecreated`), which `Lock`'s
  last check (the key exists) cannot tell apart (see `Mutex__Lock`'s spec).
* **`Unlock`** (`mutex_Unlock`): `nil` means the key is gone.
* **`NewLocker`'s `Lock`/`Unlock`** (`locker_Lock`, `locker_Unlock`): `Mutex.Lock`/`Unlock` with
  the client's context; any error is a panic (`panic(err)`), the specs' panic outcome.
* **Mutual exclusion** (`mutex_exclusion`): two holders of the lock on one prefix, with
  different create revisions, are never both present in etcd's state at a revision at or after
  both of their `lockedAt` revisions; and at one revision the holder's create revision is unique
  (`mutex_holder_unique`). Stated over the model facts the specs return; proved from the two
  history laws (`etcdState_revs`, `etcdState_create_persist`) and `etcdState_agree`.

`Election` (`election.go`): every function has a `Spec`/`Proof` pair and a linked result.

* **`Campaign`** (`election_Campaign`): `nil` means the campaign's key, with the proposed value at
  some revision, and at the revision `R` of its wait's last `Get` no key under the prefix older than
  it: the leader at `R` (`leaderAt`, the mutex's `lockedAt`) — or its key is gone (`campaignLost`):
  `Campaign` does not check its key after the wait (see its spec, and `notes/STATUS.md`).
* **`Proclaim`**, **`Resign`**, **`Leader`**, **`Observe`** (`election_*`): see their specs.
* **Election exclusion** (`election_exclusion`): two leaders with different create revisions are
  never both present at a revision at or after both of their `leaderAt` revisions (the mutex's).
* **Creation-revision fences** (`InvFence.lean`) exclude older creation revisions after successful
  `Lock` and `Campaign` calls, even when their own keys were lost. With distinct creation revisions,
  a later linearizable transaction testing both guards returns an error or `Succeeded = false`
  (`fenceTxn_exclusion`, or `fenceTxn_exclusion_of_tokens` given both creation commits' tokens).
  Distinct lease IDs give distinct keys. If either acquisition created its key, their creation
  revisions differ (`acquisition_distinct`). A double success requires two reused keys with
  the same creation revision (`fenceTxn_conflict_requires_reuse`).
  For keys protected by the KV adapter's `onePutLog` invariant, even reuse is safe
  (`km_fenceTxn_exclusion`). Each revision puts at most one distinct protected key.
  `fence_write_au` maintains this invariant for mutex and election transactions, arbitrary
  transactions whose puts avoid protected keys (`onePutTxn_disjoint`), and all non-transaction
  operations, including lease revocations.
* **Only the leader proclaims** (`proclaim_only_leader`, pure): a successful `Proclaim`'s step
  (what its spec returns, `proclaimedAt`) for a positive create revision `rev` happened on a state
  where the key had create revision `rev`, and leaves it so with the proclaimed value.

`STM` (`stm.go`): every function has a `Spec`/`Proof` pair and a linked result; the STM's abort
(`panic(stmError{err})`) is a panic outcome of `fetch` and the commits (`stmRet`), which `Get`,
`Rev` and the closure propagate and `runSTM`'s deferred literal recovers (`with_defer_recover:`;
see `notes/decisions.md`, "STM").

* **`NewSTM`** (`stm_NewSTM`): for a closure `apply` whose `nil` means `Q` of its attempt
  (`applySpec`), `nil` means a committed attempt `st` with `Q st` and `stmOutcome`: a revision `R`,
  the state `s` the commit ran on (etcd's at `R - 1` if it wrote, at `R` otherwise), the state `s'`
  it left (etcd's at `R`), and `STMCommitted`.
  The caller's atomic update of etcd's current state (`stmUpdate`) runs when etcd commits the
  attempt, also if the reply is lost and `NewSTM` returns an error. `stm_NewSTM_blind`: without one,
  for any client with `isEtcdTxnKV`.
* **Atomicity, serializable levels** (`stm_atomicity`, pure): every read of the committed attempt
  is `s`'s key-value of its key, and `s'` is `s` with the attempt's writes applied, key by key;
  `SerializableSnapshot` also: no written key was modified after `first()`.
* **`RepeatableReads`** (`stm_repeatable_reads`, pure): the same, without the write comparison.
* **`ReadCommitted`** (`stm_read_committed`, pure): only the writes.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.Link
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvSTMAtomic
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory

@[expose] public section

-- `#print axioms` prints the axioms by their full names: shortening each name to the
-- shortest unambiguous one in this environment took most of this module's build (25s of
-- 31s for the server's `txn/Results.lean`).
set_option pp.fullNames true

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

/-- `NewMutex(s, pfx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/NewMutex.lean`). -/
theorem mutex_NewMutex : NewMutex.spec (GF := GF) (hG := hG) := wp_NewMutex

/-- `m.TryLock(ctx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Mutex__TryLock.lean`). -/
theorem mutex_TryLock [HasExt reflectExt] : Mutex.TryLock.spec (GF := GF) (hG := hG) := Mutex.wp_TryLock

/-- `m.Lock(ctx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Mutex__Lock.lean`). -/
theorem mutex_Lock [HasExt reflectExt] : Mutex.Lock.spec (GF := GF) (hG := hG) := Mutex.wp_Lock

/-- `m.Unlock(ctx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Mutex__Unlock.lean`). -/
theorem mutex_Unlock : Mutex.Unlock.spec (GF := GF) (hG := hG) := Mutex.wp_Unlock

/-- `lm.Lock()` of `NewLocker`'s locker
(`Spec/go_etcd_io/etcd/client/v3/concurrency/lockerMutex__Lock.lean`). -/
theorem locker_Lock [HasExt reflectExt] : lockerMutex.Lock.spec (GF := GF) (hG := hG) := lockerMutex.wp_Lock

/-- `lm.Unlock()` of `NewLocker`'s locker
(`Spec/go_etcd_io/etcd/client/v3/concurrency/lockerMutex__Unlock.lean`). -/
theorem locker_Unlock : lockerMutex.Unlock.spec (GF := GF) (hG := hG) := lockerMutex.wp_Unlock

/-- **Mutual exclusion.** Two holders of the lock on `pfx` (what `TryLock` and `Lock` return on
`nil`), `(k1, c1)` at `R1` and `(k2, c2)` at `R2`, with different create revisions, are never both
present in etcd's state `s` at a revision `a` at or after `R1` and `R2`. (Equal create revisions:
both keys were created by one transaction; a mutex's transaction creates one key, but etcd's model
does not record who wrote a key, so this is not excluded here — see `notes/decisions.md`.) -/
theorem mutex_exclusion (pfx k1 k2 : GoString) (c1 c2 R1 R2 a : w64) (s : List EtcdKv)
    (hne : c1 ≠ c2) (h1 : sint.Z R1 ≤ sint.Z a) (h2 : sint.Z R2 ≤ sint.Z a) :
    lockedAt (GF := GF) pfx k1 c1 R1 ∗ lockedAt pfx k2 c2 R2 ∗ etcdState a pfx s ⊢
      ⌜¬ (HasKeyAt k1 c1 s ∧ HasKeyAt k2 c2 s)⌝ :=
  lockedAt_exclusion pfx k1 k2 c1 c2 R1 R2 a s hne h1 h2

/-- **One holder per revision.** Two ownership facts at the same revision name the same create
revision (etcd has one state per revision, `etcdState_agree`, and both are its minimum). -/
theorem mutex_holder_unique (pfx k1 k2 : GoString) (c1 c2 R : w64) :
    lockedAt (GF := GF) pfx k1 c1 R ∗ lockedAt pfx k2 c2 R ⊢ ⌜c1 = c2⌝ := by
  unfold lockedAt
  iintro ⟨⟨%s1, #Hs1, %Hl1⟩, ⟨%s2, #Hs2, %Hl2⟩⟩
  ihave %Heq := etcdState_agree R pfx s1 s2 $$ [$Hs1 $Hs2]
  subst Heq
  ipureintro
  obtain ⟨⟨v1, hv1, -, hc1⟩, hm1⟩ := Hl1
  obtain ⟨⟨v2, hv2, -, hc2⟩, hm2⟩ := Hl2
  have a := hm1 v2 hv2
  have b := hm2 v1 hv1
  rw [hc2] at a; rw [hc1] at b
  have : sint.Z c1 = sint.Z c2 := by omega
  word

/-- `NewElection(s, pfx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/NewElection.lean`). -/
theorem election_NewElection : NewElection.spec (GF := GF) (hG := hG) := wp_NewElection

/-- `ResumeElection(s, pfx, key, rev)`
(`Spec/go_etcd_io/etcd/client/v3/concurrency/ResumeElection.lean`). -/
theorem election_ResumeElection : ResumeElection.spec (GF := GF) (hG := hG) := wp_ResumeElection

/-- `e.Campaign(ctx, val)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Election__Campaign.lean`). -/
theorem election_Campaign [HasExt reflectExt] : Election.Campaign.spec (GF := GF) (hG := hG) := Election.wp_Campaign

/-- `e.Proclaim(ctx, val)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Election__Proclaim.lean`). -/
theorem election_Proclaim : Election.Proclaim.spec (GF := GF) (hG := hG) := Election.wp_Proclaim

/-- `e.Resign(ctx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Election__Resign.lean`). -/
theorem election_Resign : Election.Resign.spec (GF := GF) (hG := hG) := Election.wp_Resign

/-- `e.Leader(ctx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Election__Leader.lean`). -/
theorem election_Leader : Election.Leader.spec (GF := GF) (hG := hG) := Election.wp_Leader

/-- `e.Observe(ctx)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/Election__Observe.lean`). -/
theorem election_Observe [HasExt reflectExt] : Election.Observe.spec (GF := GF) (hG := hG) := Election.wp_Observe

/-- **Election exclusion.** Two leaders on `pfx` (what `Campaign` returns on `nil` in its first
case, or a `Leader`/`Observe` leader fact through `leaderKvAt_leaderAt`), `(k1, c1)` at `R1` and
`(k2, c2)` at `R2`, with different create revisions, are never both present in etcd's state `s` at
a revision `a` at or after `R1` and `R2`. -/
theorem election_exclusion (pfx k1 k2 : GoString) (c1 c2 R1 R2 a : w64) (s : List EtcdKv)
    (hne : c1 ≠ c2) (h1 : sint.Z R1 ≤ sint.Z a) (h2 : sint.Z R2 ≤ sint.Z a) :
    leaderAt (GF := GF) pfx k1 c1 R1 ∗ leaderAt pfx k2 c2 R2 ∗ etcdState a pfx s ⊢
      ⌜¬ (HasKeyAt k1 c1 s ∧ HasKeyAt k2 c2 s)⌝ := by
  unfold leaderAt
  exact lockedAt_exclusion pfx k1 k2 c1 c2 R1 R2 a s hne h1 h2

/-- `NewSTM(c, apply, opts...)` (`Spec/go_etcd_io/etcd/client/v3/concurrency/NewSTM.lean`). -/
theorem stm_NewSTM : NewSTM.spec (GF := GF) (hG := hG) := wp_NewSTM

/-- **`NewSTM` for a client whose callers own nothing of etcd's current state** (any client with
`isEtcdTxnKV`: `isEtcdSTMClient_of_txnKV`): no update, and a result that is only knowledge
(persistent). `NewSTM.spec`'s special case. -/
theorem stm_NewSTM_blind (c : Loc) (pfx : GoString) (P : Nat) (apply : GoFunc) (Q : STMSt → Prop)
    (sl : GoSlice) (os : List (STMOpts → STMOpts)) (lo : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗
        isEtcdSTMClient EtcdView.blind c pfx ∗ applySpec EtcdView.blind pfx P apply Q ∗
        stmOptsAt sl os ∗ etcdReached lo ∗
        ⌜isoValid (stmOptsFold os STMOpts.init).iso ∧
          ∀ k ∈ (stmOptsFold os STMOpts.init).prefetch, pfx <+: k⌝ ∗
        ⌜(stmOptsFold os STMOpts.init).prefetch.length ≤ P ∧ P ≤ stmCallMax ∧
          ∀ k ∈ (stmOptsFold os STMOpts.init).prefetch, k.length ≤ stmKeyMax⌝ }}
      (App (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.NewSTM)) (Val #c))
        (Val #apply)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        □ stmResult pfx (stmOptsFold os STMOpts.init).iso lo Q iprop(True)
          (fun _ _ _ _ => iprop(True)) resp err }} := by
  iintro %Φ ⟨#Hpkg, #Hcl, #Hap, #Hopts, #Hlo, %Hpre, %Hsz⟩ HΦ
  ihave #Hupd := stmUpdate_blind (GF := GF) pfx (stmOptsFold os STMOpts.init).iso lo Q
  iapply stm_NewSTM EtcdView.blind c pfx P apply Q sl os lo iprop(True) (fun _ _ _ _ => iprop(True))
    $$ [$Hpkg $Hcl $Hap $Hopts $Hlo $Hupd]
  · ipureintro; exact ⟨Hpre, Hsz⟩
  inext
  iintro %resp %err #Hres
  iapply HΦ
  iexact Hres

/-- `NewSTMRepeatable(ctx, c, apply)`. -/
theorem stm_NewSTMRepeatable : NewSTMRepeatable.spec (GF := GF) (hG := hG) := wp_NewSTMRepeatable

/-- `NewSTMSerializable(ctx, c, apply)`. -/
theorem stm_NewSTMSerializable : NewSTMSerializable.spec (GF := GF) (hG := hG) :=
  wp_NewSTMSerializable

/-- `NewSTMReadCommitted(ctx, c, apply)`. -/
theorem stm_NewSTMReadCommitted : NewSTMReadCommitted.spec (GF := GF) (hG := hG) :=
  wp_NewSTMReadCommitted

end results

/-- **Only the leader proclaims** (pure). A successful `Proclaim` of `val` on `key` with the
campaign's create revision `rev > 0` (its spec's `proclaimedAt`: etcd's states `s0` at `r - 1` and
`s` at `r` are a `ProclaimStep`) happened when `key` had create revision `rev` (the guard), and
leaves `key` with create revision `rev` and the value `val`. -/
theorem proclaim_only_leader (key : GoString) (rev : w64) (val : GoString) (lease r : w64)
    (s0 s : List EtcdKv) (h : ProclaimStep key rev val lease r s0 s) (hrev : 0 < sint.Z rev) :
    HasKeyAt key rev s0 ∧ HasKeyValAt key rev val s :=
  proclaimStep_guard key rev val lease r s0 s h hrev

/-- **STM atomicity** (`SerializableSnapshot`, `Serializable`; pure). A committed attempt (what
`NewSTM`'s `nil` gives: `stmOutcome`'s `STMCommitted`, with `s` etcd's state at `R - 1` and `s'` at
`R` if the commit wrote, `s = s'` at `R` otherwise) read, for every key it read, `s`'s key-value
of the key, and `s'` is `s` with its writes applied, each key as `applyWriteKv` (unwritten keys
unchanged): the closure's reads and writes took effect atomically at `R`. `SerializableSnapshot`
also: every written key's mod revision in `s` is at most `first()`, the least header revision of
the reads. -/
theorem stm_atomicity (pfx : GoString) (lvl lo : w64) (st : STMSt) (R : w64)
    (s s' : List EtcdKv) (ops : List TxnOp) (h : STMCommitted pfx lvl lo st R s s' ops)
    (hl : lvl = isoSS ∨ lvl = isoS) :
    (∀ k e, st.reads !! k = some e → kvAt s k = e.kv) ∧
    (∀ k, kvAt s' k = applyWriteKv R k (kvAt s k) (st.writes !! k)) ∧
    (lvl = isoSS → ∃ f, FirstOk st.reads f ∧
      ∀ k, (st.writes !! k).isSome → sint.Z (modRevAt s k) < sint.Z (f + W64 1)) :=
  stmCommitted_serializable pfx lvl lo st R s s' ops h hl

/-- **STM, `RepeatableReads`** (pure): a committed attempt read `s`'s key-values (each read from
the member's latest state when made, and checked at the commit), and `s'` is `s` with its writes
applied. -/
theorem stm_repeatable_reads (pfx : GoString) (lo : w64) (st : STMSt) (R : w64)
    (s s' : List EtcdKv) (ops : List TxnOp) (h : STMCommitted pfx isoRR lo st R s s' ops) :
    (∀ k e, st.reads !! k = some e → kvAt s k = e.kv) ∧
    (∀ k, kvAt s' k = applyWriteKv R k (kvAt s k) (st.writes !! k)) :=
  stmCommitted_repeatableReads pfx lo st R s s' ops h

/-- **STM, `ReadCommitted`** (pure): the commit applied the attempt's writes to `s`; the reads
are only each their own revision's (`readFact`). -/
theorem stm_read_committed (pfx : GoString) (lo : w64) (st : STMSt) (R : w64)
    (s s' : List EtcdKv) (ops : List TxnOp) (h : STMCommitted pfx isoRC lo st R s s' ops) :
    ∀ k, kvAt s' k = applyWriteKv R k (kvAt s k) (st.writes !! k) :=
  stmCommitted_writes pfx isoRC lo st R s s' ops h

end concurrency
end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.concurrency.mutex_TryLock
#print axioms Perennial.EtcdGrove.concurrency.mutex_Lock
#print axioms Perennial.EtcdGrove.concurrency.mutex_Unlock
#print axioms Perennial.EtcdGrove.concurrency.locker_Lock
#print axioms Perennial.EtcdGrove.concurrency.locker_Unlock
#print axioms Perennial.EtcdGrove.concurrency.mutex_exclusion
#print axioms Perennial.EtcdGrove.concurrency.mutex_holder_unique
#print axioms Perennial.EtcdGrove.concurrency.election_Campaign
#print axioms Perennial.EtcdGrove.concurrency.election_Proclaim
#print axioms Perennial.EtcdGrove.concurrency.election_Resign
#print axioms Perennial.EtcdGrove.concurrency.election_Leader
#print axioms Perennial.EtcdGrove.concurrency.election_Observe
#print axioms Perennial.EtcdGrove.concurrency.election_exclusion
#print axioms Perennial.EtcdGrove.concurrency.sessionKey_injective
#print axioms Perennial.EtcdGrove.concurrency.acquisition_distinct
#print axioms Perennial.EtcdGrove.concurrency.fenceTxn_conflict_requires_reuse
#print axioms Perennial.EtcdGrove.concurrency.fenceWrite_onePutTxn
#print axioms Perennial.EtcdGrove.concurrency.onePutTxn_disjoint
#print axioms Perennial.EtcdGrove.concurrency.onePutLog_disjoint_txn
#print axioms Perennial.EtcdGrove.concurrency.onePutLog_same_key
#print axioms Perennial.EtcdGrove.concurrency.fenceInv_alloc
#print axioms Perennial.EtcdGrove.concurrency.fence_write_au
#print axioms Perennial.EtcdGrove.concurrency.km_fenceTxn_exclusion
#print axioms Perennial.EtcdGrove.concurrency.lock_fence
#print axioms Perennial.EtcdGrove.concurrency.campaign_fence
#print axioms Perennial.EtcdGrove.concurrency.fenceTxn_exclusion
#print axioms Perennial.EtcdGrove.concurrency.fenceTxn_exclusion_of_tokens
#print axioms Perennial.EtcdGrove.concurrency.proclaim_only_leader
#print axioms Perennial.EtcdGrove.concurrency.stm_NewSTM
#print axioms Perennial.EtcdGrove.concurrency.stm_NewSTM_blind
#print axioms Perennial.EtcdGrove.concurrency.stm_atomicity
#print axioms Perennial.EtcdGrove.concurrency.stm_repeatable_reads
#print axioms Perennial.EtcdGrove.concurrency.stm_read_committed

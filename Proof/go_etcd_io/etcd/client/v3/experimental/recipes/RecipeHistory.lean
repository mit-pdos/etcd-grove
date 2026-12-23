/- Recipe writes at one revision either change one record or only delete.
On a well-formed log a pure delete cannot remove the same key twice. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueOps
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.concurrency.Contender

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI client concurrency mvcc txn

def recipeStep (cs : List Change) : Prop := cs.length ≤ 1 ∨ putKeysOf cs = []

def recipeLog (L : Log) : Prop := ∀ cs ∈ L, recipeStep cs

theorem recipeLog_init : recipeLog [[]] := by simp [recipeLog, recipeStep]

theorem recipeLog_nodup (L : Log) (h : recipeLog L) (hwf : LogWf' L) :
    NoDupKeysPerRev L := by
  intro cs hcs
  rcases h cs hcs with hs | hd
  · match cs with
    | [] | [_] => simp
    | _ :: _ :: _ => simp at hs
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hcs
  have hdel : DelsPresent (W64 i) (stateAt L (i - 1)) cs :=
    fun j k => hwf.2 i cs j k (by rw [List.getElem?_eq_getElem hi, heq])
  apply (keys_nodup_iff_check cs _ hdel).2
  simp [hd]

theorem recipeLog_onePut (P : GoString → Prop) (L : Log) (h : recipeLog L) :
    onePutLog P L := by
  intro cs hcs
  rcases h cs hcs with hs | hd
  · match cs with
    | [] => exact onePutKey_nil P
    | [c] => exact onePutKey_singleton P c
    | _ :: _ :: _ => simp at hs
  refine ⟨[], fun k v l hk _ => False.elim ?_⟩
  have hm : k ∈ putKeysOf cs := List.mem_filterMap.2 ⟨_, hk, rfl⟩
  simp [hd] at hm

theorem recipeLog_commit (σ : KVState) (cs : List Change) (h : recipeLog σ.changes)
    (hs : recipeStep cs) : recipeLog (σ.commit cs).changes := by
  unfold KVState.commit
  split
  · exact h
  intro ds hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h ds hd
  · rwa [List.mem_singleton.mp hd]

theorem recipeStep_deletes (s : List EtcdKv) :
    recipeStep (s.map fun v => Change.del v.key) := by
  right
  induction s with
  | nil => rfl
  | cons _ _ _ => simp [putKeysOf]

theorem recipeLog_delete (o : OpFull) (σ : KVState) (h : recipeLog σ.changes) :
    recipeLog (kvOpStep (.deleteRange (deleteWireOf o)) σ).changes :=
  recipeLog_commit σ _ h (recipeStep_deletes _)

theorem recipeLog_revoke (id : w64) (σ : KVState) (h : recipeLog σ.changes) :
    recipeLog (kvOpStep (.leaseRevoke id) σ).changes := by
  simp only [kvOpStep]
  split
  · exact recipeLog_commit σ (revokeChanges σ.kvs id) h (recipeStep_deletes _)
  exact h

theorem recipeLog_branch (t : TxnModel) (σ : KVState) (h : recipeLog σ.changes)
    (hb : ∀ b r, recipeStep (srvOps σ.kvs r σ.kvs ((txnWireOf t).branch b)).1) :
    recipeLog (kvOpStep (.txn (txnWireOf t)) σ).changes := by
  simp only [kvOpStep]
  split
  · exact recipeLog_commit σ _ h (hb _ _)
  exact h

theorem recipeLog_txn (lease : w64) (t : TxnModel) (ht : queueWrite lease t)
    (σ : KVState) (h : recipeLog σ.changes) :
    recipeLog (kvOpStep (.txn (txnWireOf t)) σ).changes := by
  apply recipeLog_branch t σ h
  intro b r
  cases ht <;> cases b <;>
    simp [TxnModel.branch, txnWireOf, opWire, newKeyTxn, deleteRevTxn, srvOp, srvOps] <;>
    first | exact recipeStep_deletes _ | left; simp

theorem recipeLog_contender (t : TxnModel) (ht : contenderTxn t)
    (σ : KVState) (h : recipeLog σ.changes) :
    recipeLog (kvOpStep (.txn (txnWireOf t)) σ).changes := by
  apply recipeLog_branch t σ h
  intro b r
  cases ht <;> cases b <;>
    simp [TxnModel.branch, txnWireOf, opWire, acquireTxn, campaignTxn, proclaimTxn,
      resignTxn, srvOp, srvOps] <;>
    first | exact recipeStep_deletes _ | left; simp

end Perennial.EtcdGrove.recipes

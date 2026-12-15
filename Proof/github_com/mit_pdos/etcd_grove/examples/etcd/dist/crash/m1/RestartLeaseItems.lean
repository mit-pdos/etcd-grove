/- Recover all committed lease attachments when restoring the MVCC index at restart. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRecvOn
@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts]

theorem restartLeaseItems (γr : ReadNames) (A : List EntryModel)
    (h0 : γr.kv.log0 = [[], []]) (hp : γr.raft.pre = [])
    (hkeys : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A)) :
    ∀ it lid, (mvcc.pendItems (kvModel γr.kv A) []).lookup it = some lid →
      lid ∈ (appliedTableM γr A).ids ∧ (it.Key'.length : Int) < 2 ^ 63 - 1 := by
  have hl0 : mvcc.LogNoLease ([[], []] : mvcc.Log) := by
    intro cs hcs c hc
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hcs
    rcases hcs with rfl | rfl <;> simp at hc
  have hlive : keysLeasesLive (kvFold γr.kv A) := by
    unfold kvFold; rw [h0]; exact keysLeasesLive_kvRaftOfOn _ _ _ _ hl0
  intro it lid h
  rw [mvcc.api.pendItems_nil] at h
  rw [appliedTableM_eq_model γr A hp]
  refine ⟨hlive it.Key' lid h, ?_⟩
  have h' : ((mvcc.findKey it.Key' (mvcc.stateAfter (kvModel γr.kv A))).bind mvcc.kvLease) = some lid := h
  cases hf : mvcc.findKey it.Key' (mvcc.stateAfter (kvModel γr.kv A)) with
  | none => rw [hf] at h'; cases h'
  | some kv =>
    have hk : kv.key = it.Key' := by unfold mvcc.findKey at hf; simpa using List.find?_some hf
    have hl := mvcc.stateAfter_keys hkeys kv (List.mem_of_find?_eq_some hf)
    rw [hk] at hl
    unfold etcdKeyMax at hl
    omega

theorem restartLeaseItems_eq (γr : ReadNames) (A : List EntryModel) :
    mvcc.pendItems (kvModel γr.kv A) [] = srvApi.itemsOfLog (kvModel γr.kv A) :=
  mvcc.api.pendItems_nil _

end Perennial.EtcdGrove

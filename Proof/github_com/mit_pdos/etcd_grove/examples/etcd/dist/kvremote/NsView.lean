/- Lean-first (no Rocq counterpart).

# The kv workload's store through the namespace wrapper, as a KV state (etcd-grove#100, 2026-12-19)

`ViewOf p σ σv`: the raw state `σ`'s current store is `σv`'s with every key prefixed by `p`, at the same
revision, with the same leases: what a client of the wrapper with the prefix `p` sees as the state `σv`.
`viewSt p σ` is such a `σv` (no history: the current store as its base) when every key of `σ` has the prefix
(`viewOf_viewSt`), and every `σv` of `σ` has the abstraction `gstOf` of `viewSt p σ` (`gstOf_viewOf`). The
server's steps of a prefixed put (`viewOf_put`) and delete (`viewOf_del`) are the view's steps of the put and
the delete.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsPfx
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Refine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open mvcc etcd_txnlin

section pure
variable [GooseExts]

/-- **`σ` is the view `σv`'s store under the prefix `p`** (see the file header). -/
def ViewOf (p : GoString) (σ σv : KVState) : Prop :=
  σ.kvs = σv.kvs.map (EtcdKv.pk p) ∧ σ.rev = σv.rev ∧ σ.leases = σv.leases

/-- **The view of `σ` under `p`**: its current store, keys stripped, as a base with no history. -/
def viewSt (p : GoString) (σ : KVState) : KVState :=
  { compacted := σ.rev, base := storeOf (σ.kvs.map (EtcdKv.unpfx p.length)), changes := [],
    leases := σ.leases }

theorem pairwise_pk (p : GoString) (t : List EtcdKv) :
    (t.map (EtcdKv.pk p)).Pairwise etcdKvLess ↔ t.Pairwise etcdKvLess := by
  rw [List.pairwise_map]
  constructor <;> intro h <;> refine List.Pairwise.imp ?_ h <;> intro a b hab <;>
    simpa [etcdKvLess, EtcdKv.pk, go.goStringLt_append_left_iff] using hab

theorem viewSt_rev (p : GoString) (σ : KVState) : (viewSt p σ).rev = σ.rev := by
  simp [viewSt, KVState.rev]

theorem viewSt_kvs (p : GoString) (σ : KVState) (h : ∀ v ∈ σ.kvs, p <+: v.key) :
    (viewSt p σ).kvs = σ.kvs.map (EtcdKv.unpfx p.length) := by
  have hs : (σ.kvs.map (EtcdKv.unpfx p.length)).Pairwise etcdKvLess := by
    rw [← pairwise_pk p, map_pk_unpfx p σ.kvs h]
    exact σ.kvs_sorted
  rw [KVState.kvs_eq]
  simp only [viewSt, runFrom]
  exact kvs_storeOf _ hs

/-- **`viewSt p σ` is a view of `σ`**, when every key of `σ` has the prefix `p`. -/
theorem viewOf_viewSt (p : GoString) (σ : KVState) (h : ∀ v ∈ σ.kvs, p <+: v.key) :
    ViewOf p σ (viewSt p σ) := by
  refine ⟨?_, (viewSt_rev p σ).symm, rfl⟩
  rw [viewSt_kvs p σ h, map_pk_unpfx p σ.kvs h]

theorem ViewOf.keys {p : GoString} {σ σv : KVState} (h : ViewOf p σ σv) : ∀ v ∈ σ.kvs, p <+: v.key := by
  rw [h.1]; exact keys_pk p σv.kvs

/-- **The abstraction of a view**: every view of `σ` has `viewSt p σ`'s. -/
theorem gstOf_viewOf {p : GoString} {σ σv : KVState} (h : ViewOf p σ σv) : gstOf (viewSt p σ) = gstOf σv := by
  unfold gstOf
  rw [viewSt_kvs p σ h.keys, viewSt_rev, h.1, map_unpfx_pk, h.2.1]

/-! ## Steps -/

theorem viewOf_commit {p : GoString} {σ σv : KVState} (h : ViewOf p σ σv) (cs : List Change) :
    ViewOf p (σ.commit (cs.map (Change.pk p))) (σv.commit cs) := by
  by_cases hc : cs = []
  · subst hc; simp only [List.map_nil, KVState.commit_nil]; exact h
  have hc' : cs.map (Change.pk p) ≠ [] := by simpa using hc
  refine ⟨?_, ?_, ?_⟩
  · rw [KVState.commit_kvs _ _ hc', KVState.commit_kvs _ _ hc, h.1, h.2.1, applyChanges_pk]
  · rw [KVState.commit_rev _ _ hc', KVState.commit_rev _ _ hc, h.2.1]
  · rw [KVState.commit_leases, KVState.commit_leases, h.2.2]

theorem putChangeOf_pfx (p : GoString) (w : OpFull) (pv : Option EtcdKv) :
    txn.putChangeOf (w.pfx p) (pv.map (EtcdKv.pk p)) = (txn.putChangeOf w pv).pk p := by
  cases pv <;> simp [txn.putChangeOf, txn.putValOf, txn.putLeaseOf, OpFull.pfx, Change.pk, EtcdKv.pk] <;>
    exact ⟨rfl, rfl⟩

/-- **A prefixed put's step is the view's put's.** -/
theorem viewOf_put {p : GoString} {σ σv : KVState} (h : ViewOf p σ σv) (w : OpFull) :
    ViewOf p (kvOpStep (.put (w.pfx p)) σ) (kvOpStep (.put w) σv) := by
  have hf : findKey (w.pfx p).key σ.kvs = (findKey w.key σv.kvs).map (EtcdKv.pk p) := by
    rw [h.1]; exact findKey_pk p w.key σv.kvs
  have hlm : σ.leaseMissing (w.pfx p).leaseID ↔ σv.leaseMissing w.leaseID := by
    simp [KVState.leaseMissing, h.2.2, OpFull.pfx]
  have hnp : txn.needsPrev (w.pfx p) = txn.needsPrev w := by simp [txn.needsPrev, OpFull.pfx]
  show ViewOf p
    (if σ.leaseMissing (w.pfx p).leaseID then σ
      else if (txn.needsPrev (w.pfx p) && (findKey (w.pfx p).key σ.kvs).isNone) = true then σ
      else σ.commit [txn.putChangeOf (w.pfx p) (findKey (w.pfx p).key σ.kvs)])
    (if σv.leaseMissing w.leaseID then σv
      else if (txn.needsPrev w && (findKey w.key σv.kvs).isNone) = true then σv
      else σv.commit [txn.putChangeOf w (findKey w.key σv.kvs)])
  by_cases h1 : σv.leaseMissing w.leaseID
  · rw [_root_.if_pos (hlm.2 h1), _root_.if_pos h1]; exact h
  rw [_root_.if_neg (fun h' => h1 (hlm.1 h')), _root_.if_neg h1, hf, hnp]
  by_cases h2 : txn.needsPrev w && (findKey w.key σv.kvs).isNone
  · have h2' : (txn.needsPrev w && ((findKey w.key σv.kvs).map (EtcdKv.pk p)).isNone) = true := by
      simpa [Option.isNone_map] using h2
    rw [_root_.if_pos h2', _root_.if_pos h2]; exact h
  · have h2' : ¬ (txn.needsPrev w && ((findKey w.key σv.kvs).map (EtcdKv.pk p)).isNone) = true := by
      simpa [Option.isNone_map] using h2
    rw [_root_.if_neg h2', _root_.if_neg h2, putChangeOf_pfx]
    exact viewOf_commit h [txn.putChangeOf w (findKey w.key σv.kvs)]

theorem delChanges_pfx (p : GoString) (hp : PfxGood p) (t : List EtcdKv) (w : OpFull) :
    txn.delChanges (t.map (EtcdKv.pk p)) (w.pfx p) = (txn.delChanges t w).map (Change.pk p) := by
  unfold txn.delChanges
  rw [rangeIn_pfx p hp, List.map_map, List.map_map]
  rfl

/-- **A prefixed delete's step is the view's delete's.** -/
theorem viewOf_del {p : GoString} (hp : PfxGood p) {σ σv : KVState} (h : ViewOf p σ σv) (w : OpFull) :
    ViewOf p (kvOpStep (.deleteRange (w.pfx p)) σ) (kvOpStep (.deleteRange w) σv) := by
  show ViewOf p (σ.commit (txn.delChanges σ.kvs (w.pfx p))) (σv.commit (txn.delChanges σv.kvs w))
  have e : txn.delChanges σ.kvs (w.pfx p) = (txn.delChanges σv.kvs w).map (Change.pk p) := by
    rw [h.1]; exact delChanges_pfx p hp σv.kvs w
  rw [e]
  exact viewOf_commit h _

end pure

end etcd_dist
end EtcdGrove
end Perennial

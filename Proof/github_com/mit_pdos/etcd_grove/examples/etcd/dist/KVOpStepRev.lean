/- Lean-first (no Rocq counterpart).

# A step's revision grows by at most one (k8s-dist K10-19)

`kvOpStep_rev_le_succ`, moved down from `client/AuthLeaseCellModel.lean` (statement and name unchanged), so
that `KVPfxHist`'s write constructors, whose callers discharge their at-most-one-revision premise with it
(R-a: one time receipt per firing pays for the revision it adds), reach it without the cell model.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_authlease

open go_etcd_io.etcd.server.v3.etcdserver

/-- A step's revision grows by at most one. -/
theorem kvOpStep_rev_le_succ (op : KVOp) (σ : KVState) : (kvOpStep op σ).rev ≤ σ.rev + 1 := by
  have hc : ∀ cs, (σ.commit cs).rev ≤ σ.rev + 1 := fun cs => by
    by_cases h : cs = []
    · subst h; rw [KVState.commit_nil]; omega
    · rw [KVState.commit_rev σ cs h]; omega
  cases op with
  | put o => simp only [kvOpStep]; split; · omega
             split; · omega
             exact hc _
  | range o => simp only [kvOpStep]; omega
  | deleteRange o => exact hc _
  | txn t => simp only [kvOpStep]; split; · exact hc _
             omega
  | leaseGrant id ttl => simp only [kvOpStep]; split; · simp only [KVState.rev]; omega
                         omega
  | leaseRevoke id => simp only [kvOpStep]; split; · have := hc (revokeChanges σ.kvs id)
                                                     simp only [KVState.rev] at this ⊢; omega
                      omega

end etcd_authlease
end EtcdGrove
end Perennial

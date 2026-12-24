/- The recipes' log property meets the adapter's watcher condition (`isCursorWatcher_of_km`). -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeHistory
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWatchClient
public import Proof.go_etcd_io.etcd.client.v3.CursorWatchKM

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode client mvcc txn go_etcd_io.etcd.cache.v3

/-- The recipes' log property gives distinct keys per revision on a well-formed log. -/
theorem recipe_noDup (γ : KMNames) (hW : γ.W = recipeLog) : γ.NoDup := by
  intro l L hl hp hwf
  refine recipeLog_nodup L (fun cs hcs => ?_) hwf
  rcases List.mem_cons.1 (hp.subset hcs) with rfl | hc
  · left; simp
  · exact (hW ▸ hl : recipeLog l) cs hc

end Perennial.EtcdGrove.recipes

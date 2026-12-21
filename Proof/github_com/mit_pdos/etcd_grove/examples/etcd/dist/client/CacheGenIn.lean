/- Lean-first (no Rocq counterpart).

# The cache workload's inputs as txnwork's (kvscw-cache, #84, 2026-12-06)

The model inputs `cacheGen` (`examples/etcd/dist/client/watch.go`) builds, over txnwork's extended model
(`ModelLemmas.lean`), and that they are inputs `Gen` may return (`GenIn`): what the old model's
`txnwork/GenLemmas.lean` (`genIn_key`, removed with the old model in `fdbbf79b7d`) gave `cacheGen`'s proof.

- `cacheRangeM k`: a reader's `Input{Kind: KRange, Key: k}` (a range of the key alone, default options);
  `GenIn` for a workload key (`genIn_cacheRange`).
- `cachePutM k v`: a writer's `Input{Kind: KPut, Key: k, Val: v}` (no flags); `GenIn` for a workload key
  and one of the workload's values `valsL` (`genIn_cachePut`). (The approved Go port draws a writer's
  value from `etcdstart.Gen`'s `"a"`..`"d"`, which are not in `valsL`: see `tw2-status.md`, "## cache".)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open EtcdGrove.etcd_txnlin

section pure
variable [GooseExts]

/-- **A reader's input** (see the file header). -/
def cacheRangeM (k : GoString) : InM :=
  ⟨W64 0, k, [], [], W64 0, ⟨W64 0, W64 0, W64 0, false⟩, [], [], [], [], false⟩

/-- **A writer's input** (see the file header). -/
def cachePutM (k v : GoString) : InM :=
  ⟨W64 1, k, v, [], W64 0, ⟨W64 0, W64 0, W64 0, false⟩, [], [], [], [], false⟩

/-- A reader's input is one `Gen` may return. -/
theorem genIn_cacheRange {k : GoString} (hk : k ∈ wksL) : GenIn (cacheRangeM k) := by
  have e : (cacheRangeM k).kind = W64 0 := rfl
  refine ⟨⟨?_, ?_, fun _ => ⟨hk, Or.inl rfl, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · show optOkG ⟨W64 0, W64 0, W64 0, false⟩
    unfold optOkG sortNoneLimitL; simp
  · intro h; rw [e] at h; exact absurd h (by decide)
  · intro h; rw [e] at h; exact absurd h (by decide)
  · simp [allRefs, cacheRangeM]
  · simp [sizeIn, cacheRangeM]
  · simp [putKeys, cacheRangeM]
  · intro h; rw [e] at h; exact absurd h (by decide)
  · unfold liveBugShapeL
    rw [ite_eq_left e]
    show sortNoneLimitL ⟨W64 0, W64 0, W64 0, false⟩ = false
    unfold sortNoneLimitL; simp

/-- A writer's input of a workload key and value is one `Gen` may return. -/
theorem genIn_cachePut {k v : GoString} (hk : k ∈ wksL) (hv : v ∈ valsL) : GenIn (cachePutM k v) := by
  have e : (cachePutM k v).kind = W64 1 := rfl
  refine ⟨⟨?_, ?_, ?_, fun _ => ⟨hk, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [e]; decide
  · rw [e]; decide
  · intro h; rw [e] at h; exact absurd h (by decide)
  · show ignValOkG (W64 0) v
    refine ⟨by decide, by decide, ?_⟩
    rw [ite_eq_right (by decide)]
    exact hv
  · intro h; rw [e] at h; exact absurd h (by decide)
  · simp [allRefs, cachePutM]
  · simp [sizeIn, cachePutM]
  · intro k' hk'
    simp [putKeys, cachePutM] at hk'
    rw [hk']; exact hk
  · intro h; rw [e] at h; exact absurd h (by decide)
  · unfold liveBugShapeL
    rw [ite_eq_right (by rw [e]; decide), ite_eq_left (by rw [e]; decide)]

end pure

end etcd_dist_client
end EtcdGrove
end Perennial

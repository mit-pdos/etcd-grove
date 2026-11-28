/-
Lean-first (no Rocq counterpart).

# The store's lists: few and short keys under a prefix (k8s-dist K8-12)

`kvKeysShortP p σ`: `kvKeysShort` restricted to the keys under `p` (moved here from the dist's
`StoreList.lean`, unchanged). What a list or a watch of a scope under `p` needs of the state (the
scope's count below `2 ^ 41`, a page's last key shorter than `opKeyMax`): the specs of `GetList`,
`pagedChunks` and the watches take it on their prefix instead of the whole state's `kvKeysShort`,
since on a shared KV other users' keys may be long and many. A separate module so that the specs
need not rebuild `ListDefs`'s importers.
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.ListDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

section pure
variable [GooseExts]

/-- **`kvKeysShort` under a prefix** (K8-11): at every revision, fewer than `2 ^ 41` key-values under `p`, each
key under `p` shorter than `opKeyMax`. What a list of a scope under `p` needs (its count, its pages' last keys). -/
def kvKeysShortP (p : GoString) (σ : KVState) : Prop :=
  ∀ R ≤ σ.rev, ((σ.at R).kvs.filter (fun kv => decide (p <+: kv.key))).length < 2 ^ 41 ∧
    ∀ kv ∈ (σ.at R).kvs, p <+: kv.key → kv.key.length < opKeyMax

/-- The whole state's bound gives every prefix's (the in-process store's). -/
theorem kvKeysShort_P (p : GoString) {σ : KVState} (h : kvKeysShort σ) : kvKeysShortP p σ :=
  fun R hR => ⟨Nat.lt_of_le_of_lt (List.length_filter_le _ _) (h R hR).1,
    fun kv hkv _ => (h R hR).2 kv hkv⟩

/-- A longer prefix keeps the bound (a list's scope, under the store's prefix, under `/registry/`). -/
theorem kvKeysShortP_mono {p p' : GoString} {σ : KVState} (hp : p <+: p') (h : kvKeysShortP p σ) :
    kvKeysShortP p' σ := by
  intro R hR
  obtain ⟨h1, h2⟩ := h R hR
  refine ⟨Nat.lt_of_le_of_lt ?_ h1, fun kv hkv hk => h2 kv hkv (hp.trans hk)⟩
  have e : (σ.at R).kvs.filter (fun kv => decide (p' <+: kv.key)) =
      ((σ.at R).kvs.filter (fun kv => decide (p <+: kv.key))).filter
        (fun kv => decide (p' <+: kv.key)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro kv _
    by_cases hk : p' <+: kv.key
    · simp [hk, hp.trans hk]
    · simp [hk]
  rw [e]; exact List.length_filter_le _ _

/-- A key in a list's scope is under its prefix. -/
theorem kInScope_prefix {kp : GoString} {recur : Bool} {k : GoString} (h : kInScope kp recur k = true) :
    kp <+: k := by
  unfold kInScope at h
  cases recur
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h; rw [h]; exact List.prefix_refl _
  · simpa using h

/-- A filter selecting keys under `kp` (a list's scope, a page from a key) keeps no more than the
key-values under `kp`. -/
theorem filter_le_pfx (l : List EtcdKv) (kp : GoString) (g : EtcdKv → Bool)
    (hg : ∀ v, g v = true → kp <+: v.key) :
    (l.filter g).length ≤ (l.filter fun kv => decide (kp <+: kv.key)).length := by
  have e : l.filter g = (l.filter fun kv => decide (kp <+: kv.key)).filter g := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    cases hv : g v
    · simp
    · simp [hg v hv]
  rw [e]; exact List.length_filter_le _ _

end pure

end k8s
end EtcdGrove
end Perennial

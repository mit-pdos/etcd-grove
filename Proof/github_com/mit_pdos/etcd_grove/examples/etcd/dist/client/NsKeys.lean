/- Lean-first (no Rocq counterpart).

# The kv workload's namespace in the cluster's store (etcd-grove#100, 2026-12-19)

The kv workload's client machines (`kvremote.NodeNS`) send every key through etcd's namespace wrapper with
the prefix `kvremote.Namespace = "ns/"`, and no other workload of the deployment writes keys, so every key of
the cluster's store lies under it: `NsKeys σ`. `RunKV` then reads the store without the wrapper
(`outsideNamespace`): two count-only gets, of `[\x00, "ns/")` and of `["ns0", ∞)` (`"ns0"` is
`kvremote.NamespaceEnd`, `GetPrefixRangeEnd("ns/")`), and panics if either counts a key. At a state with
`NsKeys`, both count none (`nsBelow_count`, `nsAbove_count`: a key with the prefix is neither below the
prefix nor at or above its range end, `concurrency.inRange_prefix`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.PrefixRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open client

section pure
variable [GooseExts]

/-- **The kv workload's namespace** (`kvremote.Namespace`). -/
def nsPfx : GoString := go!"ns/"

/-- **The end of the namespace's keys** (`kvremote.NamespaceEnd`, `GetPrefixRangeEnd(Namespace)`). -/
def nsEnd : GoString := go!"ns0"

/-- **Every key of the state's current store lies under the namespace.** -/
def NsKeys (σ : KVState) : Prop := ∀ v ∈ σ.kvs, nsPfx <+: v.key

/-- The namespace's range end is `nsEnd`. -/
theorem prefixRangeEnd_nsPfx : prefixRangeEnd nsPfx = nsEnd := by
  decide

/-- **`countRange(cli, key, end)`'s get**: `Get(key, WithRange(end), WithCountOnly())`. -/
def countGetOpts (e : GoString) : List (OpFull → OpFull) := [withRangeM e, withCountOnlyM]

/-- A key under the namespace is not below it, and is below its range end. -/
theorem ns_key_bounds (k : GoString) (h : nsPfx <+: k) :
    ¬ go.GoStringLt k nsPfx ∧ go.GoStringLt k nsEnd := by
  have h' := (concurrency.inRange_prefix nsPfx k (by decide)).2 h
  rw [prefixRangeEnd_nsPfx] at h'
  have hne : nsEnd ≠ [] := by decide
  have hne0 : nsEnd ≠ [W8 0] := by decide
  simp only [inRange, hne, hne0, ite_false, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h'
  exact h'

/-- The range `[key, end)` of the get `countRange` sends holds no key of a store whose keys all lie under the
namespace, when every key under it is outside the range. -/
theorem countGet_rangeIn_nil (key e : GoString) (s : List EtcdKv) (hs : ∀ v ∈ s, nsPfx <+: v.key)
    (hout : ∀ k, nsPfx <+: k → inRange key e k = false) :
    rangeIn s (rangeWireOf (opGetModel key (countGetOpts e))) = [] := by
  unfold rangeIn
  rw [List.filter_eq_nil_iff]
  intro v hv
  have := hout v.key (hs v hv)
  simp only [rangeWireOf, opGetModel, opFold, countGetOpts, List.foldl, withRangeM, withCountOnlyM,
    OpFull.getInit, txn.rangeOpOf] at this ⊢
  simp [this]

/-- **The count of `[\x00, ns/)` is zero** at a state whose keys all lie under the namespace. -/
theorem nsBelow_count (σ : KVState) (h : NsKeys σ) :
    txn.srvCount (rangeWireOf (opGetModel [W8 0] (countGetOpts nsPfx))) σ.kvs true = W64 0 := by
  have hnil : rangeIn σ.kvs (rangeWireOf (opGetModel [W8 0] (countGetOpts nsPfx))) = [] := by
    refine countGet_rangeIn_nil _ _ _ h (fun k hk => ?_)
    have hb := (ns_key_bounds k hk).1
    have hne : nsPfx ≠ [] := by decide
    unfold inRange
    split
    · exact absurd ‹_› hne
    · have hne0 : ¬ nsPfx = [0#8] := by decide
      simp [hb, hne0]
  unfold txn.srvCount
  rw [hnil]
  simp [rangeWireOf, opGetModel, opFold, countGetOpts, withRangeM, withCountOnlyM, txn.rangeOpOf]

/-- **The count of `[ns0, ∞)` is zero** at a state whose keys all lie under the namespace. -/
theorem nsAbove_count (σ : KVState) (h : NsKeys σ) :
    txn.srvCount (rangeWireOf (opGetModel nsEnd (countGetOpts [W8 0]))) σ.kvs true = W64 0 := by
  have hnil : rangeIn σ.kvs (rangeWireOf (opGetModel nsEnd (countGetOpts [W8 0]))) = [] := by
    refine countGet_rangeIn_nil _ _ _ h (fun k hk => ?_)
    have hb := (ns_key_bounds k hk).2
    simp [inRange, hb]
  unfold txn.srvCount
  rw [hnil]
  simp [rangeWireOf, opGetModel, opFold, countGetOpts, withRangeM, withCountOnlyM, txn.rangeOpOf]

end pure

end etcd_dist
end EtcdGrove
end Perennial

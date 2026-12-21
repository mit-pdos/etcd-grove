/- Lean-first (no Rocq counterpart).

# Stores under a prefix, purely (etcd-grove#100, 2026-12-19)

The kv workload's store seen through etcd's namespace wrapper: the raw store is the workload's store with every
key prefixed (`EtcdKv.pk p`, the inverse of `EtcdKv.unpfx p.length` on keys with the prefix). The server's
semantics commute with the prefix: the lookup of a prefixed key (`findKey_pk`), a put of it (`putKv_pk`), a
change list with prefixed keys (`applyChanges_pk`), the range of a prefixed request (`inRange_pfx`,
`rangeIn_pfx`: `OpFull.pfx`, the wrapper's `prefixOp`), for a prefix whose range end is not the open end
(`PfxGood`: non-empty, not all `0xff`; `"ns/"`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView
public import Proof.go_etcd_io.etcd.client.v3.PrefixRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open mvcc

section pure
variable [GooseExts]

/-- **A prefix the wrapper's ranges stay under**: non-empty, its range end not the open end. -/
def PfxGood (p : GoString) : Prop := p ≠ [] ∧ prefixRangeEnd p ≠ [W8 0]

theorem pfxGood_ns : PfxGood go!"ns/" := by
  constructor <;> decide

/-- **A key-value with its key prefixed by `p`.** -/
def EtcdKv.pk (p : GoString) (v : EtcdKv) : EtcdKv := { v with key := p ++ v.key }

@[simp] theorem EtcdKv.pk_key (p : GoString) (v : EtcdKv) : (v.pk p).key = p ++ v.key := rfl

theorem EtcdKv.unpfx_pk (p : GoString) (v : EtcdKv) : (v.pk p).unpfx p.length = v := by
  cases v; simp [EtcdKv.pk, EtcdKv.unpfx]

theorem EtcdKv.pk_unpfx (p : GoString) (v : EtcdKv) (h : p <+: v.key) : (v.unpfx p.length).pk p = v := by
  obtain ⟨t, ht⟩ := h
  cases v with
  | mk key c m ver val l =>
    simp only [EtcdKv.pk, EtcdKv.unpfx] at *
    subst ht
    simp

/-- A store all of whose keys have the prefix `p` is the prefixed store of its stripped keys. -/
theorem map_pk_unpfx (p : GoString) (s : List EtcdKv) (h : ∀ v ∈ s, p <+: v.key) :
    (s.map (EtcdKv.unpfx p.length)).map (EtcdKv.pk p) = s := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id s]
  exact List.map_congr_left (fun v hv => EtcdKv.pk_unpfx p v (h v hv))

theorem map_unpfx_pk (p : GoString) (t : List EtcdKv) :
    (t.map (EtcdKv.pk p)).map (EtcdKv.unpfx p.length) = t := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id t]
  exact List.map_congr_left (fun v _ => EtcdKv.unpfx_pk p v)

theorem keys_pk (p : GoString) (t : List EtcdKv) : ∀ v ∈ t.map (EtcdKv.pk p), p <+: v.key := by
  intro v hv
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  exact List.prefix_append p w.key

/-! ## Lookups and puts -/

theorem findKey_pk (p k : GoString) (t : List EtcdKv) :
    findKey (p ++ k) (t.map (EtcdKv.pk p)) = (findKey k t).map (EtcdKv.pk p) := by
  unfold findKey
  rw [List.find?_map]
  have e : ((fun v : EtcdKv => decide (v.key = p ++ k)) ∘ EtcdKv.pk p) = (fun v => decide (v.key = k)) := by
    funext v; simp [EtcdKv.pk]
  rw [e]

theorem btInsert_pk (p : GoString) (nv : EtcdKv) :
    ∀ t : List EtcdKv, btInsert etcdKvLess (nv.pk p) (t.map (EtcdKv.pk p)) =
      (btInsert etcdKvLess nv t).map (EtcdKv.pk p)
  | [] => rfl
  | w :: ws => by
    have ih := btInsert_pk p nv ws
    simp only [List.map_cons, btInsert, etcdKvLess, EtcdKv.pk_key, go.goStringLt_append_left_iff]
    by_cases h1 : go.GoStringLt w.key nv.key <;> by_cases h2 : go.GoStringLt nv.key w.key <;>
      simp_all [EtcdKv.pk]

theorem putKv_pk (p : GoString) (r : w64) (k v : GoString) (l : w64) (t : List EtcdKv) :
    putKv r (p ++ k) v l (t.map (EtcdKv.pk p)) = (putKv r k v l t).map (EtcdKv.pk p) := by
  have hf := findKey_pk p k t
  unfold findKey at hf
  unfold putKv
  simp only [hf]
  cases t.find? (fun v => decide (v.key = k)) with
  | none =>
    simp only [Option.map_none]
    exact btInsert_pk p { key := k, createRev := r, modRev := r, version := W64 1, value := v, lease := l } t
  | some w =>
    simp only [Option.map_some]
    exact btInsert_pk p { w with modRev := r, version := w.version + W64 1, value := v, lease := l } t

/-! ## Changes -/

/-- **A change with its key prefixed by `p`.** -/
def mvcc.Change.pk (p : GoString) : Change → Change
  | .put k v l => .put (p ++ k) v l
  | .del k => .del (p ++ k)

theorem applyChange_pk (p : GoString) (r : w64) (t : List EtcdKv) (c : Change) :
    applyChange r (t.map (EtcdKv.pk p)) (c.pk p) = (applyChange r t c).map (EtcdKv.pk p) := by
  cases c with
  | put k v l => exact putKv_pk p r k v l t
  | del k =>
    simp only [Change.pk, applyChange]
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro w _
    simp [EtcdKv.pk]

theorem applyChanges_pk (p : GoString) (r : w64) :
    ∀ (cs : List Change) (t : List EtcdKv),
      applyChanges r (t.map (EtcdKv.pk p)) (cs.map (Change.pk p)) = (applyChanges r t cs).map (EtcdKv.pk p)
  | [], _ => rfl
  | c :: cs, t => by
    simp only [applyChanges, List.map_cons, List.foldl_cons] at *
    rw [applyChange_pk]
    exact applyChanges_pk p r cs _

/-! ## Ranges -/

/-- **A prefixed request's range holds the prefixed keys of the request's range.** -/
theorem inRange_pfx (p : GoString) (hp : PfxGood p) (key e k : GoString) :
    inRange (p ++ key) (pfxEnd p e) (p ++ k) = inRange key e k := by
  obtain ⟨hp0, hpe⟩ := hp
  unfold pfxEnd
  by_cases he : e = []
  · subst he
    simp [inRange]
  by_cases he0 : e = [W8 0]
  · subst he0
    have hin := (concurrency.inRange_prefix p (p ++ k) hp0).2 (List.prefix_append p k)
    have hne : prefixRangeEnd p ≠ [] := concurrency.prefixRangeEnd_ne_nil p
    simp only [inRange, hne, hpe, ite_false, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hin
    simp only [inRange, he, hne, hpe, ite_false, ite_true, ↓reduceIte,
      go.goStringLt_append_left_iff, hin.2, decide_true, Bool.and_true]
  · have hne : p ++ e ≠ [] := by simp [hp0]
    have hne0 : p ++ e ≠ [W8 0] := by
      intro h
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at hl
      have : 0 < p.length := List.length_pos_iff.2 hp0
      have : 0 < e.length := List.length_pos_iff.2 he
      omega
    simp only [inRange, he, he0, hne, hne0, ite_false, go.goStringLt_append_left_iff]

theorem rangeIn_pfx (p : GoString) (hp : PfxGood p) (t : List EtcdKv) (o : OpFull) :
    rangeIn (t.map (EtcdKv.pk p)) (o.pfx p) = (rangeIn t o).map (EtcdKv.pk p) := by
  unfold rangeIn
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp, OpFull.pfx, EtcdKv.pk_key]
  exact inRange_pfx p hp o.key o.base.rangeEnd v.key

end pure

end EtcdGrove
end Perennial

/-
**The defragmentation's pure vocabulary** (defrag plan step 2, 2026-12-17; `notes/defrag-proof/plan.md`):
what the non-blocking defragmentation's catch-up (`catchUpDefrag`, `backend.go:969`) needs of the live
data and of the temporary database it copies into. Over bbolt's `Data` (a bucket name to its entries).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.bbolt.Data

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

/-- `m` holds exactly `md`'s entries at or below the key `k` (in `GoStringLt`, `bytes.Compare`'s order):
what the bulk copy (`defragdbAndTrackLastKeys`) leaves of a safe-range bucket whose last copied key is `k`. -/
def bktUpTo (md : bbolt.BktData) (k : GoString) (m : bbolt.BktData) : Prop :=
  ∀ kk, m.lookup kk = if go.GoStringLt k kk then none else md.lookup kk

/-- **The catch-up's precondition** on the live data `D`, the temporary database's committed data `Dt`
and the recorded last keys `lk` (bucket name to its last copied key):
* every bucket name of `D` fits a bbolt key (`CreateBucketIfNotExists`'s bound);
* every bucket with a recorded last key has its bucket in `Dt` (the bulk copy creates it before it records
  the key), so the catch-up's "missing defragmented bucket" error cannot occur;
* every bucket of `Dt` is a bucket of `D` holding some of its entries (the bulk copy read them at an
  earlier commit, and nothing deleted them since: the defragmentation mark);
* a bucket with a recorded last key `k` holds exactly the live entries at or below `k` (nothing at or
  below `k` was added since: every safe-range put appends).
The catch-up then makes `Dt` equal to `D`: it copies the entries above `k` of a bucket with a last key,
and every entry of the others. -/
def catchUpOk (D Dt : bbolt.Data) (lk : GMap GoString GoString) : Prop :=
  (∀ n md, D.lookup n = some md → n.length ≤ bbolt.maxKeySize) ∧
  (∀ n k, lk.lookup n = some k → Dt.lookup n ≠ none) ∧
  ∀ n m, Dt.lookup n = some m → ∃ md, D.lookup n = some md ∧
    (∀ kk v, m.lookup kk = some v → md.lookup kk = some v) ∧
    (∀ k, lk.lookup n = some k → bktUpTo md k m)

/-- **What the bulk copy leaves** (`defragdbAndTrackLastKeys`, `backend.go:871`), of the live data `D` its
read transaction saw: the temporary database's committed data `Dt` holds some of `D`'s buckets, each whole,
and only safe-range ones (the registry's: `key`); a recorded last key `k` of a bucket is one of its keys and
its largest (every key of the copy is at or below it, in `GoStringLt`). -/
def bulkOk (D Dt : bbolt.Data) (lk : GMap GoString GoString) : Prop :=
  (∀ n m, Dt.lookup n = some m → n = go!"key" ∧ D.lookup n = some m) ∧
  (∀ n k, lk.lookup n = some k → ∃ m, Dt.lookup n = some m ∧ m.lookup k ≠ none ∧
    ∀ kk, m.lookup kk ≠ none → ¬ go.GoStringLt k kk)

/-- **The bulk copy's precondition on the live data `D`**: every entry of its safe-range bucket (`key`)
is one `Bucket.Put` accepts (a non-empty key within `MaxKeySize`, key and value within the element bound),
as every entry bbolt committed was. Needed because a `Put` error inside the copy returns with the
temporary writer still holding values lent from the live read transaction, and the deferred
`tx.Rollback()` of the live transaction runs before the temporary writer's (`backend.go:879-898`'s
defer order), so that error path cannot give the read transaction back whole. -/
def bulkFits (D : bbolt.Data) : Prop :=
  ∀ md, D.lookup go!"key" = some md → ∀ k v, md.lookup k = some v →
    k.length ≠ 0 ∧ k.length ≤ bbolt.maxKeySize ∧ k.length + v.length ≤ bbolt.bboltEntryMax

/-- **The blocking copy's precondition on the live data `D`** (`defragdb`, `backend.go:805`): every bucket
name is one `CreateBucketIfNotExists` accepts (non-empty, within `MaxKeySize`) and every entry of every
bucket one `Bucket.Put` accepts, as every bucket and entry bbolt committed is (`bulkFits` for all buckets).
Needed for the reason `bulkFits` is: a `Put` error returns with the temporary writer holding loans of the
live read transaction, whose deferred `Rollback` runs first. -/
def defragFits (D : bbolt.Data) : Prop :=
  ∀ n md, D.lookup n = some md → n.length ≠ 0 ∧ n.length ≤ bbolt.maxKeySize ∧
    ∀ k v, md.lookup k = some v →
      k.length ≠ 0 ∧ k.length ≤ bbolt.maxKeySize ∧ k.length + v.length ≤ bbolt.bboltEntryMax

end backend

end EtcdGrove
end Perennial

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

/-- **The defragmentation mark's facts** (ledger 2026-12-17, "the backend's safe-range delete right and append
premise", and 2026-12-18; landing 2a): what the backend's commit invariant keeps, while the mark is set at the bulk
read's data `D0`, of the committed data `Dc`, on every safe-range bucket (`sb`, the backend's `P.SB`; the registry's
one is `key`, as `bulkOk`), an absent bucket read as empty: every entry of `D0`'s bucket is still in `Dc`'s (no
safe-range delete while the mark is set), and every key of `Dc`'s bucket not in `D0`'s is above every key of
`D0`'s (every safe-range put appends). -/
def markFacts (sb : GoString → Bool) (D0 Dc : bbolt.Data) : Prop :=
  ∀ n, sb n = true →
    (∀ kk v, ((D0.lookup n).getD ∅).lookup kk = some v → ((Dc.lookup n).getD ∅).lookup kk = some v) ∧
    (∀ kk v, ((Dc.lookup n).getD ∅).lookup kk = some v → ((D0.lookup n).getD ∅).lookup kk = none →
      ∀ k, ((D0.lookup n).getD ∅).lookup k ≠ none → go.GoStringLt k kk)

/-- The mark set at the committed data itself (the bulk read's `Begin`). -/
theorem markFacts_refl (sb : GoString → Bool) (D : bbolt.Data) : markFacts sb D D := by
  intro n _
  exact ⟨fun _ _ hv => hv, fun kk v hv hn => by rw [hv] at hn; cases hn⟩

/-- The mark's facts compose: a commit from `Dc` to `Dc'` that keeps `Dc`'s safe-range entries and only adds
keys above them keeps the mark's facts. -/
theorem markFacts_trans {sb : GoString → Bool} {A B C : bbolt.Data}
    (hab : markFacts sb A B) (hbc : markFacts sb B C) : markFacts sb A C := by
  intro n hsb
  obtain ⟨hsubab, habv⟩ := hab n hsb
  obtain ⟨hsubbc, hbcv⟩ := hbc n hsb
  refine ⟨fun kk v hv => hsubbc kk v (hsubab kk v hv), ?_⟩
  intro kk v hv hna k hk
  cases hbk : ((B.lookup n).getD ∅).lookup kk with
  | some w =>
    have hcw := hsubbc kk w hbk
    rw [hv] at hcw
    cases hcw
    exact habv kk v hbk hna k hk
  | none =>
    cases hak : ((A.lookup n).getD ∅).lookup k with
    | none => exact absurd hak hk
    | some u => exact hbcv kk v hv hbk k (by rw [hsubab k u hak]; simp)

/-- **The catch-up's premise from the mark**: the bulk copy's result over the bulk read's data `D0`, with the
mark's facts at the committed data `Dc`, gives the catch-up's premise at `Dc`, `key` being safe-range and still a
bucket of `Dc` (the bucket-name bound, a fact of `Dc` alone, is the caller's). -/
theorem catchUpOk_of_mark {sb : GoString → Bool} {D0 Dc Dt : bbolt.Data} {lk : GMap GoString GoString}
    (hm : markFacts sb D0 Dc) (hb : bulkOk D0 Dt lk) (hkey : sb go!"key" = true)
    (hpres : D0.lookup go!"key" ≠ none → Dc.lookup go!"key" ≠ none)
    (hn : ∀ n md, Dc.lookup n = some md → n.length ≤ bbolt.maxKeySize) :
    catchUpOk Dc Dt lk := by
  refine ⟨hn, ?_, ?_⟩
  · intro n k hk
    obtain ⟨m, hm', _, _⟩ := hb.2 n k hk
    rw [hm']; simp
  · intro n m hDt
    obtain ⟨rfl, hD0⟩ := hb.1 n m hDt
    obtain ⟨hsub, habove⟩ := hm _ hkey
    rw [hD0] at hsub habove
    simp only [Option.getD_some] at hsub habove
    cases hDc : Dc.lookup go!"key" with
    | none => exact absurd hDc (hpres (by rw [hD0]; simp))
    | some mc =>
    rw [hDc] at hsub habove
    simp only [Option.getD_some] at hsub habove
    refine ⟨mc, rfl, hsub, ?_⟩
    intro k hk kk
    obtain ⟨m', hm', hkin, hle⟩ := hb.2 _ k hk
    rw [hDt] at hm'
    cases hm'
    by_cases hlt : go.GoStringLt k kk
    · simp only [hlt, ↓reduceIte]
      cases hv : m.lookup kk with
      | none => rfl
      | some v => exact absurd hlt (hle kk (by rw [hv]; simp))
    · simp only [hlt, ↓reduceIte]
      cases hv : m.lookup kk with
      | some v => exact (hsub kk v hv).symm
      | none =>
        cases hc : mc.lookup kk with
        | none => rfl
        | some w => exact absurd (habove kk w hc hv k hkin) hlt

end backend

end EtcdGrove
end Perennial

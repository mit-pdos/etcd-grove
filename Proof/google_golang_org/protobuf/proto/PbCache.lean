/-
**protobuf-go's size cache, as the protobuf model keeps it** (#37 stage S3; the design: etcd-grove #37,
"S3 design: protobuf-go's size cache", decisions D-A, D-B, D-C). Every message level has a
`sizeCache int32`: the model's `PbModelSize` (protobuf-go's `sizePointer`, `internal/impl/encode.go:
47-132`) stores the level's size plus one into it, atomically (0 past `MaxInt32 - 1`: `cacheStore`);
under `UseCachedSize` a level whose cache is above 0 is not recomputed but read (the cache minus one),
and a nested level's cached size is the length prefix `PbModelAppend` checks the bytes against (a
mismatch fails the marshal: D-C, no error post, ruled out by premises only).

**The cache modes** (`PbCacheMode`), what a spec knows of a level's cache:
- `any`: nothing (D-B: a fractionally shared message that is not frozen; or a frozen one whose caches
  are in an invariant that says nothing of them, as `walpb.Record`'s `recHidden`). A cached size
  of such a level is any value; an uncached one is the size.
- `excl`: the owner holds the cache (its points-to), so it knows each level's value: after an
  uncached `PbModelSize`, `cacheStore` of the size (`cacheStore_fresh`).
- `frozen n`: a frozen message of size `n` whose every cache, once written, is 0 or `n + 1`
  (`cacheFresh`): every write is a recomputation from frozen fields, hence of the same value; the
  mode D-A needs for a default `Marshal`, which reads the nested caches.

**`nestedFresh`**: every nested level's cache is fresh (the premise of a cached marshal of a message
with message fields). At a type without message fields (`walpb.Record`) the list of nested levels is
empty and the premise holds (`nestedFresh_nil`): its cached marshal's bytes never read a cache.

This first version has what `walpb.Record`'s methods use (the mode `any`) and the definitions the
general case is stated in. (It said the modes' ghost state would come with the first type with message
fields; it came first at types without any, as the per-level flag below: `walpb.Record`, raftpb's `Entry`,
`ConfChangeSingle`, `HardState` and `ConfState`, raft's through `pbMsg`'s carrier class `PbLevelCells`,
`Proof/go_etcd_io/raft/v3/PbLevelCells.lean`; the first type with a message field to have it is walpb's
`Snapshot`, 2026-12-03, its carrier holding its conf state's.) The generic, persistent form of `frozen`
reached by sizing (`pbCacheFresh`, `PbCacheFresh.lean`: every level fresh for good once `proto.Size`
has walked it) and the specs over it (`proto.SizePbFresh`, `proto.MarshalAppendCachedPb`, `proto.MarshalCachedPb`) are
design (B), 2026-12-02; theorems since 2026-12-03, `pbCacheFresh` a definition over `PbCodecOk`'s witness. The
first per-level ghost state is `walpb.Record`'s (`recCacheSt`, `walpb/PbRecord.lean`): a monotone flag in the
hidden-field invariant, set to the size by any recomputing `PbModelSize` (uncached, or cached reading 0),
with the frozen fields that fix it.
-/
module

public import Perennial.Proof.ProofPrelude

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- What a spec knows of a message level's size cache (see the file header). -/
inductive PbCacheMode where
  | any
  | excl
  | frozen (n : Nat)

/-- **What a recomputing `PbModelSize` stores** for a level of size `n` (`encode.go:118-130`): the
size plus one, or 0 if that does not fit an `int32`. -/
def cacheStore (n : Nat) : w32 := if n > 2147483646 then W32 0 else W32 ((n + 1 : Nat) : Int)

/-- **A fresh cache** of a level of size `n`: never written (0, or a 0 stored past `MaxInt32 - 1`),
or the size plus one. A cached read of a fresh cache above 0 is the size. -/
def cacheFresh (n : Nat) (sc : w32) : Prop := sc = W32 0 ∨ uint.nat sc = n + 1

/-- What the mode says of a level of size `n` whose cache holds `sc`. -/
def PbCacheMode.holds : PbCacheMode → Nat → w32 → Prop
  | .any, _, _ => True
  | .excl, n, sc => cacheFresh n sc
  | .frozen m, n, sc => m = n ∧ cacheFresh n sc

/-- **Every nested level's cache is fresh** (each level: its size and its cache). -/
def nestedFresh (levels : List (Nat × w32)) : Prop := ∀ p ∈ levels, cacheFresh p.1 p.2

theorem cacheStore_fresh (n : Nat) : cacheFresh n (cacheStore n) := by
  unfold cacheStore cacheFresh
  split
  · left; rfl
  · right; word

/-- A message without message fields has no nested level. -/
theorem nestedFresh_nil : nestedFresh [] := by
  intro p hp; cases hp

/-- Names a size computed by a generated `PbModelSize` (the proofs' `obtain`, before the store). -/
theorem w64_name_lt {a : Int} {N : w64} (_ : a < sint.Z N) : ∃ M : w64, M = N := ⟨N, rfl⟩

theorem w64_name_nlt {a : Int} {N : w64} (_ : ¬ a < sint.Z N) : ∃ M : w64, M = N := ⟨N, rfl⟩

/-- **The value a generated `PbModelSize` stores is `cacheStore` of the size** it computed (`M`, its
`int` sum: 0 past `MaxInt32 - 1`, else `int32(M + 1)`), when that sum is the size. -/
theorem cacheStore_of_sum (M : w64) (n : Nat) (v : w32)
    (hv : v = W32 0 ∧ sint.Z (W64 2147483646) < sint.Z M ∨
      v = W32 (sint.Z (M + W64 1)) ∧ ¬ sint.Z (W64 2147483646) < sint.Z M)
    (hM : sint.Z M = n) : v = cacheStore n := by
  unfold cacheStore
  have e : sint.Z (W64 2147483646) = 2147483646 := by rfl
  rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [hM, e] at h
    have hgt : n > 2147483646 := by omega
    simp only [hgt, ↓reduceIte]
  · rw [e] at h
    have hgt : ¬ n > 2147483646 := by omega
    simp only [hgt, ↓reduceIte]
    have h1 : sint.Z (M + W64 1) = sint.Z M + 1 := by word
    rw [h1, hM]
    push_cast
    rfl

end EtcdGrove
end Perennial

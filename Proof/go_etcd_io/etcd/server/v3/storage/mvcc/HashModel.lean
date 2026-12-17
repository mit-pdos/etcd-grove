/- Lean-first (no Rocq counterpart). DRAFT (defrag-hash phase 2, branch `defrag-proof/2026-12-17`):
vocabulary only, used by no spec or proof yet.

# mvcc's key-value hash as a pure function of the history

The defragmentation and hash-check target (#92, `notes/defrag-proof/plan.md`) needs `HashKV`'s answer
stated: two members' answers at the same revision and compaction revision agree. This module is the
vocabulary of that statement, pure (no Iris).

* `hashWrites c r K filt e`: whether `kvHasher.WriteKeyValue` (`hash.go:60-90`), on a hasher at
  compaction revision `c`, revision `r`, keep set `K` and filter flag `filt` (`exactKeep || len(keep) >
  0`), hashes the bucket entry `e`: its main revision at most `r`; at or below `c` only if `K` holds it
  (when the filter is on); not a tombstone at exactly `c`.
* `kvHashOf c r K filt ents`: the CRC-32C (`hash/crc32`'s Castagnoli table, `crc32c`, proved of the
  translated package: no new trust) of the bucket's name followed by each hashed entry's key and value,
  in the walk's order: what `unsafeHashByRev` returns as `Hash` over a walk of `ents`.
* `hashOfLog L c r`: `store.hashByRev`'s answer as a function of the history `L` (`mvcc.Log`, the
  member's `MvccState.log`, `kvModel γk A` at its applied prefix `A`) and the compaction revision `c`
  (`MvccState.crev`, `crevOf γk A`): its keep set is `Keep(r)`, or `Keep(c)` when that is empty and `c >
  0` (`exactKeep`, etcd-io/etcd#22515, the fork's `319645612`), over the canonical, uncompacted entries
  `logEnts L 0 L.length`.
* `compactHashOf L prev r`: the hash `scheduleCompaction(r, prev)` stores (the fork's `3677461a6`), over
  the bucket as its pass walks it: the history's entries but those the compaction at `prev` deleted (`cutEntsAt L prev`: the
  previous compaction finished, which `compact` checks before it stores, `prevCompactionCompleted`).

The laws (`abbrev … .law : Prop`, stated, not proved; each a phase-3 obligation, pure):

* `hashCut.law`: the hash does not depend on how far a compaction at `c` has gone (any `entsCutAt L c`
  cut hashes as the canonical entries). This is what makes a member's answer a function of `(L, c)`.
* `hashPrefix.law`: the hash at `r` depends only on the history up to `r` (a longer history, the same
  answer): two members at different applied prefixes agree at a revision both have.
* `storedFresh.law`: a stored compaction hash equals the fresh hash at the same `(r, prev)` (a member
  that has not applied the compaction at `r` computes `hashOfLog L prev r`). False before the fork's
  `3677461a6` (`issues/etcd-hashkv-stored-compaction-hash-differs.md`); now a corollary of `hashCut.law`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CutDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvCompact
public import Spec.hash.crc32.Model

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Classical

/-- **The hasher writes the entry `e`** (`kvHasher.WriteKeyValue`, `hash.go:60-90`, at compaction
revision `c`, revision `r`, keep set `K`, filter `filt = exactKeep || len(keep) > 0`): `e`'s revision is
below `Revision{Main: r + 1}`; one with a main at or below `c` only if `K` holds it, when the filter is
on; not a tombstone at exactly `c`. -/
def hashWrites (c r : Int) (K : Rev → Prop) (filt : Bool) (e : KvEnt) : Prop :=
  sint.Z e.rev.main ≤ r ∧ (sint.Z e.rev.main ≤ c → filt = true → K e.rev) ∧
    ¬ (sint.Z e.rev.main = c ∧ e.tomb = true)

/-- **The bytes the hasher digests** over a walk of `ents`: the `Key` bucket's name, then each
written entry's key and value, in the walk's order. -/
def hashInput (c r : Int) (K : Rev → Prop) (filt : Bool) (ents : List KvEnt) : List w8 :=
  mvcc.keyName ++ ((ents.filter (fun e => decide (hashWrites c r K filt e))).map
    (fun e => e.pair.1 ++ e.pair.2)).flatten

/-- **The hash of a walk of `ents`** (`unsafeHashByRev`'s `Hash`; `crc32.New(MakeTable(Castagnoli))`
starts at `0`, `Sum32` returns the running CRC). -/
def kvHashOf (c r : Int) (K : Rev → Prop) (filt : Bool) (ents : List KvEnt) : w32 :=
  _root_.Perennial.hash.crc32.crc32c 0#32 (hashInput c r K filt ents)

/-- `treeIndex.Keep(rev)` of the history `L` (`keepOfIs`'s set), as a predicate. -/
def keepOf (L : Log) (rev : Int) (x : Rev) : Prop :=
  ∃ k, kiKeep (W64 rev) (kiOfKey (evsOf L) k) = some x

/-- **`store.hashByRev`'s keep set** at compaction revision `c` and revision `r`
(`kvstore.go:186-197`): `Keep(r)`, or `Keep(c)` when `Keep(r)` is empty and `c > 0`. -/
def hashKeep (L : Log) (c r : Int) : Rev → Prop :=
  fun x => if (∃ y, keepOf L r y) then keepOf L r x else keepOf L c x

/-- **`store.hashByRev`'s filter flag** (`exactKeep || len(keep) > 0`). -/
def hashFilt (L : Log) (c r : Int) : Bool :=
  decide (∃ y, keepOf L r y) || decide (0 < c)

/-- **A member's hash at revision `r`** of the history `L` at compaction revision `c`, over the
canonical entries (no compaction applied to the bucket). -/
def hashOfLog (L : Log) (c r : Int) : w32 :=
  kvHashOf c r (hashKeep L c r) (hashFilt L c r) (logEnts L 0 L.length)

/-- The bucket's entries once the compaction at `c` finished: the history's, but those it deletes
(`KeyDel`). -/
def cutEntsAt (L : Log) (c : Int) : List KvEnt :=
  (logEnts L 0 L.length).filter (fun e => decide (¬ KeyDel L c (revBytes e.rev e.tomb)))

/-- **The hash `scheduleCompaction(r, prev)` stores** (`kvstore_compaction.go`, the fork's `3677461a6`):
`hashByRev`'s keep set and filter at `(r, prev)` (`Keep(r)` taken before the index is compacted, or
`Keep(prev)` with `exactKeep` when it is empty), over the bucket with the compaction at `prev` finished.
(Until `3677461a6` the keep set was `Compact(r)`'s, `keepAt L r`, which made `storedFresh.law` false:
`issues/etcd-hashkv-stored-compaction-hash-differs.md`.) -/
def compactHashOf (L : Log) (prev r : Int) : w32 :=
  kvHashOf prev r (hashKeep L prev r) (hashFilt L prev r) (cutEntsAt L prev)

/-! ## The laws (phase 3; stated, not proved) -/

/-- **The hash does not see the compaction's progress**: every cut a compaction at `c` can leave
(`entsCutAt`) hashes, at any revision `r` from `c` to the history's last, as the canonical entries. -/
abbrev hashCut.law : Prop :=
  ∀ (L : Log) (c r : Int) (ents : List KvEnt), LogWf L → -1 ≤ c → c ≤ r → r < L.length →
    entsCutAt L c ents →
    kvHashOf c r (hashKeep L c r) (hashFilt L c r) ents = hashOfLog L c r

/-- **The hash at `r` depends on the history up to `r`**: a longer history (more revisions applied
later) gives the same hash at `r`. -/
abbrev hashPrefix.law : Prop :=
  ∀ (L L' : Log) (c r : Int), LogWf (L ++ L') → c ≤ r → r < L.length →
    hashOfLog (L ++ L') c r = hashOfLog L c r

/-- **A stored compaction hash is the fresh one**: the hash `scheduleCompaction(r, prev)` stores equals
the hash a member computes at revision `r` with compaction revision `prev` (`HashByRev` answers with the
first where it has it, with the second elsewhere). At the fork's `3677461a6` both hash with the same keep
set, so this is `hashCut.law` at the finished cut (`cutEntsAt L prev` is an `entsCutAt L prev` cut);
false before it (`issues/etcd-hashkv-stored-compaction-hash-differs.md`). -/
abbrev storedFresh.law : Prop :=
  ∀ (L : Log) (prev r : Int), LogWf L → -1 ≤ prev → prev < r → r < L.length →
    compactHashOf L prev r = hashOfLog L prev r

end mvcc
end EtcdGrove
end Perennial

end

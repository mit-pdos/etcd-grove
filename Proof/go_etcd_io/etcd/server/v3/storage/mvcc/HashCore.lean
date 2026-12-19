/- The canonical hash depends only on the log and revisions. These definitions
sit below the store invariant so that a cache entry can reference the hash. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CutDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogLemmas
public import Spec.hash.crc32.Model

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.mvcc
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
def keepRevAt (L : Log) (rev : Int) (x : Rev) : Prop :=
  ∃ k, kiKeep (W64 rev) (kiOfKey (evsOf L) k) = some x

/-- **`store.hashByRev`'s keep set** at compaction revision `c` and revision `r`
(`kvstore.go:186-197`): `Keep(r)`, or `Keep(c)` when `Keep(r)` is empty and `c > 0`. -/
def hashKeep (L : Log) (c r : Int) : Rev → Prop :=
  fun x => if (∃ y, keepRevAt L r y) then keepRevAt L r x else keepRevAt L c x

/-- **`store.hashByRev`'s filter flag** (`exactKeep || len(keep) > 0`). -/
def hashFilt (L : Log) (c r : Int) : Bool :=
  decide (∃ y, keepRevAt L r y) || decide (0 < c)

/-- **A member's hash at revision `r`** of the history `L` at compaction revision `c`, over the
canonical entries (no compaction applied to the bucket). -/
def hashOfLog (L : Log) (c r : Int) : w32 :=
  kvHashOf c r (hashKeep L c r) (hashFilt L c r) (logEnts L 0 L.length)

end Perennial.EtcdGrove.mvcc

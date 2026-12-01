/-
Lean-first (no Rocq counterpart).

# A split `Ready`'s images, pure (2026-11-29, #66; `examples/raft/kvraft/split.go`)

What `saveReady` returns, as contents of the replica's file (`StorFile`), on the image `M` the `Ready`
starts from:

* `imgHoldsAt M i t`: `holds(m, i, t)`, the image's log holds an entry at `i` (past its start) at term `t`;
* `SnapSplitP M sv`, `EntsSplitP M es`: `snapSplit`, `entsSplit`;
* `saveAfter M so ch h k es`: the image after the `Ready` (its snapshot `so`, its hard state `h` if `ch`,
  its entries `es` from index `k`);
* `splitPre M so ch h k es cs`: `splitImages`'s writes 1 to 3, with the hard state before the `Ready`
  (`M.hs`): the snapshot alone, the entry chunks cut at `cs` (`ChunkCuts`), all the entries;
* `ReadyImgs`: the list `saveReady` returns, for some cuts `cs` (2026-12-01, #66 T3a: for every `Ready`).
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.RunImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- `holds(m, i, term)`: the image's log holds an entry at index `i`, past its start, at term `t`. -/
def imgHoldsAt (M : StorFile) (i t : w64) : Prop :=
  uint.nat M.prev < uint.nat i ∧ uint.nat i - uint.nat M.prev ≤ M.ents.length ∧
  (M.ents[uint.nat i - uint.nat M.prev - 1]?).map (·.Term') = some t

instance (M : StorFile) (i t : w64) : Decidable (imgHoldsAt M i t) := by
  unfold imgHoldsAt; infer_instance

/-- `snapSplit(m, snap)`: the log starts below the snapshot's index and does not hold its entry. -/
def SnapSplitP (M : StorFile) (sv : SnapshotM) : Prop :=
  uint.nat M.prev < uint.nat sv.Metadata'.Index' ∧
  ¬ imgHoldsAt M sv.Metadata'.Index' sv.Metadata'.Term'

instance (M : StorFile) (sv : SnapshotM) : Decidable (SnapSplitP M sv) := by
  unfold SnapSplitP; infer_instance

/-- `entsSplit(m, ents)`: there are entries, the first past the log's start and not held there. -/
def EntsSplitP (M : StorFile) (es : List EntryM) : Prop :=
  match es with
  | [] => False
  | e0 :: _ => uint.nat M.prev < uint.nat e0.Index' ∧ ¬ imgHoldsAt M e0.Index' e0.Term'

instance (M : StorFile) (es : List EntryM) : Decidable (EntsSplitP M es) :=
  match es with
  | [] => isFalse id
  | e0 :: _ => (inferInstance : Decidable (uint.nat M.prev < uint.nat e0.Index' ∧
      ¬ imgHoldsAt M e0.Index' e0.Term'))

/-- The cut points of the entry chunks: increasing, each past `0` and below the number of entries. -/
def ChunkCuts (n : Nat) (cs : List Nat) : Prop :=
  cs.Pairwise (· < ·) ∧ ∀ c ∈ cs, 1 ≤ c ∧ c < n

/-- The image with the `Ready`'s snapshot (if any) applied. -/
def snapImg (M : StorFile) : Option SnapshotM → StorFile
  | some sv => imgApplySnapshot M sv
  | none => M

/-- **The image after the `Ready`**: its snapshot, its hard state `h` if it changed (`ch`), its entries
`es` (from index `k`). -/
def saveAfter (M : StorFile) (so : Option SnapshotM) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) : StorFile :=
  imgAppend (if ch then imgSetHardState (snapImg M so) h else snapImg M so) k es

/-- Whether write 1 (the snapshot alone) is taken. -/
def snapSplitB (M : StorFile) : Option SnapshotM → Bool
  | some sv => decide (SnapSplitP M sv)
  | none => false

/-- The image the chunks cut: the snapshot alone if written, else `M`. -/
def chunkBase (M : StorFile) (so : Option SnapshotM) : StorFile :=
  if snapSplitB M so then snapImg M so else M

/-- Whether the chunks (write 2) are taken. -/
def chunksB (M : StorFile) (so : Option SnapshotM) (es : List EntryM) : Bool :=
  (so.isNone || snapSplitB M so) && decide (EntsSplitP M es)

/-- Whether write 3 (all the entries, the hard state before) is taken: the hard state changes, and the
snapshot is written apart (write 1), or, without a snapshot, `entsSplit` holds. (2026-12-01, #66 T3a:
until then whenever the `Ready` has a snapshot or entries.) -/
def write3B (M : StorFile) (so : Option SnapshotM) (ch : Bool) (es : List EntryM) : Bool :=
  ch && (snapSplitB M so || (so.isNone && decide (EntsSplitP M es)))

/-- **`splitImages`'s writes 1 to 3** (see the file header), on the image `M` before the `Ready` and
`A` after it, the cuts `cs`. -/
def splitPre (M : StorFile) (so : Option SnapshotM) (ch : Bool) (A : StorFile) (k : Nat)
    (es : List EntryM) (cs : List Nat) : List StorFile :=
  (if snapSplitB M so then [snapImg M so] else []) ++
  (if chunksB M so es then cs.map (fun c => imgAppend (chunkBase M so) k (es.take c)) else []) ++
  (if write3B M so ch es then [imgSetHardState A M.hs] else [])

/-- **What `saveReady` returns** (as contents): nothing if not written; otherwise `splitPre`'s, then
the image after the `Ready`. (2026-12-01, #66 T3a: every `Ready` split; until then `splitPre`'s only if
`splitAllowed`.) -/
def ReadyImgs (M : StorFile) (so : Option SnapshotM) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) (write : Bool) (Is : List StorFile) : Prop :=
  if write then ∃ cs, ChunkCuts es.length cs ∧
    Is = splitPre M so ch (saveAfter M so ch h k es) k es cs ++ [saveAfter M so ch h k es]
  else Is = []

end pure

end kvraft
end EtcdGrove
end Perennial

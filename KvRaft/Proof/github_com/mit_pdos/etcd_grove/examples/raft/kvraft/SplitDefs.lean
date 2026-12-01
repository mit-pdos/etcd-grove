/-
Lean-first (no Rocq counterpart).

# A `Ready`'s images, pure (2026-11-29, #66; `examples/raft/kvraft/split.go`)

What `saveReady` returns, as contents of the replica's file (`StorFile`), on the image `M` the `Ready`
starts from (2026-12-01, #66 T3: the sequential driver, every `Ready` written the same way, no
condition):

* `saveAfter M so ch h k es`: the image after the `Ready` (its snapshot `so`, its hard state `h` if `ch`,
  its entries `es` from index `k`);
* `splitPre M so k es`: `splitImages`'s writes, with the hard state before the `Ready` (`M.hs`): the
  snapshot alone (if any), then one image per entry (`entImgs`), the `i`-th with the first `i` entries;
* `ReadyImgs`: the list `saveReady` returns (`splitPre`'s, then `saveAfter`).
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

/-- The image with the `Ready`'s snapshot (if any) applied. -/
def snapImg (M : StorFile) : Option SnapshotM → StorFile
  | some sv => imgApplySnapshot M sv
  | none => M

/-- **The image after the `Ready`**: its snapshot, its hard state `h` if it changed (`ch`), its entries
`es` (from index `k`). -/
def saveAfter (M : StorFile) (so : Option SnapshotM) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) : StorFile :=
  imgAppend (if ch then imgSetHardState (snapImg M so) h else snapImg M so) k es

/-- **The entries' images** (write 2): on the image `B`, for each entry in order, the image with the
entries up to it appended (from index `k`). -/
def entImgs (B : StorFile) (k : Nat) (es : List EntryM) : List StorFile :=
  (List.range es.length).map (fun i => imgAppend B k (es.take (i + 1)))

/-- **`splitImages`'s writes 1 and 2** (see the file header), on the image `M` before the `Ready`, each
with its hard state: the snapshot alone (if the `Ready` has one), then the entries' images on it. -/
def splitPre (M : StorFile) (so : Option SnapshotM) (k : Nat) (es : List EntryM) : List StorFile :=
  (if so.isSome then [snapImg M so] else []) ++ entImgs (snapImg M so) k es

/-- **What `saveReady` returns** (as contents): nothing if not written; otherwise `splitPre`'s, then
the image after the `Ready`. -/
def ReadyImgs (M : StorFile) (so : Option SnapshotM) (ch : Bool) (h : HardStateM) (k : Nat)
    (es : List EntryM) (write : Bool) (Is : List StorFile) : Prop :=
  if write then Is = splitPre M so k es ++ [saveAfter M so ch h k es]
  else Is = []

end pure

end kvraft
end EtcdGrove
end Perennial

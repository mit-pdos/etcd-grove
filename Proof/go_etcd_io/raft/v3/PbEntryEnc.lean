/-
**The encoder side of `raftpb.Entry`'s generated methods** (#37 stage S3d, `PbModelSize`,
`PbModelAppend`, `PbModelMergeFrom`, `PbModelClone`): the vocabulary of their specs beyond the
decoder's (`PbEntryDec.lean`), as `walpb.Record`'s (`PbRecordDec.lean`'s `recMergeC`).

- `entMergeC c src`: protobuf-go's `mergePointer` of an entry holding `src` into one holding `c` (each
  field set in `src` overwrites, `Data` a fresh non-nil copy, `src`'s unknown fields appended);
  `entMergeC_empty`: merged into the empty entry (a clone), it is `src`.
- `entryEncC_unfold`: `entryEncC` (`PbEntryTypeCore.lean`, `Wire.encode` of `entryRecs`) as the
  generated `PbModelAppend` writes it, field by field.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

/-- **An entry holding `src` merged into one holding `c`** (see the file header). -/
def entMergeC [GooseExts] (c src : EntryC) : EntryC :=
  ⟨src.term.or c.term, src.index.or c.index, src.type.or c.type, src.data.or c.data, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `Entry{}`) holds exactly `src`. -/
theorem entMergeC_empty [GooseExts] (src : EntryC) : entMergeC entEmpty src = src := by
  rcases src with ⟨t, i, y, d, u⟩
  simp [entMergeC, entEmpty, Option.or_none]

/-- **`entryEncC` field by field**: `Type`, `Term`, `Index`, `Data`, each iff present, then the unknown
fields. -/
theorem entryEncC_unfold [GooseExts] (c : EntryC) :
    entryEncC c =
      (match c.type with | none => [] | some t => Wire.tag 1 0 ++ varintEnc (enumVarint t)) ++
      (match c.term with | none => [] | some v => Wire.tag 2 0 ++ varintEnc v.toNat) ++
      (match c.index with | none => [] | some v => Wire.tag 3 0 ++ varintEnc v.toNat) ++
      (match c.data with
        | none => [] | some d => Wire.tag 4 2 ++ (varintEnc d.length ++ d)) ++ c.uf := by
  rcases c with ⟨term, index, type, data, uf⟩
  cases type <;> cases term <;> cases index <;> cases data <;>
    simp [entryEncC, entryEncRaw, entryRecs, Wire.encode, Wire.encFields, Wire.optF, Wire.record,
      Wire.FVal.wt, Wire.FVal.payload]

end EtcdGrove
end Perennial

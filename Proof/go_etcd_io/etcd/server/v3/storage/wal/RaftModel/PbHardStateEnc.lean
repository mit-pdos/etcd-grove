/-
**The encoder side of `raftpb.HardState`'s generated methods** (#37 stage S3d, `PbModelMergeFrom`,
`PbModelClone`): the vocabulary of their specs beyond the decoder's (`PbHardStateDec.lean`), as
`raftpb.Entry`'s (`Proof/go_etcd_io/raft/v3/PbEntryEnc.lean`).

- `hsMergeC c src`: protobuf-go's `mergePointer` of a hard state holding `src` into one holding `c`
  (each field set in `src` overwrites, `src`'s unknown fields appended); `hsMergeC_empty`: merged into
  the empty hard state (a clone), it is `src`.
- `hsFresh l c`: the hard state's size cache fresh for good (`pbFresh`, the flag of raft's `pbMsg` set to
  `hsSize c`; `HardState`'s carrier, `PbLevelCells.lean`, since 2026-12-03), left by the uncached
  `PbModelSize`: `pbHsC`'s `PbCodecOk` witness (`PbHardStateCodecOk.lean`); `hsRoC_cells`, a frozen hard
  state's cells are its carrier at its size (`hsSize_eq_R`: `hsSize` is the carrier's `hsSizeR`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

/-- **A hard state holding `src` merged into one holding `c`** (see the file header). -/
def hsMergeC (c src : WalHsC) : WalHsC :=
  ⟨src.term.or c.term, src.vote.or c.vote, src.commit.or c.commit, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `HardState{}`) holds exactly `src`. -/
theorem hsMergeC_empty (src : WalHsC) : hsMergeC hsEmpty src = src := by
  rcases src with ⟨t, v, k, u⟩
  simp [hsMergeC, hsEmpty, Option.or_none]

/-- **`hsSize` field by field**: the carrier's size (`hsSizeR`, `PbLevelCells.lean`). -/
theorem hsSize_eq_R [GooseExts] (c : WalHsC) : hsSize c = hsSizeR c.term c.vote c.commit c.uf := by
  have h1 : ∀ n, n < 128 → (varintEnc n).length = 1 := fun n h => by simp [Wire.varintEnc_lt128 h]
  rcases c with ⟨_ | t, _ | v, _ | k, u⟩ <;>
    simp only [hsSize, hsEnc, hsSizeR, WalEnc.optVarintField, optVarintSize, varintSize, Option.map,
      List.length_append, List.length_nil, h1 (1 * 8) (by decide), h1 (2 * 8) (by decide),
      h1 (3 * 8) (by decide)]

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-- **A hard state's size cache is fresh, for good** (`pbHsC`'s `PbCodecOk` witness, persistent): its
flag set to the hard state's size (`pbFresh`). Left by an uncached `PbModelSize` of the frozen hard
state. -/
def hsFresh (l : Loc) (c : WalHsC) : IProp GF := pbFresh raftpb.HardState l c.uf (hsSize c)

instance hsFresh_persistent (l : Loc) (c : WalHsC) : Persistent (hsFresh (GF := GF) l c) := by
  unfold hsFresh; infer_instance

/-- A frozen hard state's visible fields are its carrier at its size. -/
theorem hsRoC_cells (l : Loc) (c : WalHsC) :
    hsRoC (GF := GF) l c ⊢ pbCells raftpb.HardState l c.uf (hsSize c) := by
  rw [pbCells_hardState]
  unfold hsRoC hsCells
  iintro ⟨⟨%pt, %pv, %pc, -, #HT, #HTc, #HV, #HVc, #HC, #HCc⟩, -⟩
  iexists c.term, c.vote, c.commit
  isplitl
  · unfold hsFieldCells
    iexists pt, pv, pc
    iframe #
  · ipureintro; exact (hsSize_eq_R c).symm

end fresh

end EtcdGrove
end Perennial

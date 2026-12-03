/-
**The encoder side of `raftpb.HardState`'s generated methods** (#37 stage S3d, `PbModelMergeFrom`,
`PbModelClone`): the vocabulary of their specs beyond the decoder's (`PbHardStateDec.lean`), as
`raftpb.Entry`'s (`Proof/go_etcd_io/raft/v3/PbEntryEnc.lean`).

- `hsMergeC c src`: protobuf-go's `mergePointer` of a hard state holding `src` into one holding `c`
  (each field set in `src` overwrites, `src`'s unknown fields appended); `hsMergeC_empty`: merged into
  the empty hard state (a clone), it is `src`.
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

end EtcdGrove
end Perennial

-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/PbContentCore.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The declarations `pbMsg_uf_entry`, `entRoC`, `entRoC_persistent` of
`Proof/go_etcd_io/raft/v3/PbContent.lean`, split from it so that the WAL
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/`) imports them without the rest (until 2026-11-15 an
extract of `etc/gen-part-copies.py` for the part `LinuxFs/`; notes/wal-lean-integration.md). The
source imports this module. (`EntryC`, `EntryC.model`, `optVarintSize`, `entrySize`, `optCell`, `bytesC`
and their instances moved further down, to `PbLevelCells.lean`, on 2026-12-03: `pbMsg`'s size-cache
carrier is written over them.)
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.PbModel
public import Proof.google_golang_org.protobuf.proto.UfWire
public import KvRaft.Proof.go_etcd_io.raft.v3.InvPbCore
public import KvRaft.Proof.go_etcd_io.raft.v3.PbLevelCells

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section extract
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An entry's unknown fields are valid at `Entry`'s schema (`pbMsg`'s, `[v6a]` 3). -/
theorem pbMsg_uf_entry (l : Loc) (uf : List w8) :
    pbMsg (GF := GF) raftpb.Entry l uf ⊢ ⌜ufWire entrySchema uf⌝ := by
  have h := pbMsg_ufWire (GF := GF) raftpb.Entry l uf
  rwa [show PbGoType.goTy raftpb.Entry = raftpb.Entry.ty from rfl, pbSchemaOf_entry] at h

/-- **A frozen `*Entry` holding exactly `c`** (see the file header). -/
def entRoC (l : Loc) (c : EntryC) : IProp GF :=
  iprop(∃ (pt pi pty : Loc) (ds : GoSlice),
    ⌜l ≠ null⌝ ∗
    l.[raftpb.Entry, go!"Term"] ↦□ pt ∗ optCell pt c.term ∗
    l.[raftpb.Entry, go!"Index"] ↦□ pi ∗ optCell pi c.index ∗
    l.[raftpb.Entry, go!"Type"] ↦□ pty ∗ optCell pty c.type ∗
    l.[raftpb.Entry, go!"Data"] ↦□ ds ∗ bytesC ds c.data ∗
    pbMsg raftpb.Entry l c.uf)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance entRoC_persistent (l : Loc) (c : EntryC) : Persistent (entRoC (GF := GF) l c) := by
  unfold entRoC; infer_instance

end extract

end EtcdGrove
end Perennial

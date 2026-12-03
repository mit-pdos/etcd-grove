/-
**`PbCodecOk` at `raftpb.Entry`, closed** (#37 S3d, 2026-12-03): `pbEntryC_codecOk`
(`PbEntryCodecOk.lean`) applied to the linked proofs of `raftpb.Entry`'s generated methods (raft's
`Link.lean`): the contract the generic `proto` specs take holds at `raftpb.Entry`
(`#print axioms pbEntryC_codecOk_linked`: Lean's only; until #37 S5 the axiom `pbRegistryOk` claimed it). A
linking module (it imports `Link`): raft's `limitSize`, `entsSize`, `raft.appendEntry` take it from raft's
`Link` (inline); rafthttp's msgAppV2 codec, `RnNewStorageLinked` and the WAL tester's `Adequacy` from here.
-/
module

public import Proof.go_etcd_io.raft.v3.Link
public import Proof.go_etcd_io.raft.v3.PbEntryCodecOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **`raftpb.Entry`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbEntryC_codecOk_linked : PbCodecOk (pbEntryC (GF := GF)) :=
  pbEntryC_codecOk
    raftpb.Entry.wp_PbModelSize
    raftpb.Entry.wp_PbModelAppend
    raftpb.Entry.wp_PbModelIsInit
    raftpb.Entry.wp_PbModelIsNil
    raftpb.Entry.wp_PbModelUnmarshal
    raftpb.Entry.wp_PbModelClone

end linked

-- the axioms of the check: Lean's only
#print axioms pbEntryC_codecOk_linked

end EtcdGrove
end Perennial

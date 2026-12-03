/-
**`PbCodecOk` at `raftpb.Entry`, closed** (#37 S3d, 2026-12-03): `pbEntryC_codecOk`
(`PbEntryCodecOk.lean`) applied to the linked proofs of `raftpb.Entry`'s generated methods (raft's
`Link.lean`): the contract `pbRegistryOk` claims of every registered type holds at `raftpb.Entry`
without that axiom (`#print axioms pbEntryC_codecOk_linked` lists no `pbRegistryOk`). A linking module
(it imports `Link`); nothing imports it.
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

-- the axioms of the check: no `pbRegistryOk`
#print axioms pbEntryC_codecOk_linked

end EtcdGrove
end Perennial

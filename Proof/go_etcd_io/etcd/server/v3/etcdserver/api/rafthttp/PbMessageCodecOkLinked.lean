/-
**`PbCodecOk` at `raftpb.Message`, closed but for the decoder** (#37 S5, 2026-12-03): `pbMessageC_codecOk_of`
(`PbMessageCodecOk.lean`) applied to the linked proofs of `raftpb.Message`'s generated methods (raft's
`Link.lean`): given the decoder's conjunct `pbMessageC_unmarshalOk` (not proved yet), the contract `pbRegistryOk`
claims at `raftpb.Message` holds without that axiom (`#print axioms` lists no `pbRegistryOk`). A linking module (it
imports `Link`); nothing imports it.
-/
module

public import Proof.go_etcd_io.raft.v3.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.PbMessageCodecOk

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

/-- **`raftpb.Message`'s generated methods meet `PbCodecOk`, given the decoder's conjunct**, over their linked
proofs. -/
theorem pbMessageC_codecOk_of_linked (hU : pbMessageC_unmarshalOk (GF := GF)) :
    PbCodecOk (pbMessageC (GF := GF)) :=
  pbMessageC_codecOk_of
    raftpb.Message.wp_PbModelSize
    raftpb.Message.wp_PbModelAppend
    raftpb.Message.wp_PbModelIsInit
    raftpb.Message.wp_PbModelIsNil
    raftpb.Message.wp_PbModelClone
    hU

end linked

-- the axioms of the check: no `pbRegistryOk`
#print axioms pbMessageC_codecOk_of_linked

end EtcdGrove
end Perennial

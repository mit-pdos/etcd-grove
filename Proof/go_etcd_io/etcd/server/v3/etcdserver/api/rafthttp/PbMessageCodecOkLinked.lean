/-
**`PbCodecOk` at `raftpb.Message`, closed** (#37 S5, 2026-12-03): `pbMessageC_codecOk` (`PbMessageCodecOk.lean`)
applied to the linked proofs of `raftpb.Message`'s generated methods (raft's `Link.lean`): the contract
the generic `proto` specs take holds at `raftpb.Message` (`pbMessageC_codecOk_linked`; `#print axioms` lists Lean's
three only; until #37 S5 the axiom `pbRegistryOk` claimed it); `pbMessageC_codecOk_of_linked` is the same with
the decoder's conjunct as a hypothesis
(the step before it, kept). A linking module (it imports `Link`): the server's
`Link`, rafthttp's initializer, the Antithesis `Link` and RaftTla's trace check (its generated copy) pass it.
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

/-- **`raftpb.Message`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMessageC_codecOk_linked : PbCodecOk (pbMessageC (GF := GF)) :=
  pbMessageC_codecOk
    raftpb.Message.wp_PbModelSize
    raftpb.Message.wp_PbModelAppend
    raftpb.Message.wp_PbModelIsInit
    raftpb.Message.wp_PbModelIsNil
    raftpb.Message.wp_PbModelUnmarshal
    raftpb.Message.wp_PbModelClone

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMessageC_codecOk_of_linked
#print axioms pbMessageC_codecOk_linked

end EtcdGrove
end Perennial

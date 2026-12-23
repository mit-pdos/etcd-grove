/- Closed Raft results used when constructing the first WAL offline.
Keep the linked codec and generated method proofs private. -/
module

public import Proof.go_etcd_io.raft.v3.PbEntryTypeCore
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Spec.go_etcd_io.raft.v3.raftpb.EntryType__Enum
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeType__Enum
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetTerm
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__GetCommit
import Proof.go_etcd_io.raft.v3.PbEntryCodecOkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.RaftLink
open Iris Iris.BI go_etcd_io.raft.v3

section linksLC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem entryTypeEnum : raftpb.EntryType.Enum.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.raftpb.EntryType.wp_Enum

theorem confChangeTypeEnum : raftpb.ConfChangeType.Enum.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.raftpb.ConfChangeType.wp_Enum

theorem hardGetCommit : raftpb.HardState.GetCommit.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.raftpb.HardState.wp_GetCommit

theorem hardGetTerm : raftpb.HardState.GetTerm.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.raftpb.HardState.wp_GetTerm

theorem entryCodec : PbCodecOk (pbEntryC (GF := GF)) := pbEntryC_codecOk_linked

end linksLC
end Perennial.EtcdGrove.RaftLink

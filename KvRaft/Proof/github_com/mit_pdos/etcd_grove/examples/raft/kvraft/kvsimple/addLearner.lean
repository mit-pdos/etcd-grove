/- Lean-first (no Rocq counterpart).
`addLearner`'s proof (kvsimple.go; its spec's file). Not yet proved.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.addLearner
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.ConfChangeType__Enum

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Net kvraft go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

theorem addLearner.wp_proof (wp_TypeEnum : raftpb.ConfChangeType.Enum.spec (GF := GF) (hG := hG)) :
    addLearner.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  intro id
  wp_start as -
  iapply wp_fupd
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_TypeEnum (W32 3) $$ [$Hpb] as %pty Hpty
  try wp_auto
  imod cellRO_alloc _ _ $$ Hpty with #cty
  imod cellRO_alloc _ _ $$ «$v1» with #cnd
  imod ccsRO_of_struct «$r0_ptr»
    { state' := zeroValDef, Type' := pty, NodeId' := «$v1_ptr», unknownFields' := slice.nil,
      sizeCache' := 0 } ⟨W32 3, id⟩ ⊤ rfl $$ [«$r0»] with #Hq
  · dsimp only
    iframe
    iframe cty cnd
  imodintro
  iapply HΦ
  iexact Hq

end proof

end raft_kvsimple
end EtcdGrove
end Perennial

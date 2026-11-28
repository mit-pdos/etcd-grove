/-
**The asynchronous storage writes' local messages** (pr-nocrash etcd#22223, 2026-11-28): the models of the
messages a `RawNode` with `AsyncStorageWrites` hands to its local append and apply threads
(`rawnode.go`'s `newStorageAppendMsg`, `newStorageApplyMsg`). The first step of raft's asynchronous mode,
which the proof does not otherwise cover (`InvRawnode`'s scope: synchronous storage writes). Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.InvRawnode

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

section defs
variable [GooseExts]

/-- `pb.MsgStorageApply` (`raftpb`'s enum, `21`). -/
def MsgStorageApply : w32 := W32 21

/-- **The message to the local apply thread** of node `id` (`newStorageApplyMsg`): `MsgStorageApply`
from `id` to `LocalApplyThread`, at term `0` (committed entries apply under no term). -/
def applyMsgM (id : w64) : MessageM :=
  MessageM.mk MsgStorageApply LocalApplyThread id (W64 0) (W64 0) (W64 0) (W64 0) (W64 0) false
    (W64 0)

end defs

end EtcdGrove
end Perennial

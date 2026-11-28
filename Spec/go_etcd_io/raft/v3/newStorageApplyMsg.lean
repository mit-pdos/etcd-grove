/-
`newStorageApplyMsg(r, rd)` (`rawnode.go`), Lean-first (pr-nocrash etcd#22223, 2026-11-28): the asynchronous
storage writes' message to the local apply thread. Its vocabulary: `AsyncMsgs.lean`.
-/
module

public import Proof.go_etcd_io.raft.v3.AsyncMsgs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `newStorageApplyMsg(r, rd)` builds a fresh `&pb.Message{Type: MsgStorageApply, To:
new(LocalApplyThread), From: new(r.id), Term: new(uint64(0)), Entries: rd.CommittedEntries, Responses:
[]*pb.Message{newStorageApplyRespMsg(r, ents)}}`: the message `applyMsgM id` carrying the committed
entries `ce` (the slice itself, shared, read-only) and one response, the acknowledgement
`applyAckM id` over the same entries (`newStorageApplyRespMsg`'s, read-only). -/
abbrev newStorageApplyMsg.spec : Prop :=
  ∀ (r : Loc) (id : w64) (rd : Ready) (ce : List EntryM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      r.[raft, go!"id"] ↦□ id ∗ entsRO rd.CommittedEntries' ce }}
    (App (App (Val #(functions newStorageApplyMsg [])) (Val #r)) (Val #rd))
  {{ (ml rl : Loc), RET #ml;
      msgOwn ml (DFrac.own 1) ⟨applyMsgM id, ce, none, [], [rl]⟩ ∗
      msgIn rl DFrac.discard ⟨applyAckM id, ce, none, [], []⟩ }}

end spec

end EtcdGrove
end Perennial

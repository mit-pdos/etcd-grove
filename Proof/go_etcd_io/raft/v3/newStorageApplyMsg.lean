/-
Proof of `Spec/go_etcd_io/raft/v3/newStorageApplyMsg.lean`. Lean-first (pr-nocrash etcd#22223, 2026-11-28).
-/
module

public import Spec.go_etcd_io.raft.v3.newStorageApplyMsg
public import Spec.go_etcd_io.raft.v3.newStorageApplyRespMsg
public import Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum
public import Proof.go_etcd_io.raft.v3.LemmasRawnodeR

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A fresh message, its scalar fields fresh cells, its `Entries` the committed entries' slice, its
`Responses` a fresh one-element slice of the acknowledgement. -/
theorem newStorageApplyMsg.wp_proof
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG))
    (wp_newStorageApplyRespMsg : newStorageApplyRespMsg.spec (GF := GF) (hG := hG)) :
    newStorageApplyMsg.spec (GF := GF) (hG := hG) := by
  intro r id rd ce
  wp_start as ⟨#Hid, #Hents⟩
  wp_auto
  haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
  wp_apply wp_MessageType_Enum (W32 21) as %pty Hpty
  rw [show go_etcd_io.raft.v3.LocalApplyThread = #(W64 18446744073709551614) from rfl]
  wp_auto
  wp_apply wp_newStorageApplyRespMsg r id rd.CommittedEntries' ce $$ [] as %rl Hrl
  · iframe #
  (try wp_auto)
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %rsl ⟨Hrsl, -⟩
  iapply wp_fupd
  wp_auto
  imod cellRO_alloc $$ Hpty with #cTy
  imod cellRO_alloc $$ «$v1» with #cTo
  imod cellRO_alloc $$ «$v2» with #cFr
  imod cellRO_alloc $$ «$v3» with #cTe
  simp only [entsRO, entsPts]
  icases Hents with ⟨%els, #Hes, #Hel⟩
  ihave #Hnilb := ownSlice_nil (V := w8) (GF := GF) DFrac.discard
  irename «$r0» => Hml
  generalize «$r0_ptr» = ml at *
  imod msgOwn_of_struct ml (⟨zero_val _, pty, «$v1_ptr», «$v2_ptr», «$v3_ptr», null, null,
      rd.CommittedEntries', null, null, null, null, null, slice.nil,
      slice.mk rsl (W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression raftpb.Message.ty.PointerType #rl)]))
        (W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression raftpb.Message.ty.PointerType #rl)])),
      slice.nil, 0⟩ : raftpb.Message) els
      ⟨applyMsgM id, ce, none, [], [rl]⟩ ⊤ rfl $$ [Hml Hrsl] with Hm
  · iframe Hml Hes Hel Hnilb Hrsl
    simp only [applyMsgM, show MsgStorageApply = W32 21 from rfl, snapOpt,
      show EtcdGrove.LocalApplyThread = W64 18446744073709551614 from rfl]
    iframe cTy cTo cFr cTe
    msg_nulls
    all_goals (try (ipureintro; trivial))
  imodintro
  iapply HΦ
  iframe Hm Hrl

end proof

end EtcdGrove
end Perennial

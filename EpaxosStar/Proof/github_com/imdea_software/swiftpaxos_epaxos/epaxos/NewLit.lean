/-
The `Replica` composite literal of `epaxos.New` (unkeyed, 48 fields: EPaxos*'s three channels, three
rpc codes, `quorumF`, `fastE`, `waitingRecoveries` added), stepped in a declaration of its own
(stepping it inside `wp_New_of` made the kernel's check of that declaration recurse too deeply). The
part `EpaxosStar/`'s own (`Epaxos/`'s `NewLit.lean` over the changed struct).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.EpBase

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [GooseExts]

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions] [TH : StateTreemap GF]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem wp_Replica_lit (v0 : Loc) (v1 : GoChan) (v2 : GoChan) (v3 : GoChan) (v4 : GoChan) (v5 : GoChan) (v6 : GoChan) (v7 : GoChan) (v8 : GoChan) (v9 : GoChan) (v10 : GoChan) (v11 : GoChan) (v12 : w8) (v13 : w8) (v14 : w8) (v15 : w8) (v16 : w8) (v17 : w8) (v18 : w8) (v19 : w8) (v20 : w8) (v21 : w8) (v22 : GoSlice) (v23 : GoSlice) (v24 : GoSlice) (v25 : GoSlice) (v27 : GoSlice) (v28 : GoSlice) (v29 : GoSlice) (v30 : GoMap) (v31 : w32) (v32 : w32) (v33 : w32) (v34 : Loc) (v35 : GoChan) (v36 : Bool) (v37 : w32) (v38 : w64) (v39 : Bool) (v40 : Loc) (v44 : w64) (v45 : w64) (v46 : w64) :
    ⊢ ∀ Φ : val → IProp GF, ▷ Φ #(epaxos.Replica.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 null v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 chan.nil chan.nil slice.nil v44 v45 v46 slice.nil) -∗
      WP (App (Val (GoInstruction (CompositeLiteral epaxos.Replica.ty))) (LiteralValue [(KeyedElement none (ElementExpression (go.GoType.PointerType replica.Replica.ty) (Val #v0))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v1))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v2))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v3))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v4))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v5))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v6))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v7))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v8))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v9))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v10))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv rpc.Serializable.ty) (Val #v11))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v12))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v13))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v14))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v15))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v16))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v17))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v18))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v19))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v20))),
        (KeyedElement none (ElementExpression go.uint8 (Val #v21))),
        (KeyedElement none (ElementExpression (go.GoType.SliceType (go.GoType.SliceType (go.GoType.PointerType epaxos.Instance.ty))) (Val #v22))),
        (KeyedElement none (ElementExpression (go.GoType.SliceType go.int32) (Val #v23))),
        (KeyedElement none (ElementExpression (go.GoType.SliceType go.int32) (Val #v24))),
        (KeyedElement none (ElementExpression (go.GoType.SliceType go.int32) (Val #v25))),
        (KeyedElement none (ElementExpression go.untypedNil (Val UntypedNil))),
        (KeyedElement none (ElementExpression (go.GoType.SliceType (go.GoType.MapType state.Key.ty (go.GoType.PointerType epaxos.InstPair.ty))) (Val #v27))),
        (KeyedElement none (ElementExpression (go.GoType.SliceType go.int32) (Val #v28))),
        (KeyedElement none (ElementExpression (go.GoType.SliceType go.int32) (Val #v29))),
        (KeyedElement none (ElementExpression (go.GoType.MapType state.Key.ty go.int32) (Val #v30))),
        (KeyedElement none (ElementExpression go.int32 (Val #v31))),
        (KeyedElement none (ElementExpression go.int32 (Val #v32))),
        (KeyedElement none (ElementExpression go.int32 (Val #v33))),
        (KeyedElement none (ElementExpression (go.GoType.PointerType sync.Mutex.ty) (Val #v34))),
        (KeyedElement none (ElementExpression (go.GoType.ChannelType go.ChanDir.sendrecv (go.GoType.PointerType epaxos.instanceId.ty)) (Val #v35))),
        (KeyedElement none (ElementExpression go.bool (Val #v36))),
        (KeyedElement none (ElementExpression go.int32 (Val #v37))),
        (KeyedElement none (ElementExpression go.int (Val #v38))),
        (KeyedElement none (ElementExpression go.bool (Val #v39))),
        (KeyedElement none (ElementExpression (go.GoType.PointerType sync.Mutex.ty) (Val #v40))),
        (KeyedElement none (ElementExpression go.untypedNil (Val UntypedNil))),
        (KeyedElement none (ElementExpression go.untypedNil (Val UntypedNil))),
        (KeyedElement none (ElementExpression go.untypedNil (Val UntypedNil))),
        (KeyedElement none (ElementExpression go.int (Val #v44))),
        (KeyedElement none (ElementExpression go.int (Val #v45))),
        (KeyedElement none (ElementExpression go.int (Val #v46))),
        (KeyedElement none (ElementExpression go.untypedNil (Val UntypedNil)))])) {{ Φ }} := by
  iintro %Φ HΦ
  wp_pures
  simp only [epaxos.Replica.fieldsUnsealed, List.zip, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.foldl_cons, List.foldl_nil]
  wp_auto
  iexact HΦ

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos

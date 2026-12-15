/-
**The six messages of QuePaxa's `Consensus` gRPC service as registered message models** (step 5 of
`notes/quepaxa-plain-plan.md` §8, its §9 axioms 3-8), in the pattern of
`wrapperspb/PerTypeStringValue.lean`: each a `ProtoMsgT` over the data of
`PerTypeConsensusDefs.lean` (its header says what each field is), with its `ReqSat`/`RepSat` proved
from the stores there and its registration a trust-boundary axiom. Requests (`grpcReqModelOf`):
`ProposerMessage` (`ESP`), `DecideRequest` (`FetchBatches`), `Decisions` (`InformDecision`); replies
(`grpcRepModelOf`): `RecorderResponse`, `DecideResponse`, `Empty`.

`send` pins no string to valid UTF-8 (proto3 strings that are not fail `proto.Marshal`): the gRPC specs
let a message that does not marshal fail the call, in both directions (the plan's §9, "Marshal failures
of the `Consensus` messages"; Go evidence `examples/dsverify/quepaxa/examples/raxospb/marshalfail_test.go`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcBase
public import QuePaxa.Proof.raxos.replica.src.PerTypeConsensusDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.raxos.msg

open Iris Iris.BI Perennial.EtcdGrove
open Perennial.raxos.pure (Batch)
open raxos.replica.src

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## The instances (trusted wire models: read them against `consensus.proto`) -/

/-- **`*ProposerMessage`, `ESP`'s request.** -/
def pbProposerMessageT : ProtoMsgT GF where
  ty := ProposerMessage.ty
  M := PM
  tree := pmTree
  send := pmSend
  wireLen m := (encPM m).length
  recv l m := repPM l .discard m
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val ProposerMessage))
  own l := iprop(∃ v : ProposerMessage, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **`*DecideRequest`, `FetchBatches`' request.** -/
def pbDecideRequestT : ProtoMsgT GF where
  ty := DecideRequest.ty
  M := List GoString
  tree := dReqTree
  send := dReqSend
  wireLen ids := (encDReq ids).length
  recv l ids := repDReq l .discard ids
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val DecideRequest))
  own l := iprop(∃ v : DecideRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **`*Decisions`, `InformDecision`'s request.** -/
def pbDecisionsT : ProtoMsgT GF where
  ty := Decisions.ty
  M := List DSlot
  tree := decsTree
  send := decsSend
  wireLen ds := (encDecs ds).length
  recv l ds := repDecs l .discard ds
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val Decisions))
  own l := iprop(∃ v : Decisions, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **`*RecorderResponse`, `ESP`'s reply.** The decoded reply's program fields are read-only
(`rrRecv`), its top-level protobuf runtime fields the caller's (`recvOwn`, `rrRtOwn`): grpc-go keeps no
reference to the reply once `Invoke` returns (plan §8, "option (b): `recvOwn`"), and the proposer copies
it by value (`proposer.go:509`). -/
def pbRecorderResponseT : ProtoMsgT GF where
  ty := RecorderResponse.ty
  M := RR
  tree := rrTree
  send := rrSend
  wireLen r := (encRR r).length
  recv l r := rrRecv l r
  recv_persistent _ _ := inferInstance
  recvOwn l _ := rrRtOwn l
  blank l := iprop(l ↦ (zero_val RecorderResponse))
  own l := iprop(∃ v : RecorderResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **`*DecideResponse`, `FetchBatches`' reply.** -/
def pbDecideResponseT : ProtoMsgT GF where
  ty := DecideResponse.ty
  M := List Batch
  tree := dRespTree
  send := dRespSend
  wireLen bs := (encDResp bs).length
  recv l bs := repDResp l .discard bs
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val DecideResponse))
  own l := iprop(∃ v : DecideResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **`*Empty`, `InformDecision`'s reply.** -/
def pbEmptyT : ProtoMsgT GF where
  ty := Empty.ty
  M := Unit
  tree := emptyTree
  send l _ := emptySend l
  wireLen _ := encEmpty.length
  recv l _ := repEmpty l .discard
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val raxos.replica.src.Empty))
  own l := iprop(∃ v : raxos.replica.src.Empty, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-! ## Satisfiable -/

section sat
variable [package_sem : raxos.replica.src.Assumptions]

theorem pbProposerMessageT_reqSat : (pbProposerMessageT (GF := GF)).ReqSat :=
  ⟨⟨ProposerMessage, inferInstance, inferInstance,
      (inferInstance : IntoValTyped ProposerMessage ProposerMessage.ty), fun _ => .rfl⟩,
    ⟨ProposerMessage, inferInstance, inferInstance,
      (inferInstance : IntoValTyped ProposerMessage ProposerMessage.ty), fun _ => .rfl⟩,
    pmSend_null, fun ls l m => pm_store ls l m _⟩

theorem pbDecideRequestT_reqSat : (pbDecideRequestT (GF := GF)).ReqSat :=
  ⟨⟨DecideRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped DecideRequest DecideRequest.ty), fun _ => .rfl⟩,
    ⟨DecideRequest, inferInstance, inferInstance,
      (inferInstance : IntoValTyped DecideRequest DecideRequest.ty), fun _ => .rfl⟩,
    dReqSend_null, fun ls l m => dReq_store ls l m _⟩

theorem pbDecisionsT_reqSat : (pbDecisionsT (GF := GF)).ReqSat :=
  ⟨⟨Decisions, inferInstance, inferInstance,
      (inferInstance : IntoValTyped Decisions Decisions.ty), fun _ => .rfl⟩,
    ⟨Decisions, inferInstance, inferInstance,
      (inferInstance : IntoValTyped Decisions Decisions.ty), fun _ => .rfl⟩,
    decsSend_null, fun ls l m => decs_store ls l m _⟩

theorem pbRecorderResponseT_repSat : (pbRecorderResponseT (GF := GF)).RepSat :=
  ⟨⟨RecorderResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped RecorderResponse RecorderResponse.ty), fun _ => .rfl⟩,
    ⟨RecorderResponse, inferInstance, inferInstance,
      (inferInstance : IntoValTyped RecorderResponse RecorderResponse.ty), fun _ => .rfl⟩,
    rrSend_null, fun ls l m => rr_store ls l m⟩

theorem pbDecideResponseT_repSat : (pbDecideResponseT (GF := GF)).RepSat :=
  ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
    ⟨⟨DecideResponse, inferInstance, inferInstance,
        (inferInstance : IntoValTyped DecideResponse DecideResponse.ty), fun _ => .rfl⟩,
      ⟨DecideResponse, inferInstance, inferInstance,
        (inferInstance : IntoValTyped DecideResponse DecideResponse.ty), fun _ => .rfl⟩,
      dRespSend_null, fun ls l m => dResp_store ls l m⟩

theorem pbEmptyT_repSat : (pbEmptyT (GF := GF)).RepSat :=
  ProtoMsgT.repSat_of_recvOwn_true _ (fun _ _ => rfl)
    ⟨⟨raxos.replica.src.Empty, inferInstance, inferInstance,
        (inferInstance : IntoValTyped raxos.replica.src.Empty Empty.ty), fun _ => .rfl⟩,
      ⟨raxos.replica.src.Empty, inferInstance, inferInstance,
        (inferInstance : IntoValTyped raxos.replica.src.Empty Empty.ty), fun _ => .rfl⟩,
      fun _ => emptySend_null, fun ls l m => empty_store ls l m⟩

end sat

/-! ## The requests' encodings fit gRPC's bound at some value (`model-param`'s rule 7) -/

theorem pbProposerMessageT_wireLen_ok :
    ∃ m, (pbProposerMessageT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨0, 0, none, 0, []⟩, by simp [pbProposerMessageT, grpcMsgMax]; decide⟩

theorem pbDecideRequestT_wireLen_ok :
    ∃ m, (pbDecideRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨[], by simp [pbDecideRequestT, grpcMsgMax]; decide⟩

theorem pbDecisionsT_wireLen_ok :
    ∃ m, (pbDecisionsT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨[], by simp [pbDecisionsT, grpcMsgMax]; decide⟩

end defs

section regs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-! ## The registrations (trust boundary, §9 axioms 3-8) -/

/-- **`ProposerMessage`'s registration as a unary method's request** (§9 axiom 3; the one model of
the Go type in that role; `wireLen` against `proto.Size`: `consensus_test.go`). -/
axiom pbProposerMessageT_reqReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqModelOf GF ProposerMessage.ty = some (pbProposerMessageT (GF := GF))

/-- **`DecideRequest`'s registration as a unary method's request** (§9 axiom 4). -/
axiom pbDecideRequestT_reqReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqModelOf GF DecideRequest.ty = some (pbDecideRequestT (GF := GF))

/-- **`Decisions`' registration as a unary method's request** (§9 axiom 5). -/
axiom pbDecisionsT_reqReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqModelOf GF Decisions.ty = some (pbDecisionsT (GF := GF))

/-- **`RecorderResponse`'s registration as a unary method's reply** (§9 axiom 6). -/
axiom pbRecorderResponseT_repReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepModelOf GF RecorderResponse.ty = some (pbRecorderResponseT (GF := GF))

/-- **`DecideResponse`'s registration as a unary method's reply** (§9 axiom 7). -/
axiom pbDecideResponseT_repReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepModelOf GF DecideResponse.ty = some (pbDecideResponseT (GF := GF))

/-- **`Empty`'s registration as a unary method's reply** (§9 axiom 8). -/
axiom pbEmptyT_repReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepModelOf GF Empty.ty = some (pbEmptyT (GF := GF))

end regs

end Perennial.raxos.msg

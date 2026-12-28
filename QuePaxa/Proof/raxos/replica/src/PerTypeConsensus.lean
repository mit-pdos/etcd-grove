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

/-- `pbProposerMessageT` may be used (registered). -/
theorem pbProposerMessageT_reqOk [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqOk (pbProposerMessageT (GF := GF)) := .of_reg rfl pbProposerMessageT_reqReg

/-- **`DecideRequest`'s registration as a unary method's request** (§9 axiom 4). -/
axiom pbDecideRequestT_reqReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqModelOf GF DecideRequest.ty = some (pbDecideRequestT (GF := GF))

/-- `pbDecideRequestT` may be used (registered). -/
theorem pbDecideRequestT_reqOk [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqOk (pbDecideRequestT (GF := GF)) := .of_reg rfl pbDecideRequestT_reqReg

/-- **`Decisions`' registration as a unary method's request** (§9 axiom 5). -/
axiom pbDecisionsT_reqReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqModelOf GF Decisions.ty = some (pbDecisionsT (GF := GF))

/-- `pbDecisionsT` may be used (registered). -/
theorem pbDecisionsT_reqOk [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcReqOk (pbDecisionsT (GF := GF)) := .of_reg rfl pbDecisionsT_reqReg

/-- **`RecorderResponse`'s registration as a unary method's reply** (§9 axiom 6). -/
axiom pbRecorderResponseT_repReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepModelOf GF RecorderResponse.ty = some (pbRecorderResponseT (GF := GF))

/-- `pbRecorderResponseT` may be used (registered). -/
theorem pbRecorderResponseT_repOk [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepOk (pbRecorderResponseT (GF := GF)) := .of_reg rfl pbRecorderResponseT_repReg

/-- **`DecideResponse`'s registration as a unary method's reply** (§9 axiom 7). -/
axiom pbDecideResponseT_repReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepModelOf GF DecideResponse.ty = some (pbDecideResponseT (GF := GF))

/-- `pbDecideResponseT` may be used (registered). -/
theorem pbDecideResponseT_repOk [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepOk (pbDecideResponseT (GF := GF)) := .of_reg rfl pbDecideResponseT_repReg

/-- **`Empty`'s registration as a unary method's reply** (§9 axiom 8). -/
axiom pbEmptyT_repReg [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepModelOf GF Empty.ty = some (pbEmptyT (GF := GF))

/-- `pbEmptyT` may be used (registered). -/
theorem pbEmptyT_repOk [_root_.Perennial.encoding.base64.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.google_golang_org.grpc.metadata.Assumptions] [_root_.Perennial.raxos.replica.src.Assumptions] :
    grpcRepOk (pbEmptyT (GF := GF)) := .of_reg rfl pbEmptyT_repReg

end regs

/-! ## Witnesses of the registrations (etcd-grove#94 batch S, 2026-12-16; batch A, convention G-6)

Each registration axiom is an equation over the `opaque` registry (`grpcReqModelOf`/`grpcRepModelOf`), whose
record's fields name package facts (`isPkgInit` of the `src` package and what it imports) that the pin gate reads as
claims both ways (`dyn-cb`). The witnesses show the equations hold whatever those facts say, with each registry read
as its shared interpretation `grpcReqModelOf.interp`/`grpcRepModelOf.interp` (below): the one table, in this tree,
of every registration naming the registry, so the three registrations of a role hold together and the gate accepts
the witnesses as a unit (`notes/axiom-review/pinA-reg.md`). The main tree has its own tables of the same names
(`Proof/google_golang_org/grpc/RegistryInterp.lean`), which this tree never imports. -/

section witness
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

private theorem ty_ne_PM_DReq : ProposerMessage.ty ≠ DecideRequest.ty := by
  intro h; rw [ProposerMessage.ty.eq_1, DecideRequest.ty.eq_1] at h; injection h with h; revert h; decide

private theorem ty_ne_PM_Decs : ProposerMessage.ty ≠ Decisions.ty := by
  intro h; rw [ProposerMessage.ty.eq_1, Decisions.ty.eq_1] at h; injection h with h; revert h; decide

private theorem ty_ne_DReq_Decs : DecideRequest.ty ≠ Decisions.ty := by
  intro h; rw [DecideRequest.ty.eq_1, Decisions.ty.eq_1] at h; injection h with h; revert h; decide

private theorem ty_ne_RR_DResp : RecorderResponse.ty ≠ DecideResponse.ty := by
  intro h; rw [RecorderResponse.ty.eq_1, DecideResponse.ty.eq_1] at h; injection h with h; revert h; decide

private theorem ty_ne_RR_Empty : RecorderResponse.ty ≠ Empty.ty := by
  intro h; rw [RecorderResponse.ty.eq_1, Empty.ty.eq_1] at h; injection h with h; revert h; decide

private theorem ty_ne_DResp_Empty : DecideResponse.ty ≠ Empty.ty := by
  intro h; rw [DecideResponse.ty.eq_1, Empty.ty.eq_1] at h; injection h with h; revert h; decide

/-- **QuePaxa's `grpcReqModelOf`**: the one model of each Go type registered as a unary method's request in this
tree (convention G-6; one registration per type, `etc/ModelParamCheck.lean`'s rule 3), `none` for every other type:
- `src.ProposerMessage` (`examples/dsverify/quepaxa/replica/src/consensus.pb.go:23`) to `pbProposerMessageT`
  (`pbProposerMessageT_reqReg`, `Consensus.ESP`'s request);
- `src.DecideRequest` (`consensus.pb.go:173`) to `pbDecideRequestT` (`pbDecideRequestT_reqReg`, `FetchBatches`'s);
- `src.Decisions` (`consensus.pb.go:267`) to `pbDecisionsT` (`pbDecisionsT_reqReg`, `InformDecision`'s).
The records exist at `HasLC.hasLC` (every registration's instance); at any other `hlc` the table is empty. Same
binders as `grpcReqModelOf`. -/
def _root_.Perennial.EtcdGrove.grpcReqModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = ProposerMessage.ty then some (pbProposerMessageT (GF := GF) (hG := h) (sem := s))
    else if T = DecideRequest.ty then some (pbDecideRequestT (GF := GF) (hG := h) (sem := s))
    else if T = Decisions.ty then some (pbDecisionsT (GF := GF) (hG := h) (sem := s))
    else none
  | _, _, _ => fun _ => none

/-- **QuePaxa's `grpcRepModelOf`**: the one model of each Go type registered as a unary method's reply in this tree
(convention G-6), `none` for every other type:
- `src.RecorderResponse` (`examples/dsverify/quepaxa/replica/src/consensus.pb.go:102`) to `pbRecorderResponseT`
  (`pbRecorderResponseT_repReg`, `Consensus.ESP`'s reply);
- `src.DecideResponse` (`consensus.pb.go:220`) to `pbDecideResponseT` (`pbDecideResponseT_repReg`, `FetchBatches`'s);
- `src.Empty` (`consensus.pb.go:314`) to `pbEmptyT` (`pbEmptyT_repReg`, `InformDecision`'s).
At `HasLC.hasLC` only, as the request table. Same binders as `grpcRepModelOf`. -/
def _root_.Perennial.EtcdGrove.grpcRepModelOf.interp {hlc : HasLC} (GF : BundledGFunctors) [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [hG : HeapGS hlc GF] [sem : go.Semantics] : go.GoType → Option (ProtoMsgT GF) :=
  match hlc, hG, sem with
  | .hasLC, h, s => fun T =>
    if T = RecorderResponse.ty then some (pbRecorderResponseT (GF := GF) (hG := h) (sem := s))
    else if T = DecideResponse.ty then some (pbDecideResponseT (GF := GF) (hG := h) (sem := s))
    else if T = Empty.ty then some (pbEmptyT (GF := GF) (hG := h) (sem := s))
    else none
  | _, _, _ => fun _ => none

variable [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `pbProposerMessageT_reqReg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbProposerMessageT_reqReg_witness :
    grpcReqModelOf.interp GF ProposerMessage.ty = some (pbProposerMessageT (GF := GF)) := by
  simp only [grpcReqModelOf.interp, if_true, if_false, eq_self_iff_true]

/-- `pbDecideRequestT_reqReg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbDecideRequestT_reqReg_witness :
    grpcReqModelOf.interp GF DecideRequest.ty = some (pbDecideRequestT (GF := GF)) := by
  simp only [grpcReqModelOf.interp, ty_ne_PM_DReq.symm, if_true, if_false, eq_self_iff_true]

/-- `pbDecisionsT_reqReg` with the registry read as `grpcReqModelOf.interp`. -/
theorem pbDecisionsT_reqReg_witness :
    grpcReqModelOf.interp GF Decisions.ty = some (pbDecisionsT (GF := GF)) := by
  simp only [grpcReqModelOf.interp, ty_ne_PM_Decs.symm, ty_ne_DReq_Decs.symm, if_true, if_false, eq_self_iff_true]

/-- `pbRecorderResponseT_repReg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbRecorderResponseT_repReg_witness :
    grpcRepModelOf.interp GF RecorderResponse.ty = some (pbRecorderResponseT (GF := GF)) := by
  simp only [grpcRepModelOf.interp, if_true, if_false, eq_self_iff_true]

/-- `pbDecideResponseT_repReg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbDecideResponseT_repReg_witness :
    grpcRepModelOf.interp GF DecideResponse.ty = some (pbDecideResponseT (GF := GF)) := by
  simp only [grpcRepModelOf.interp, ty_ne_RR_DResp.symm, if_true, if_false, eq_self_iff_true]

/-- `pbEmptyT_repReg` with the registry read as `grpcRepModelOf.interp`. -/
theorem pbEmptyT_repReg_witness :
    grpcRepModelOf.interp GF Empty.ty = some (pbEmptyT (GF := GF)) := by
  simp only [grpcRepModelOf.interp, ty_ne_RR_Empty.symm, ty_ne_DResp_Empty.symm, if_true, if_false, eq_self_iff_true]

end witness

end Perennial.raxos.msg

/-
**The recorders' gRPC service over the main tree's gRPC specs** (step 5 of
`notes/quepaxa-plain-plan.md` §8, "the port": `Proto.lean`'s `consensusSvc`): service `Consensus` as a
service table (`GrpcSvc`, `Proof/google_golang_org/grpc/InvGrpcWire.lean`) whose entries are over the
registered message models of `replica/src/PerTypeConsensus.lean`, in place of `Proto.lean`'s byte-level
`consensusMS` (over `Hyp.lean`'s `UnarySpec`, the codec `qpCodec`). The specs say what `Proto.lean`'s
say, over the messages' models instead of their encodings:

* `/Consensus/ESP` (`espSpecT γ r`): a well-formed `ProposerMessage` whose proposal was sent at its
  step, whose client batches are registered and whose decided slots are decided (`pmFacts`); the reply
  is the recorder's state after its `record` event for it, or the not-found reply;
* `/Consensus/FetchBatches` (`fetchSpecT γ`): any request of valid strings; the reply's batches are
  registered;
* `/Consensus/InformDecision` (`informSpecT γ`): every slot of the request is decided; the reply is
  `Empty`.

No handler of `Consensus` returns an error with one of `handlerDescs`' descriptions (etcd's), so the
specs give the error continuation nothing. The table is heap-free (the wire parts are literals,
`*Wire`; `pb*T_wire` relate them to the registered models' `.wire`), as gRPC's tables are (the same
term on both ends of a connection). Not used yet: the stubs and handlers move onto it in the rest of
step 5 (the plan's §8, "step 5 progress").
-/
module

public import Dsverify.Proof.raxos.Proto
public import Dsverify.Proof.raxos.replica.src.PerTypeConsensus
public import Proof.google_golang_org.grpc.InvGrpcWire

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Perennial.EtcdGrove
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src

/-! ## The messages' wire parts (heap-free) -/

section wires
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- `ProposerMessage`'s wire part. -/
def pmWire : ProtoWire := ⟨ProposerMessage.ty, PM, pmTree, inferInstance⟩
/-- `DecideRequest`'s wire part. -/
def dReqWire : ProtoWire := ⟨DecideRequest.ty, List GoString, dReqTree, inferInstance⟩
/-- `Decisions`' wire part. -/
def decsWire : ProtoWire := ⟨Decisions.ty, List DSlot, decsTree, inferInstance⟩
/-- `RecorderResponse`'s wire part. -/
def rrWire : ProtoWire := ⟨RecorderResponse.ty, RR, rrTree, inferInstance⟩
/-- `DecideResponse`'s wire part. -/
def dRespWire : ProtoWire := ⟨DecideResponse.ty, List Batch, dRespTree, inferInstance⟩
/-- `Empty`'s wire part. -/
def emptyWire : ProtoWire := ⟨Empty.ty, Unit, emptyTree, inferInstance⟩

end wires

section reg
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem pbProposerMessageT_wire : (pbProposerMessageT (GF := GF)).toProtoMsg.wire = pmWire := rfl
theorem pbDecideRequestT_wire : (pbDecideRequestT (GF := GF)).toProtoMsg.wire = dReqWire := rfl
theorem pbDecisionsT_wire : (pbDecisionsT (GF := GF)).toProtoMsg.wire = decsWire := rfl
theorem pbRecorderResponseT_wire : (pbRecorderResponseT (GF := GF)).toProtoMsg.wire = rrWire := rfl
theorem pbDecideResponseT_wire : (pbDecideResponseT (GF := GF)).toProtoMsg.wire = dRespWire := rfl
theorem pbEmptyT_wire : (pbEmptyT (GF := GF)).toProtoMsg.wire = emptyWire := rfl

end reg

/-! ## The methods' specs and the service's table -/

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [go_gctx : GoGlobalContext]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The methods' full names (`consensus_grpc.pb.go`'s `Consensus_*_FullMethodName`). -/
abbrev espName : GoString := go!"/Consensus/ESP"
abbrev fetchName : GoString := go!"/Consensus/FetchBatches"
abbrev informName : GoString := go!"/Consensus/InformDecision"

/-- `/Consensus/ESP` at recorder `r` (`Proto.lean`'s `espSpec` over the models). -/
def espSpecT (γ : QNames) (r : Int) :
    GrpcMd → PM → (RR → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ _ => iprop(⌜pmOk m⌝ ∗ pmFacts γ m ∗
    ∀ rr : RR, ⌜rrOk rr⌝ ∗
      (⌜rr = rrNotFound⌝ ∨
        ∃ p st, ⌜m.p = some p ∧ rr = rrOf st⌝ ∗ evIn γ (.record r m.index m.s p.val st)) -∗
      Φ rr)

/-- `/Consensus/FetchBatches` (`Proto.lean`'s `fetchSpec` over the models). -/
def fetchSpecT (γ : QNames) :
    GrpcMd → List GoString → (List Batch → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ ids Φ _ => iprop(⌜∀ s ∈ ids, strOk s⌝ ∗
    ∀ bs : List Batch, ⌜∀ b ∈ bs, batchFit b⌝ ∗ ([∗list] b ∈ bs, batchReg γ b.id b) -∗ Φ bs)

/-- `/Consensus/InformDecision` (`Proto.lean`'s `informSpec` over the models). -/
def informSpecT (γ : QNames) :
    GrpcMd → List DSlot → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ ds Φ _ => iprop(⌜∀ d ∈ ds, dslotOk d⌝ ∗ ([∗list] d ∈ ds, decided γ d.index d.ids) ∗ Φ ())

/-- **Recorder `r`'s service table**: `Consensus`' three unary methods, none flagged as never
refusing (the plan's Q6). -/
def consensusSvc (γ : QNames) (r : Int) : GrpcSvc GF := fun name =>
  if name = espName then some (.unary ⟨pmWire, rrWire, espSpecT γ r, false⟩)
  else if name = fetchName then some (.unary ⟨dReqWire, dRespWire, fetchSpecT γ, false⟩)
  else if name = informName then some (.unary ⟨decsWire, emptyWire, informSpecT γ, false⟩)
  else none

end specs

end Perennial.raxos

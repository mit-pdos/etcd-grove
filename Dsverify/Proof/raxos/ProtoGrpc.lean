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
* `/Consensus/FetchBatches` (`fetchSpecT γ`): any request of valid strings, at most 50 (a decided
  value's ids, plan §8 F4); the reply's batches are registered;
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
public import Proof.google_golang_org.grpc.InvGrpc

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
  fun _ ids Φ _ => iprop(⌜∀ s ∈ ids, strOk s⌝ ∗ ⌜ids.length ≤ 50⌝ ∗
    ∀ bs : List Batch, ⌜∀ b ∈ bs, batchFit b⌝ ∗ ([∗list] b ∈ bs, batchReg γ b.id b) -∗ Φ bs)

/-- `/Consensus/InformDecision` (`Proto.lean`'s `informSpec` over the models). -/
def informSpecT (γ : QNames) :
    GrpcMd → List DSlot → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ ds Φ _ => iprop(⌜∀ d ∈ ds, dslotOk d⌝ ∗ ⌜ds.length ≤ tickets.length⌝ ∗
    ([∗list] d ∈ ds, decided γ d.index d.ids) ∗ Φ ())

/-- **Recorder `r`'s service table**: `Consensus`' three unary methods, none flagged as never
refusing (the plan's Q6). -/
def consensusSvc (γ : QNames) (r : Int) : GrpcSvc GF := fun name =>
  if name = espName then some (.unary ⟨pmWire, rrWire, espSpecT γ r, false⟩)
  else if name = fetchName then some (.unary ⟨dReqWire, dRespWire, fetchSpecT γ, false⟩)
  else if name = informName then some (.unary ⟨decsWire, emptyWire, informSpecT γ, false⟩)
  else none

end specs

/-! ## Every address's protocols -/

section protos
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [go_gctx : GoGlobalContext] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **Recorder `r`'s listener** (persistent): every address its wildcard `recLis r` takes serves
`Consensus` at recorder `r`'s table (`grpcLisAt`, set by `grpc_lis_set` from `lisUnset (recLis r)` at
the start), at some slot map `σ` of the gRPC library. Dialers get the methods' facts at `recAddr r`
from it (`recLisG_rpc`); the recorder's `Serve` takes it in its wildcard token (`grpcServeTokOn`). -/
def recLisG (γ : QNames) (r : Nat) : IProp GF :=
  iprop(∃ σ : NetSlotGS, grpcLisAt (Gg := G) (π := π) (σ := σ) (recLis r) (consensusSvc γ r))

instance recLisG_persistent (γ : QNames) (r : Nat) : Persistent (recLisG (G := G) γ r) := by
  unfold recLisG; infer_instance

/-- The protocols of every configured address but the request addresses (persistent): node 0's
port (silent), the clients', the proxies' and the configuration ports', the recorders' gRPC service
(`recLisG`), the unused ones silent. `Proto.lean`'s `netProtos` with the recorders' clause over the
main tree's gRPC; it takes that name with the switch (plan §8 step 5). -/
def netProtosG (γ : QNames) : IProp GF :=
  iprop(addrProto orchAddr silentProto silentProto ∗
    ([∗list] a ∈ unusedAddrs, addrProto a silentProto silentProto) ∗
    ([∗list] c ∈ List.range 6, addrProto (clientAddr c) (clientInProto γ c) silentProto) ∗
    ([∗list] c ∈ List.range 6, addrProto (cconfAddr c) (confInProto γ) ackProto) ∗
    ([∗list] k ∈ [1, 2, 3, 4, 5], lisProto (proxyLis k) (proxyInProto γ k) silentProto) ∗
    ([∗list] k ∈ [1, 2, 3, 4, 5], addrProto (confAddr k) (confInProto γ) ackProto) ∗
    ([∗list] r ∈ [1, 2, 3, 4, 5], recLisG γ r))

instance netProtosG_persistent (γ : QNames) : Persistent (netProtosG (G := G) γ) := by
  unfold netProtosG; infer_instance

end protos

/-! ## A proposer's connection to a recorder -/

section conn
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]

/-- The methods' specs at a heap, typed at their registered message models (so that instance search
sees `isGrpcRpcMd`'s spec argument at its declared type: `espSpecT`'s is over the models' `M`s, equal to
the registered instances' only by unfolding them). -/
abbrev espSpecH (γ : QNames) (r : Int) :
    GrpcSpecMd (pbProposerMessageT (GF := GF)).toProtoMsg (pbRecorderResponseT (GF := GF)).toProtoMsg :=
  espSpecT (G := hG.goose_globalGS) γ r
abbrev fetchSpecH (γ : QNames) :
    GrpcSpecMd (pbDecideRequestT (GF := GF)).toProtoMsg (pbDecideResponseT (GF := GF)).toProtoMsg :=
  fetchSpecT (G := hG.goose_globalGS) γ
abbrev informSpecH (γ : QNames) :
    GrpcSpecMd (pbDecisionsT (GF := GF)).toProtoMsg (pbEmptyT (GF := GF)).toProtoMsg :=
  informSpecT (G := hG.goose_globalGS) γ

/-- **A proposer's client connection `cc` to recorder `r`** (persistent): a connection with no
interceptor and no default call option to `recAddr r` (`grpc.Dial`'s, with `WithInsecure()` only),
at which the three methods of `Consensus` meet recorder `r`'s specs. -/
def recConn (γ : QNames) (r : Nat) (cc : Loc) : IProp GF :=
  iprop(grpcConn cc [recAddr r] [] [] anyRes ∗
    isGrpcRpcMd (Req := (pbProposerMessageT (GF := GF)).toProtoMsg)
      (Rep := (pbRecorderResponseT (GF := GF)).toProtoMsg) (recAddr r) espName
      (espSpecH γ r) ∗
    isGrpcRpcMd (Req := (pbDecideRequestT (GF := GF)).toProtoMsg)
      (Rep := (pbDecideResponseT (GF := GF)).toProtoMsg) (recAddr r) fetchName
      (fetchSpecH γ) ∗
    isGrpcRpcMd (Req := (pbDecisionsT (GF := GF)).toProtoMsg)
      (Rep := (pbEmptyT (GF := GF)).toProtoMsg) (recAddr r) informName
      (informSpecH γ))

instance recConn_persistent (γ : QNames) (r : Nat) (cc : Loc) :
    Persistent (recConn (GF := GF) γ r cc) := by
  unfold recConn; infer_instance

/-- The table's three entries. -/
theorem consensusSvc_esp (γ : QNames) (r : Int) :
    consensusSvc (G := hG.goose_globalGS) γ r espName =
      some (.unary ⟨(pbProposerMessageT (GF := GF)).toProtoMsg.wire,
        (pbRecorderResponseT (GF := GF)).toProtoMsg.wire, espSpecH γ r, false⟩) := by
  unfold consensusSvc; rw [if_pos rfl]; rfl

theorem consensusSvc_fetch (γ : QNames) (r : Int) :
    consensusSvc (G := hG.goose_globalGS) γ r fetchName =
      some (.unary ⟨(pbDecideRequestT (GF := GF)).toProtoMsg.wire,
        (pbDecideResponseT (GF := GF)).toProtoMsg.wire, fetchSpecH γ, false⟩) := by
  unfold consensusSvc; rw [if_neg (by decide), if_pos rfl]; rfl

theorem consensusSvc_inform (γ : QNames) (r : Int) :
    consensusSvc (G := hG.goose_globalGS) γ r informName =
      some (.unary ⟨(pbDecisionsT (GF := GF)).toProtoMsg.wire,
        (pbEmptyT (GF := GF)).toProtoMsg.wire, informSpecH γ, false⟩) := by
  unfold consensusSvc; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]; rfl

/-- **A dialer's view of recorder `r`**: the methods' facts at `recAddr r`, from the listener's
(`grpcLisAt_addr` at an address its wildcard takes). -/
theorem recLisG_rpcs (γ : QNames) (r : Nat) (hok : addrOk (recAddr r) = true)
    (hacc : lisAccepts (recLis r) (recAddr r)) :
    recLisG (G := hG.goose_globalGS) γ r ⊢
      isGrpcRpcMd (Req := (pbProposerMessageT (GF := GF)).toProtoMsg)
        (Rep := (pbRecorderResponseT (GF := GF)).toProtoMsg) (recAddr r) espName
        (espSpecH γ r) ∗
      isGrpcRpcMd (Req := (pbDecideRequestT (GF := GF)).toProtoMsg)
        (Rep := (pbDecideResponseT (GF := GF)).toProtoMsg) (recAddr r) fetchName
        (fetchSpecH γ) ∗
      isGrpcRpcMd (Req := (pbDecisionsT (GF := GF)).toProtoMsg)
        (Rep := (pbEmptyT (GF := GF)).toProtoMsg) (recAddr r) informName
        (informSpecH γ) := by
  iintro #H
  iunfold recLisG at H
  icases H with ⟨%σ, #Hl⟩
  ihave #Ha := grpcLisAt_addr (Gg := hG.goose_globalGS) (π := π) (σ := σ) _ _ _ hok hacc $$ Hl
  isplitr
  · iapply isGrpcRpcMd_of_addr (π := π) (σ := σ) _ _ _ _ false (consensusSvc_esp γ r) $$ Ha
  isplitr
  · iapply isGrpcRpcMd_of_addr (π := π) (σ := σ) _ _ _ _ false (consensusSvc_fetch γ r) $$ Ha
  · iapply isGrpcRpcMd_of_addr (π := π) (σ := σ) _ _ _ _ false (consensusSvc_inform γ r) $$ Ha

end conn

end Perennial.raxos

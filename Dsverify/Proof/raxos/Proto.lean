/-
The network protocols of the deployment (interface of stage 3, `notes/stage3-plan.md`): what may
be written on each configured address's connections, and the gRPC method specs of the
recorders. Node 0 is the orchestrator, node `1 + c` client `c`'s (c < 6), node `6 + k` server node
`k` (k = 1..5); a configuration runs replicas `1..c.n`. The client machines' request addresses
(`ClientAddrs`) are remote's.

* **A configuration port** (`cconfAddr c` of client node `c`, `confAddr k` of server node `k`,
  `CfgAddrs`): its dialers (the orchestrator's `sendConf`) write the configuration's five bytes
  (`encConf c`, the configuration chosen: `confIs γ c`); the node (`awaitConf`) answers one
  acknowledgment byte (`0x6b`).
* **A proxy's port** (`proxyAddr k`, `Addrs()[6+k]`): its dialers (the client nodes'
  `kit.go`) write a client's handshake (`hs (21 + c)`), then `ClientBatch` frames (`frame b`: code
  1, the encoding's 8-byte length, the encoding), each of a registered batch (`batchReg`), frame
  `n` of connection `cid` carrying a ticket of replica `k` (`tixAt`: the slots' bound); the proxy
  writes nothing on these connections.
* **A client's port** (`clientAddr c`, `Addrs()[1+c]`): its dialers (the proxies'
  connections back, `connectToClient`, `internalSendMessage`) write their handshake (`hs k`),
  then answer frames, each a fit `ClientBatch` with one result `r` that is the answer of its
  request (`opAns γ x r`). `internalSendMessage` encodes an answer before it writes its code byte
  (P4), so nothing of an answer that cannot be encoded is written. The client writes nothing on
  them.
* **Node 0's port** (`orchAddr`): nobody listens or dials (silent both ways).
* **A recorder's port** (`recAddr r`, `RecAddrs()[6+r]`): the main tree's gRPC serving recorder `r`'s
  service table `consensusSvc γ r` (`grpcLisAt` of its wildcard, below; quepaxa-plain plan §8 step 5):
  * `/Consensus/ESP`: the request encodes a well-formed `ProposerMessage` whose proposal was sent
    at its step (`evIn γ (.send i me s v)`), whose client batches are registered and whose decided
    slots are decided; the reply encodes the recorder's state after its `record` event for it, or
    the not-found reply (server mode 1's; step 0);
  * `/Consensus/FetchBatches`: any well-formed request; the reply's batches are registered;
  * `/Consensus/InformDecision`: every slot of the request is decided; the reply is `Empty`.

Changed against the lab (notes/dsv-quepaxa.md): the addresses are distinct ports of `127.0.0.1`
(`portAddr`); the protocols are `Net/`'s (`GooseLang/Ext/Net/Proto.lean`, connections numbered
by the extension); gRPC is the main tree's (`Proof/google_golang_org/grpc/`); the
unused ports of the address lists are silent.
-/
module

public import Dsverify.Proof.raxos.Ghost
public import Dsverify.Proof.raxos.Msg
public import Dsverify.Proof.raxos.Hyp
public import Dsverify.Proof.raxos.replica.src.PerTypeConsensus
public import Proof.google_golang_org.grpc.InvGrpc

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg

/-! ## Addresses -/

/- The deployment's addresses (`portAddr`, `orchAddr`, `clientAddr`, `cconfAddr`, `proxyAddr`,
`recAddr`, `recLis`, `proxyLis`, `confAddr`, `unusedAddrs`) are in `examples/quepaxanet/Addrs.lean`
(kitgen's `addrs_module`), so that the statement's definitions import no protocol vocabulary. -/

/-- A server node's acknowledgment of a configuration (`confAck`). -/
def confAck : w8 := W8 0x6b

/-! ## Framing -/

/-- A node's handshake: its name in the first two bytes, little-endian, of four
(`binary.LittleEndian.PutUint16` on a `[4]byte`). -/
def hs (k : Nat) : List w8 := [W8 (k % 256), W8 (k / 256 % 256), W8 0, W8 0]

/-- The 8 bytes, little-endian, of `n` (`binary.LittleEndian.PutUint64`). -/
def le8 (n : Nat) : List w8 := (List.range 8).map (fun i => W8 (n / 2 ^ (8 * i) % 256))

/-- A `ClientBatch` message on a proxy connection (`clientBatchRpc`, then `ClientBatch.Marshal`:
the length, then the encoding). -/
def frame (b : Batch) : List w8 := [W8 1] ++ le8 (encBatch b).length ++ encBatch b

section protos
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- What replica `k`'s proxy's dialers (the client nodes) write on connection `cid`: a client's
handshake (`hs (21 + c)`, `c < 6`), then frames of registered batches, frame `n` carrying a ticket
of replica `k` (`tixAt`). -/
def proxyInProto (γ : QNames) (k : Nat) : Proto GF := fun cid bs =>
  iprop(∃ (c : Nat) (L : List Batch), ⌜c < 6 ∧ bs <+: hs (21 + c) ++ (L.map frame).flatten ∧
      ∀ b ∈ L, batchOk b ∧ (encBatch b).length < 2 ^ 63⌝ ∗
    [∗list] n ↦ b ∈ L, batchReg γ b.id b ∗ ∃ c j, tixAt γ ((k : Int), c, j) cid n)

/-- What client `c`'s dialers (the proxies' connections back) write: a handshake, then answer
frames, each a fit batch with one result `r`, the answer of its request (`opAns`). Nothing of an
answer that cannot be encoded is written (P4). The client `c` is not mentioned on purpose: the
client matches answers to its own requests by id through the registry (`opPending`/`opAns`), so
the protocol need not say whose requests the answers are (the review's S3). -/
def clientInProto (γ : QNames) (_c : Nat) : Proto GF := fun _ bs =>
  iprop(∃ (k : Nat) (L : List Batch),
    ⌜k < 2 ^ 16 ∧ bs <+: hs k ++ (L.map frame).flatten ∧ ∀ b ∈ L, batchFit b⌝ ∗
    [∗list] b ∈ L, ∃ r, ⌜b.cmds = [r]⌝ ∗ opAns γ b.id r)

/-- What a configuration port's dialers (the client node) write: the chosen configuration. -/
def confInProto (γ : QNames) : Proto GF := fun _ bs =>
  iprop(∃ c : QConf, ⌜c.ok ∧ bs <+: encConf c⌝ ∗ confIs γ c)

/-- What a server node writes on its configuration port's connections: an acknowledgment. -/
def ackProto : Proto GF := fun _ bs => iprop(⌜bs <+: [confAck]⌝)

/-- Nothing is written (the acceptor's end of a proxy's and of the client's connections). -/
def silentProto : Proto GF := fun _ bs => iprop(⌜bs = []⌝)

/-! ## The recorders' gRPC methods -/

/-- A proposal's value in the consensus model. -/
def _root_.Perennial.raxos.msg.Prop'.val (p : Prop') : pure.Val := ⟨p.prio, p.pid, p.tid, p.ids⟩

/-- A model value as a reply's proposal. -/
def rrPropOf (v : pure.Val) : RRProp := ⟨v.prio, v.pid, v.tid, v.ids⟩

/-- The reply of a recorder whose slot state after the call is `st` (`HandleESP`). -/
def rrOf (st : RecSt) : RR := ⟨st.S, some (rrPropOf st.F), some (rrPropOf st.M), false⟩

/-- The not-found reply (`HandleESP` in server mode 1: step 0, nothing else). -/
def rrNotFound : RR := ⟨0, none, none, true⟩

/-- The facts of an ESP request: its proposal was sent at its step, its client batches are
registered, its decided slots are decided, at most as many as there are tickets (a proxy's
`lastDecided*`, plan §8 F6). -/
def pmFacts (γ : QNames) (m : PM) : IProp GF :=
  iprop(∃ (p : Prop') (me : Int), ⌜m.p = some p⌝ ∗ evIn γ (.send m.index me m.s p.val) ∗
    ([∗list] b ∈ p.batches, batchReg γ b.id b ∗ ⌜batchFit b⌝) ∗
    ([∗list] d ∈ m.slots, decided γ d.index d.ids) ∗ ⌜m.slots.length ≤ tickets.length⌝)

end protos

/-! # The recorders' gRPC service over the main tree's gRPC specs (until the switch, `ProtoGrpc.lean`)

**The recorders' gRPC service over the main tree's gRPC specs** (step 5 of
`notes/quepaxa-plain-plan.md` §8, "the port": `Proto.lean`'s `consensusSvc`): service `Consensus` as a
service table (`GrpcSvc`, `Proof/google_golang_org/grpc/InvGrpcWire.lean`) whose entries are over the
registered message models of `replica/src/PerTypeConsensus.lean` (until the switch, a byte-level
`consensusMS` over the gRPC hypotheses' `UnarySpec`):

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
term on both ends of a connection).
-/

open Perennial.EtcdGrove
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
(`recLisG`), the unused ones silent. -/
def netProtos (γ : QNames) : IProp GF :=
  iprop(addrProto orchAddr silentProto silentProto ∗
    ([∗list] a ∈ unusedAddrs, addrProto a silentProto silentProto) ∗
    ([∗list] c ∈ List.range 6, addrProto (clientAddr c) (clientInProto γ c) silentProto) ∗
    ([∗list] c ∈ List.range 6, addrProto (cconfAddr c) (confInProto γ) ackProto) ∗
    ([∗list] k ∈ [1, 2, 3, 4, 5], lisProto (proxyLis k) (proxyInProto γ k) silentProto) ∗
    ([∗list] k ∈ [1, 2, 3, 4, 5], addrProto (confAddr k) (confInProto γ) ackProto) ∗
    ([∗list] r ∈ [1, 2, 3, 4, 5], recLisG γ r))

instance netProtos_persistent (γ : QNames) : Persistent (netProtos (G := G) γ) := by
  unfold netProtos; infer_instance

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

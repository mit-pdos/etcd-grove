/-
A replica's internal contracts and its boot specs (interface of stages 2-3, `notes/stage3-plan.md`):
replica `k` of a configuration `c` the orchestrator chose (`confIs γ c`).

A replica (`raxos/replica/src`) is a proxy, proposers and a recorder in one process, joined by
channels and a shared batch store. Package `proxy` proves the proxy (and the store), package
`replica` the recorder, the proposers and `server.go`; they meet here:

* **the channels' elements** (bag channels, `isChanBag`): `proposeReqP` (proxy → proposer: the
  slot, its `init` event with the request's leader flag, the batches registered, the decided
  slots piggybacked),
  `proposeRespP` (proposer → proxy: a decision), `decisionP` (recorder → proxy and proxy → proposer:
  decided slots), `fetchReqP`, `fetchRespP` (registered batches);
* **the batch store** (`isStore`, a sealed slot of package `proxy`): `ClientBatchStore.Add` of a
  registered batch, `Get` of a registered batch (`storeHas`: an id once there stays there);
* **the proxy's constructor and entry points** (`NewProxy`, `Proxy.NetworkInit`, `Proxy.Run`),
  over the sealed slots `proxyOwn` and `proxyShared` of package `proxy`;
* **the server's boot** (`raxos.New`, `Server.NetworkInit`, `Server.StartProposers`, `Server.Run`,
  what the driver's `runReplica` calls), over the sealed slots `serverNew`, `serverNet`, `serverProp` of
  package `replica`, from the replica's share `replicaRes γ k`.

Changed against the lab (notes/dsv-quepaxa.md): the configuration's addresses are the
deployment's (`QpCfg`); the gRPC vocabulary is the hypotheses' (`Hyp.lean`); no `nodeIp`
(`Net/` has no node IPs); `ClientBatchStore`'s points-to is Perennial's generated one (`sync.Map`
is a translated struct there: the lab's `StoreInst.lean` is not needed).
-/
module

public import QuePaxa.Proof.raxos.Proto
public import QuePaxa.Proof.raxos.MsgSize
public import QuePaxa.GeneratedProof.raxos.configuration
public import QuePaxa.Proof.raxos.examples.quepaxanet.config

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src

/-- A call of the function value `f` with the arguments `args`. -/
def callV [GooseExts] (f : val) (args : List val) : Expr := args.foldl (fun e x => App e (Val x)) (Val f)

/-! ## Countable channel elements -/

section countable
variable [GooseExts]

instance ProposeRequest.countable : Pos.Countable ProposeRequest :=
  .ofInjective (fun v => Pos.Countable.encode (v.instance', v.proposalStr', v.proposalBtch',
    v.isLeader', v.lastDecidedIndexes', v.lastDecidedProposers', v.lastDecidedDecisions'))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance ProposeResponse.countable : Pos.Countable ProposeResponse :=
  .ofInjective (fun v => Pos.Countable.encode (v.index', v.decisions', v.proposer', v.s'))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance Decision.countable : Pos.Countable Decision :=
  .ofInjective (fun v => Pos.Countable.encode (v.indexes', v.decisions', v.proposers'))
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance FetchRequest.countable : Pos.Countable FetchRequest :=
  .ofInjective (fun v => Pos.Countable.encode v.ids')
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)
instance FetchResposne.countable : Pos.Countable FetchResposne :=
  .ofInjective (fun v => Pos.Countable.encode v.batches')
    (by rintro ⟨⟩ ⟨⟩ h; have h := Pos.encode_inj h; simp_all)

end countable

/-! ## The configuration (`quepaxanet.config(d)`, `examples/quepaxanet/config.lean`) -/

/-- The configured replicas (`config(d)`'s `Peers`): server `j`'s replica `j + 1` at `j`, at its
proxy's host with its proxy's and its recorder's ports. -/
abbrev peersCfg [GooseExts] : List raxos.configuration.ReplicaInstance := QpCfg.cfgD.peersCfg

/-- The configured clients (`config(d)`'s `Clients`): client `c` named `21 + c` at `clientAddr c`. -/
abbrev clientsCfg [GooseExts] : List raxos.configuration.ClientInstance := QpCfg.cfgD.clientsCfg

open quepaxa_dist in
/-- Replica `j + 1`'s configured entry. -/
theorem peersCfg_get [GooseExts] (j : Nat) (h : j < nS) :
    peersCfg[j]? = some ⟨decStr (j + 1), hostOf (proxyAddr (j + 1)),
      fmt.decimalNat (portNat (proxyAddr (j + 1))), fmt.decimalNat (portNat (recAddr (j + 1)))⟩ := by
  obtain ⟨s, hs, hp, hr, -⟩ := server_get (k := j + 1) ⟨by omega, by omega⟩
  simp only [Nat.add_sub_cancel] at hs
  rw [peersCfg, Deployment.peersCfg_get, hs, hp, hr]; rfl

theorem peersCfg_length [GooseExts] : peersCfg.length = nS := QpCfg.cfgD.peersCfg_length

open quepaxa_dist in
/-- Client `c`'s configured entry. -/
theorem clientsCfg_get [GooseExts] (c : Nat) (h : c < nC) :
    clientsCfg[c]? = some ⟨decStr (21 + c), hostOf (clientAddr c),
      fmt.decimalNat (portNat (clientAddr c))⟩ := by
  obtain ⟨a, ha, hc, -, -⟩ := client_get h
  rw [clientsCfg, Deployment.clientsCfg_get, ha, hc]; rfl

theorem clientsCfg_length [GooseExts] : clientsCfg.length = nC := QpCfg.cfgD.clientsCfg_length

open quepaxa_dist in
/-- A valid address from its configured host and port (`ip + ":" + port`). -/
theorem hostPort_eq {a : GoString} (h : Net.addrOk a = true) :
    hostOf a ++ go!":" ++ fmt.decimalNat (portNat a) = a := by
  have := (addrOk_shape h).1
  rw [List.append_assoc]; exact this.symm

open quepaxa_dist in
/-- Replica `k`'s recorder address from its configured host (its proxy's: `WellFormed`) and its
recorder port. -/
theorem recAddr_peer {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) :
    hostOf (proxyAddr k) ++ go!":" ++ fmt.decimalNat (portNat (recAddr k)) = recAddr k := by
  obtain ⟨s, hs, hp, hr, -⟩ := server_get hk
  have hh := QpCfg.cfgWF.host s (List.mem_of_getElem? hs)
  have e : hostOf (proxyAddr k) = hostOf (recAddr k) := by rw [hp, hr, hh]
  rw [e]; exact hostPort_eq (recAddr_ok' hk)

open quepaxa_dist in
theorem proxyAddr_peer {k : Nat} (hk : 1 ≤ k ∧ k ≤ nS) :
    hostOf (proxyAddr k) ++ go!":" ++ fmt.decimalNat (portNat (proxyAddr k)) = proxyAddr k :=
  hostPort_eq (proxyAddr_ok hk)

open quepaxa_dist in
theorem clientAddr_peer {c : Nat} (hc : c < nC) :
    hostOf (clientAddr c) ++ go!":" ++ fmt.decimalNat (portNat (clientAddr c)) = clientAddr c :=
  hostPort_eq (clientAddr_ok hc)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]

/-- An `InstanceConfig` value holding the deployment's configuration (its slices persistent;
`config.lean`'s `cfgValD` of the deployment). -/
def cfgVal (cv : raxos.configuration.InstanceConfig) : IProp GF :=
  iprop(cv.Peers' ↦*□ peersCfg ∗ cv.Clients' ↦*□ clientsCfg)

/-! ## The replica's share -/

/-- Replica `k`'s share of the start, in the configuration `c` (it is one of `c`'s replicas): its
proxy address's token (the recorder needs none: its listener's protocols, `recLisG`, are in
`netProtos`), its recorder's and its proxy's consensus ghost state, the configuration, the
shared invariants and protocols, the `"nil"` batch's registration. -/
def replicaRes (γ : QNames) (c : QConf) (k : Nat) : IProp GF :=
  iprop(⌜c.ok ∧ 1 ≤ k ∧ k ≤ c.n⌝ ∗ confIs γ c ∗
    netTok γ k ∗
    recHalf γ k ∅ ∗ initFront γ k 1 ∗
    inv consN (consInv γ) ∗ inv smrN (smrInv γ) ∗ netProtos γ ∗
    batchReg γ go!"nil" nilBatch ∗ spentLb γ 0)

/-! ## The channels' elements -/

/-- A `[]client.ClientBatch` slice's values `vs` hold the batches `bs`, each registered
(persistent). -/
def batchesP (γ : QNames) (vs : List raxos.proto.client.ClientBatch) (bs : List Batch) : IProp GF :=
  iprop(⌜vs.length = bs.length ∧ ∀ b ∈ bs, batchFit b⌝ ∗
    [∗list] k ↦ v ∈ vs, ∃ b, ⌜bs[k]? = some b⌝ ∗ repCBVal v .discard b ∗ batchReg γ b.id b)

/-- Decided slots in three parallel slices (`lastDecided*`, `Decision`'s fields), all decided, at
most as many as there are tickets (plan §8, F6: a proxy's receipts bound its `lastDecided*`)
(persistent). -/
def decidedSlotsP (γ : QNames) (isl psl dsl : GoSlice) : IProp GF :=
  iprop(∃ (is : List w64) (ps : List w32) (dsls : List GoSlice) (ds : List (List GoString)),
    isl ↦*□ is ∗ psl ↦*□ ps ∗ dsl ↦*□ dsls ∗
    ⌜is.length = ds.length ∧ ps.length = ds.length ∧ dsls.length = ds.length ∧
      ds.length ≤ tickets.length⌝ ∗
    [∗list] k ↦ d ∈ ds, ∃ (sl : GoSlice) (i : w64), ⌜dsls[k]? = some sl ∧ is[k]? = some i ∧
      ∀ x ∈ d, strOk x⌝ ∗ sl ↦*□ d ∗ decided γ (sint.Z i) d)

/-- What a propose request of proxy `me` says (`proposeToIndex`, `proposePreviousEpochSummary`): its
slot was proposed with its ids and its leader flag (`init`; the event's step holds the flag's
justification), the batches are the ids' registered ones, the piggybacked slots are decided
(persistent). -/
def proposeReqD (γ : QNames) (me : Int) (v : ProposeRequest) : IProp GF :=
  iprop(∃ (ids : List GoString) (vs : List raxos.proto.client.ClientBatch) (bs : List Batch),
    v.proposalStr' ↦*□ ids ∗ v.proposalBtch' ↦*□ vs ∗ batchesP γ vs bs ∗
    ⌜bs.map Batch.id = ids⌝ ∗
    evIn γ (.init (sint.Z v.instance') me ids v.isLeader') ∗
    decidedSlotsP γ v.lastDecidedIndexes' v.lastDecidedProposers' v.lastDecidedDecisions')

/-- A propose request of proxy `me` on its channel: what it says, and the proposal's receipt
(`respTok`, which the proposer hands back with its response: plan §8, F6). -/
def proposeReqP (γ : QNames) (me : Int) (v : ProposeRequest) : IProp GF :=
  iprop(proposeReqD γ me v ∗ respTok γ me (sint.Z v.instance'))

/-- What a propose response of proxy `me`'s proposer says: a decision of a slot `me` proposed
(persistent). -/
def proposeRespD (γ : QNames) (me : Int) (v : ProposeResponse) : IProp GF :=
  iprop(∃ (ids ids0 : List GoString), v.decisions' ↦*□ ids ∗ decided γ (sint.Z v.index') ids ∗
    ∃ lead, evIn γ (.init (sint.Z v.index') me ids0 lead))

/-- A propose response on its channel: what it says, and the receipt of its slot's proposal. -/
def proposeRespP (γ : QNames) (me : Int) (v : ProposeResponse) : IProp GF :=
  iprop(proposeRespD γ me v ∗ respTok γ me (sint.Z v.index'))

/-- Decided slots (`Decision`), at least one (`handleRecorderResponse` reads `indexes[0]`)
(persistent). -/
def decisionP (γ : QNames) (v : Decision) : IProp GF :=
  iprop(decidedSlotsP γ v.indexes' v.proposers' v.decisions' ∗ ⌜0 < sint.Z v.indexes'.len⌝)

/-- A fetch request: its ids, valid strings, short (a decided value's: at most 50 of at most 32 bytes,
plan §8 F4, F2) (persistent). -/
def fetchReqP (v : FetchRequest) : IProp GF :=
  iprop(∃ ids : List GoString, v.ids' ↦*□ ids ∗ ⌜∀ x ∈ ids, strOk x⌝ ∗ ⌜msg.idsShort ids⌝)

/-- A fetch response: registered batches (persistent). -/
def fetchRespP (γ : QNames) (v : FetchResposne) : IProp GF :=
  iprop(∃ (vs : List raxos.proto.client.ClientBatch) (bs : List Batch),
    v.batches' ↦*□ vs ∗ batchesP γ vs bs)

/-! ## The proposers' gRPC clients -/

/-- The proposers' peers (`setupgRPC`'s): one per configured replica, in order, named `1..n`,
each a `consensusClient` over a gRPC client connection to that replica's recorder (persistent).
-/
def peersP (γ : QNames) (n : Nat) (sl : GoSlice) : IProp GF :=
  iprop(∃ ps : List peer, sl ↦*□ ps ∗ ⌜ps.length = n⌝ ∗
    [∗list] j ↦ p ∈ ps, ⌜sint.Z p.name' = j + 1⌝ ∗
      ∃ (l cc : Loc), ⌜p.client' = interface.mkOk (go.GoType.PointerType consensusClient.ty) #l⌝ ∗
        l ↦□ (consensusClient.mk
          (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #cc)) ∗
        recConn γ (j + 1) cc)

end defs

end Perennial.raxos

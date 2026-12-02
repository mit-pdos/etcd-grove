/-
The heap side of the epaxos package's interface (the part `EpaxosStar/`'s own; `Epaxos/`'s
`Interface/EpaxosRep.lean` over the new model and `CSys`, plan §12.5): the laws that name the replica
framework's tokens, `handlePropose`'s ghost step (`ep_propose`) and a client proposal's
(`ep_clientPropose`); then `ownRep` (the Go replica as `RState WCmd`: `int32`s as the model's `Int`s by
`sint.Z`, the conflicts maps as the registrations `regs` read by `keyCand`/`maxSeqKey`/`lastOf`, the new
fields `initCmds`/`initSeq`/`initDeps`/`waitingK`, the rewritten `LeaderBookkeeping`, the code status
EXECUTED as membership in the executor's log), the instance lock's invariant (`repFrag ∗ exFrag ∗
repIdle`, the store the replay of the executed sequences) and the replica handle `isReplica`.

A batch's proposal is fresh (the framework's `proposal`: a client's op token `opTok`, with its
connection and command) or a re-proposal (`inChan`); the fresh ones enter the code-level system one by
one (`CStep.clientPropose`, whose range premise `scanOk` is read off the connection's input premise),
then `CStep.propose` on the whole batch, with the `alive` the handler's broadcast reads (the caller's
prophecy at `bcastPreAccept`'s `r.alive(q)` reads: the lead's decision (c′), plan §12.11).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.EpaxosGhost
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.Replica
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostPropose

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-- **`handlePropose`** on `batch` (non-empty; one proposal if the row is full) at replica `i`, idle:
each proposal is a client's fresh op (its op token, connection and command) or a re-proposal (its
channel token); `alive` is what the handler's broadcast reads. The commands are the connections'
inputs'. `hI` is M2's theorem (a re-proposal's command is a client op's: `InvExec.chanOps`). -/
theorem ep_propose (hI : ∀ T : Sys WCmd, Reachable T → Inv T) (γ : EpNames) (E : CoPset) (i : Nat)
    (σ : RS) (alive : Nat → Bool) (batch : List (Proposal WCmd)) (hE : ↑protoN ⊆ E) (hi : i < nR)
    (hb : batch ≠ []) (hfull : CSys.rowFull σ → batch.length = 1) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ repIdle γ i -∗
      ([∗list] p ∈ batch, iprop((opTok γ p.cid ∗ ∃ (c : w64) (inp : KvI),
        clientConn γ p.cid c inp ∗ ⌜p.cmd = cmdOf inp⌝) ∨ inChan γ i p)) -∗ £ 1 ={E}=∗
      ⌜∀ p ∈ batch, ∃ inp : KvI, inPre inp ∧ p.cmd = cmdOf inp⌝ ∗
      repFrag γ i (hPropose σ alive batch).1 ∗ outsOk γ i (hPropose σ alive batch).2 := by
  rw [epInv_unseal, repIdle_eq, outsOk_eq]; unfold epInvDef repFrag inChan
  exact ep_proposeB hI γ protoN E i σ alive batch hE hi hb hfull

/-- A client's proposal alone (`CStep.clientPropose`): its op token and connection go into the
invariant, and it becomes a channel token of replica `i`. -/
theorem ep_clientPropose (γ : EpNames) (E : CoPset) (i : Nat) (p : Proposal WCmd)
    (hE : ↑protoN ⊆ E) (hi : i < nR) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗
      (opTok γ p.cid ∗ ∃ (c : w64) (inp : KvI), clientConn γ p.cid c inp ∗ ⌜p.cmd = cmdOf inp⌝) -∗
      £ 1 ={E}=∗ inChan γ i p := by
  rw [epInv_unseal]; unfold epInvDef inChan
  exact ep_clientProposeB γ protoN E i p hE hi

end ghost

section fld
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [go.Semantics]

/-- A field of `*epaxos.Replica`. -/
abbrev efld (r : Loc) (f : GoString) : Loc := structFieldRef epaxos.Replica f r

end fld

instance proposal_inhabited : Inhabited (Proposal WCmd) := ⟨⟨0, default⟩⟩
instance prepareReply_inhabited : Inhabited (PrepareReply WCmd) :=
  ⟨⟨0, ⟨0, 0⟩, 0, 0, 0, [], 0, [], 0, []⟩⟩

/-! ## The wire's PrepareReply as the model's -/

/-- `absMsg`'s PrepareReply case (a stored RecoverOK of `lb.prepareReplies`, decoded or the
recovering replica's own). -/
def absPR (m : wmsg.PrepareReply) : PrepareReply WCmd :=
  ⟨wNat m.acceptorId, wInst m.replica m.inst, sint.Z m.ballot, sint.Z m.vballot, wSt (sint.Z m.status),
   m.command, sint.Z m.seq, m.deps.map sint.Z, sint.Z m.initSeq, m.initDeps.map sint.Z⟩

theorem absMsg_prepareReply (m : wmsg.PrepareReply) :
    absMsg (.prepareReply m) = some (.prepareReply (absPR m)) := rfl

/-! ## The conflicts map as the registrations (plan §12.5) -/

/-- `conflicts[q][k]` holds `(last, lastWrite)` as the model reads it: for every command of key `k`,
`updateAttributes`'s candidate (`keyCand`: `lastWrite` for a GET, `last` otherwise). -/
def confOk (σ : RS) (q : Nat) (k : w64) (last lastWrite : w32) : Prop :=
  ∀ c : WCmd, c.key = k → keyCand σ q c = some (if EpCmd.isGet c then sint.Z lastWrite else sint.Z last)

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions] [TH : StateTreemap GF]

/-! ## Pieces -/

/-- An `[]int32` slice (fraction `dq`) whose elements, as `Int`s (`sint.Z`), are `l`. -/
def ownI32s (sl : GoSlice) (dq : DFrac) (l : List Int) : IProp GF :=
  iprop(∃ ws : List w32, sl ↦*{dq} ws ∗ ⌜ws.map sint.Z = l⌝)

/-- A command slice field: `nil` for `none`, else a non-nil read-only slice with the commands. -/
def cmdsRep (sl : GoSlice) : Option (List WCmd) → IProp GF
  | none => iprop(⌜sl = slice.nil⌝)
  | some cs => iprop(⌜sl ≠ slice.nil⌝ ∗ ownCmds sl cs DFrac.discard)

/-- A client proposal `g` held in a leader's bookkeeping, with its op `p` (the framework's
`proposal γ i g` with its connection and command fixed): until the instance is executed here (and
the reply sent), the connection's reply token. -/
def propHeld (γ : EpNames) (i : Nat) (executed : Bool) (g : Loc) (p : Proposal WCmd) :
    IProp GF :=
  iprop(∃ (pp w mu : Loc) (proxy : Bool) (addr : GoString) (c : w64) (inp : KvI)
      (cv : state.Command),
    g ↦□ replica.defs.GPropose.mk pp w mu proxy addr ∗
    pp ↦□ replica.defs.Propose.mk (W32 0) (W32 (uint.Z c)) cv (W64 0) ∗ cmdOk cv (cmdOf inp) ∗
    clientConn γ p.cid c inp ∗ ⌜p.cmd = cmdOf inp⌝ ∗ clientWriter γ i w p.cid ∗
    (if executed then iprop(True) else replyTok γ i w))

/-- An entry of `lb.prepareReplies` (read-only; its arrays possibly shared): a wire record whose
model image is `pr`. -/
def ownPReply (l : Loc) (pr : PrepareReply WCmd) : IProp GF :=
  iprop(∃ (m : wmsg.PrepareReply) (cs ds ids : GoSlice) (dq : DFrac),
    l ↦□ epaxos.PrepareReply.mk m.acceptorId m.replica m.inst m.ballot m.vballot m.status cs m.seq
      ds m.initSeq ids ∗
    ownCmds cs m.command DFrac.discard ∗ ds ↦*{dq} m.deps ∗ ids ↦*{dq} m.initDeps ∗ ⌜absPR m = pr⌝)

/-- `lb.validateOKs` (`[]bool`, `nil` until the Validate phase, then one entry per replica) and
`nValidateOKs` as the set of acceptors counted. -/
def vokRep (bs : List Bool) (vs : List Nat) : Prop :=
  (bs = [] ∧ vs = []) ∨ (bs.length = nR ∧ ∀ q < nR, bs[q]? = some (decide (q ∈ vs)))

/-- A `*LeaderBookkeeping` with image `lb` (the 13 EPaxos* fields included; `committedDeps` is read
only when `N > 7`, out of the model). `lb.deps` is the bookkeeping's own array (`mergeAttributes`
writes into it; every other holder takes a `copyDeps`); the `inv*` and `prepareReplies` slices are
appended to (their capacity owned). -/
def ownLb (γ : EpNames) (i : Nat) (executed : Bool) (lbp : Loc) (lb : LbRec WCmd) :
    IProp GF :=
  iprop(∃ (y : epaxos.LeaderBookkeeping) (gs prs : List Loc) (bs : List Bool),
    lbp ↦ y ∗
    ⌜sint.Z y.ballot' = lb.ballot ∧ y.allEqual' = lb.allEqual ∧
      sint.Z y.preAcceptOKs' = lb.preAcceptOKs ∧ sint.Z y.acceptOKs' = lb.acceptOKs ∧
      sint.Z y.lastTriedBallot' = lb.lastTriedBallot ∧ sint.Z y.status' = lb.status ∧
      sint.Z y.seq' = lb.seq ∧ sint.Z y.preAcceptsSent' = lb.preAcceptsSent ∧
      y.preparing' = lb.preparing ∧ y.validating' = lb.validating ∧ y.waiting' = lb.waiting ∧
      sint.Z y.qSize' = lb.qSize ∧ sint.Z y.rmax' = lb.rmax ∧
      sint.Z y.nValidateOKs' = lb.validateOKs.length⌝ ∗
    (match lb.clientProposals with
      | none => iprop(⌜y.clientProposals' = slice.nil⌝)
      | some ps => iprop(⌜y.clientProposals' ≠ slice.nil ∧ gs.length = ps.length⌝ ∗
          y.clientProposals' ↦*□ gs ∗
          [∗list] k ↦ g ∈ gs, propHeld γ i executed g (ps.getD k default))) ∗
    cmdsRep y.cmds' lb.cmds ∗
    ownI32s y.deps' (DFrac.own 1) lb.deps ∗
    (y.prepareReplies' ↦* prs ∗ ownSliceCap Loc y.prepareReplies' (DFrac.own 1)) ∗
    ⌜prs.length = lb.prepareReplies.length⌝ ∗
    ([∗list] k ↦ l ∈ prs, ownPReply l (lb.prepareReplies.getD k default)) ∗
    (y.validateOKs' ↦* bs ∗ ⌜vokRep bs lb.validateOKs⌝) ∗
    (ownI32s y.invReplica' (DFrac.own 1) (lb.inv.map (fun k => (k.1 : Int))) ∗
      ownSliceCap w32 y.invReplica' (DFrac.own 1)) ∗
    (ownI32s y.invInstance' (DFrac.own 1) (lb.inv.map (fun k => (k.2.1 : Int))) ∗
      ownSliceCap w32 y.invInstance' (DFrac.own 1)) ∗
    (ownI32s y.invStatus' (DFrac.own 1) (lb.inv.map (fun k => (k.2.2 : Int))) ∗
      ownSliceCap w32 y.invStatus' (DFrac.own 1)))

/-- An `*Instance` `p` with image `w`, at id `x`; `ex`: executed here (`x` in the executor's log),
where the code's status is EXECUTED (5) and the model's COMMITTED (plan §12.9). -/
def ownInst (γ : EpNames) (i : Nat) (x : InstId) (ex : Bool) (p : Loc) (w : InstRec WCmd) :
    IProp GF :=
  iprop(∃ y : epaxos.Instance,
    p ↦ y ∗
    ⌜sint.Z y.bal' = w.bal ∧ sint.Z y.vbal' = w.vbal ∧
      sint.Z y.Status' = (if ex then (stEXECUTED : Int) else w.status) ∧ sint.Z y.Seq' = w.seq ∧
      sint.Z y.initSeq' = w.initSeq ∧ sint.Z y.waitingK' = w.waitingK ∧
      (ex = false → y.Index' = W64 0)⌝ ∗
    y.id' ↦□ epaxos.instanceId.mk (W32 x.q) (W32 x.i) ∗
    cmdsRep y.Cmds' w.cmds ∗
    (∃ dq : DFrac, ownI32s y.Deps' dq w.deps) ∗
    cmdsRep y.initCmds' w.initCmds ∗
    (∃ dq : DFrac, ownI32s y.initDeps' dq (w.initDeps.getD [])) ∗
    (match w.lb with
      | none => iprop(⌜y.lb' = null⌝)
      | some lb => iprop(⌜y.lb' ≠ null⌝ ∗ ownLb γ i ex y.lb' lb)))

/-- `conflicts[q]`: a `map[state.Key]*InstPair`, the model's registrations of row `q` read by key
(`confOk`). -/
def ownConflictRow (σ : RS) (q : Nat) (m : GoMap) : IProp GF :=
  iprop(∃ g : GMap w64 Loc, m ↦$ g ∗ ⌜∀ c : WCmd, (g.lookup c.key).isSome = (keyCand σ q c).isSome⌝ ∗
    [∗map] k ↦ l ∈ g, ∃ pr : epaxos.InstPair, l ↦ pr ∗ ⌜confOk σ q k pr.last' pr.lastWrite'⌝)

/-! ## The replica's protocol state, by piece -/

/-- Row `q` of `InstanceSpace` over the instance map `inst` (`log`: the executed instances). -/
def ownRowI (γ : EpNames) (i q : Nat) (row : GoSlice) (inst : InstId → Option (InstRec WCmd))
    (log : List InstId) : IProp GF :=
  iprop(∃ ptrs : List Loc, row ↦* ptrs ∗ ⌜ptrs.length = MAX_INSTANCE⌝ ∗
    [∗list] n ↦ p ∈ ptrs,
      match inst ⟨q, n⟩ with
      | none => iprop(⌜p = null⌝)
      | some w => ownInst γ i ⟨q, n⟩ (decide ((⟨q, n⟩ : InstId) ∈ log)) p w)

/-- The `InstanceSpace` rows. -/
def repInsts (γ : EpNames) (i : Nat) (r : Loc) (inst : InstId → Option (InstRec WCmd))
    (log : List InstId) : IProp GF :=
  iprop(∃ (iss : GoSlice) (rows : List GoSlice),
    efld r go!"InstanceSpace" ↦□ iss ∗ iss ↦*□ rows ∗ ⌜rows.length = nR⌝ ∗
    [∗list] q ↦ row ∈ rows, ownRowI γ i q row inst log)

/-- A per-row `[]int32` field (`crtInstance`, `lastScan`, `lastPut`) whose row `q` is `f q`. -/
def repRowArr (r : Loc) (fname : GoString) (f : Nat → Int) : IProp GF :=
  iprop(∃ sl : GoSlice, efld r fname ↦□ sl ∗ ownI32s sl (DFrac.own 1) ((List.range nR).map f))

/-- `conflicts`. -/
def repConf (r : Loc) (σ : RS) : IProp GF :=
  iprop(∃ (cfs : GoSlice) (cms : List GoMap),
    efld r go!"conflicts" ↦□ cfs ∗ cfs ↦*□ cms ∗ ⌜cms.length = nR⌝ ∗
    [∗list] q ↦ m ∈ cms, ownConflictRow σ q m)

/-- `maxSeqPerKey`: the model's `maxSeqKey` by key. -/
def repMsk (r : Loc) (σ : RS) : IProp GF :=
  iprop(∃ (m : GoMap) (g : GMap w64 w32), efld r go!"maxSeqPerKey" ↦□ m ∗ m ↦$ g ∗
    ⌜∀ c : WCmd, (g.lookup c.key).map sint.Z = maxSeqKey σ c⌝)

/-- The store (the framework's `r.State`). -/
def repStore (r : Loc) (store : w64 → Option (List w8)) : IProp GF :=
  iprop(∃ (rr st : Loc) (S : GMap w64 (List w8)),
    efld r go!"Replica" ↦□ rr ∗ fld rr go!"State" ↦□ st ∗ isState st S ∗
    ⌜∀ k, S.lookup k = store k⌝)

/-- The peer order. -/
def repPeer (r : Loc) (i : Nat) (po : List Nat) : IProp GF :=
  iprop(⌜po = (rsInit i).peerOrder⌝ ∨
    ∃ (rr : Loc) (L : List GoString) (ord : List w32), efld r go!"Replica" ↦□ rr ∗
      prefOrder rr i L ord ∗ ⌜L.length = nR ∧ po = ord.map (fun x => sint.nat x)⌝)

/-- `waitingRecoveries` (appended to). -/
def repWaiting (r : Loc) (ws : List InstId) : IProp GF :=
  iprop(∃ (sl : GoSlice) (ps : List Loc), efld r go!"waitingRecoveries" ↦ sl ∗ sl ↦* ps ∗
    ownSliceCap Loc sl (DFrac.own 1) ∗ ⌜ps.length = ws.length⌝ ∗
    [∗list] k ↦ p ∈ ps, ∃ a b : w32, p ↦□ epaxos.instanceId.mk a b ∗
      ⌜sint.Z a = ((ws.getD k default).q : Int) ∧ sint.Z b = ((ws.getD k default).i : Int)⌝)

/-- No instance outside the rows, nor in the last slot of a row (fix R-CAP: `updateCommitted`'s
scan stops there). -/
def instBounds (inst : InstId → Option (InstRec WCmd)) : Prop :=
  ∀ x : InstId, nR ≤ x.q ∨ MAX_INSTANCE - 1 ≤ x.i → inst x = none

/-- `CommittedUpTo[q] + 1` indexes the row (`updateCommitted`'s scan). -/
def cutBounds (cut : List Int) : Prop :=
  cut.length = nR ∧ ∀ c ∈ cut, -1 ≤ c ∧ c + 2 ≤ MAX_INSTANCE

/-- **The heap image of replica `i`**: its protocol state `σ` (`RState WCmd`, the model's `Int`s as the
code's `int32`s, `sint.Z`; the conflicts maps as the registrations `regs`), the executor's log `log`
(the instances whose code status is EXECUTED) and `ExecedUpTo` `eut`, the store `store`; the code-only
fields (`CommittedUpTo`, `maxSeq`) existential. -/
def ownRepDef (γ : EpNames) (i : Nat) (r : Loc) (σ : RS) (log : List InstId) (eut : List Int)
    (store : w64 → Option (List w8)) : IProp GF :=
  iprop(⌜instBounds σ.inst⌝ ∗ ⌜σ.id = i ∧ σ.thrifty = runThrifty⌝ ∗
    repInsts γ i r σ.inst log ∗
    repRowArr r go!"crtInstance" σ.crtInstance ∗
    (∃ (sl : GoSlice) (cut : List Int), efld r go!"CommittedUpTo" ↦□ sl ∗
      ownI32s sl (DFrac.own 1) cut ∗ ⌜cutBounds cut⌝) ∗
    (∃ sl : GoSlice, efld r go!"ExecedUpTo" ↦□ sl ∗ ownI32s sl (DFrac.own 1) eut) ∗
    repConf r σ ∗ repMsk r σ ∗
    repRowArr r go!"lastScan" (fun q => lastOf σ q EpCmd.isScan) ∗
    repRowArr r go!"lastPut" (fun q => lastOf σ q EpCmd.isPut) ∗
    (∃ ms : w32, efld r go!"maxSeq" ↦ ms) ∗ efld r go!"IsLeader" ↦ σ.isLeader ∗
    (∃ mrb : w32, efld r go!"maxRecvBallot" ↦ mrb ∗ ⌜sint.Z mrb = σ.maxRecvBallot⌝) ∗
    repWaiting r σ.waitingRecoveries ∗
    repStore r store ∗ repPeer r i σ.peerOrder)

@[irreducible] def ownRep (γ : EpNames) (i : Nat) (r : Loc) (σ : RS) (log : List InstId)
    (eut : List Int) (store : w64 → Option (List w8)) : IProp GF :=
  ownRepDef γ i r σ log eut store

theorem ownRep_unseal : ownRep (GF := GF) = ownRepDef := by funext; with_unfolding_all rfl

/-- The executor's Tarjan stack, reached through `r.exec` (`New`'s
`r.exec = &Exec{r: r, stack: make([]*Instance, 0, 100)}`, never written after; `findSCC` and
`strongconnect` read and write `exec.stack` and its elements, append to it, always under the
instance lock): `exec.stack`'s points-to and its slice's elements and capacity (positive). -/
def execStackOwn (r : Loc) : IProp GF :=
  iprop(∃ (e : Loc) (s : GoSlice) (xs : List Loc), efld r go!"exec" ↦□ e ∗
    structFieldRef epaxos.Exec go!"stack" e ↦ s ∗ s ↦* xs ∗ ownSliceCap Loc s (DFrac.own 1) ∗
    ⌜0 < sint.Z s.cap⌝)

/-- **The instance lock's invariant**: replica `i`'s state in the heap and in the ghost state (its
fragment `repFrag`, its executor's `exFrag`), idle (`repIdle`: empty outboxes, no component being
executed), its store the replay of its executed sequences (`InvExec.storeOk` with no component
being executed: `lexecAt σ log [] 0`), and the executor's Tarjan stack. -/
def instLockInv (γ : EpNames) (i : Nat) (r : Loc) : IProp GF :=
  iprop((∃ (σ : RS) (log : List InstId) (eut : List Int),
      ownRep γ i r σ log eut (fun k => CSys.lastPut (lexecAt σ log [] 0 k)) ∗
      repFrag γ i σ ∗ exFrag γ i log eut ∗ repIdle γ i) ∗
    execStackOwn r)

/-! ## The replica handle -/

/-- The protocol's read-only fields (set by `New`) the rpc methods and handlers may read: the rpc
codes `epaxos.New` registered (9 .. 18), the quorum parameters `configureQuorums` set (`f`, `e`),
and `transconf`. -/
def epRpcCodes (r : Loc) : IProp GF :=
  iprop(efld r go!"prepareRPC" ↦□ W8 9 ∗ efld r go!"prepareReplyRPC" ↦□ W8 10 ∗
    efld r go!"preAcceptRPC" ↦□ W8 11 ∗ efld r go!"preAcceptReplyRPC" ↦□ W8 12 ∗
    efld r go!"acceptRPC" ↦□ W8 13 ∗ efld r go!"acceptReplyRPC" ↦□ W8 14 ∗
    efld r go!"commitRPC" ↦□ W8 15 ∗ efld r go!"validateRPC" ↦□ W8 16 ∗
    efld r go!"validateOKRPC" ↦□ W8 17 ∗ efld r go!"waitingRPC" ↦□ W8 18)

instance epRpcCodes_persistent (r : Loc) : Persistent (epRpcCodes (GF := GF) r) := by
  unfold epRpcCodes; infer_instance

/-- The read-only fields: the rpc codes, `quorumF`, `fastE`, `transconf`. -/
def epROFields (r : Loc) : IProp GF :=
  iprop(epRpcCodes r ∗ efld r go!"quorumF" ↦□ W64 (fR : Int) ∗ efld r go!"fastE" ↦□ W64 (eR : Int) ∗
    efld r go!"transconf" ↦□ false)

instance epROFields_persistent (r : Loc) : Persistent (epROFields (GF := GF) r) := by
  unfold epROFields; infer_instance

/-- Replica `i`'s handle (persistent): the framework's read-only part through the embedded pointer
(`fwRO`), the protocol's read-only fields, the instance lock with `instLockInv`, the protocol
invariant, the package's initialization fact. -/
def isReplicaDef (γ : EpNames) (i : Nat) (r : Loc) : IProp GF :=
  iprop(∃ (rr : Loc) (L : List GoString) (p : FwPtrs),
    efld r go!"Replica" ↦□ rr ∗ fwRO γ rr i L p ∗ ⌜L.length = nR⌝ ∗ epROFields r ∗
    (∃ lp : Loc, efld r go!"lock" ↦□ lp ∗ sync.isMutex lp (instLockInv γ i r)) ∗
    inv protoN (epInv γ) ∗ pkgInit_epaxos)

@[irreducible] def isReplica (γ : EpNames) (i : Nat) (r : Loc) : IProp GF :=
  isReplicaDef γ i r

theorem isReplica_unseal : isReplica (GF := GF) = isReplicaDef := by funext; with_unfolding_all rfl

instance lockOwn_persistent (r : Loc) (R : IProp GF) :
    Persistent (iprop(∃ lp : Loc, efld r go!"lock" ↦□ lp ∗ sync.isMutex lp R)) := by
  infer_instance

instance isReplicaDef_persistent (γ : EpNames) (i : Nat) (r : Loc) :
    Persistent (isReplicaDef (GF := GF) γ i r) := by
  unfold isReplicaDef; infer_instance

instance isReplica_persistent (γ : EpNames) (i : Nat) (r : Loc) :
    Persistent (isReplica (GF := GF) γ i r) := by
  rw [isReplica_unseal]; infer_instance

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos

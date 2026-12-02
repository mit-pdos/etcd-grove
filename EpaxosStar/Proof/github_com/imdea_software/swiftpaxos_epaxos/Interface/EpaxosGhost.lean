/-
The epaxos package's ghost interface over EPaxos*'s code-level system (the part `EpaxosStar/`'s own;
notes/epaxos-optimized-quorum-plan.md §12.3 B3; design: h145's `b3-design.md`): the authoritative ghost
copy of the code-level system `CSys` (`Model/Code/CSys.lean`: the protocol system `Sys WCmd` and what the
code keeps besides, the outboxes, the proposals, the executor), its fragments (`repFrag`, `outboxFrag`,
`curFrag`), the re-proposal tokens (`inChan`), `crtInstance`'s lower bounds (`crtLb`), the global
protocol invariant `epInv γ` and its laws, and what a replica id gets at registration (`epRepStart`, part
of `Registry.lean`'s `repStart`).

As `Epaxos/`'s `Interface/EpaxosGhost.lean`, but over `CSys`: no pending broadcast (a handler's sends go
straight to its outboxes, plan §12.9); the invariant holds `CReachable S` (the code-level system is
reachable), from which `CInv S` follows by M2's theorem (`epInv_cinv`: `cInv_reachable`); the wire's
messages are the model's through `absMsg` (`epaxos/GhostDefs.lean`), stream by stream (`netOk`).

**The steps** (the laws the handlers' proofs use, each a `CStep` of the authoritative system):
`ep_beTheLeader`, `ep_sendUpd`, `ep_sendLost`, `ep_sendDrop`, `ep_recover`, `ep_deliver` (any handed
message of a stream: the bag network, plan §12.11), `ep_lose`, the executor's `ep_execSCC`, `ep_execCmd`,
`ep_instDone`, `ep_execBump`; `handlePropose`'s (`ep_propose`, `ep_clientPropose`) are in
`Interface/EpaxosRep.lean` (they name the framework's `opTok`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostExec
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.GhostDeliver

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The namespace of the protocol invariant `epInv`. -/
def protoN : Namespace := ndot epN "proto"

theorem protoN_escrowN_disj : (↑protoN : CoPset) ## ↑escrowN := by
  unfold protoN escrowN; exact ndot_ne_disjoint _ (by decide)

theorem protoN_epEop : (↑protoN : CoPset) ⊆ epEop := by
  unfold protoN epEop; exact nclose_subseteq _ _

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-! ## The protocol's ghost state (this layer's; bodies in `epaxos/GhostDefs.lean`) -/

/-- The authority of the code-level system `S` (held by `epInv`). -/
def sysAuth (γ : EpNames) (S : CSys) : IProp GF := sysAuthB γ S

/-- Replica `i`'s fragment: its protocol state is `σ` (exclusive; held by replica `i`'s instance
lock invariant). -/
def repFrag (γ : EpNames) (i : Nat) (σ : RS) : IProp GF := repFragB γ i σ

/-- Replica `i`'s `crtInstance[q]` is at least `n` (persistent; `crtInstance` only grows): what the
executor's recovery request for `(q, k)`, `k ≤ n`, carries to the run loop. -/
def crtLb (γ : EpNames) (i q : Nat) (n : Int) : IProp GF := crtLbB γ i q n

instance crtLb_persistent (γ : EpNames) (i q : Nat) (n : Int) : Persistent (crtLb (GF := GF) γ i q n) := by
  unfold crtLb; infer_instance

/-- The re-proposal token of `p` at replica `i` (exclusive): `committedHere`'s re-proposal of a
proposal whose slot was decided a no-op (`Out.repropose`) puts `p` back on `ProposeChan` with this
token in place of the op token the framework's `proposal` carries (`Interface/Replica.lean`:
`opTok γ cid ∨ inChan γ id ⟨cid, cmdOf inp⟩`). -/
def inChan (γ : EpNames) (i : Nat) (p : Proposal WCmd) : IProp GF := inChanB γ i p

/-- Replica `i`'s outbox to `to` is `ms` (exclusive): the messages its handlers decided to send and
have not yet handed to `SendMsg` (empty whenever the instance lock is free). -/
def outboxFrag (γ : EpNames) (i to : Nat) (ms : List (model.Msg WCmd)) : IProp GF :=
  outboxFragB γ i to ms

/-- Replica `i`'s executor is executing the component whose rest is `cur`, at command `idx` of its
head (exclusive; `[]`, `0` whenever the instance lock is free). -/
def curFrag (γ : EpNames) (i : Nat) (cur : List InstId) (idx : Nat) : IProp GF :=
  curFragB γ i cur idx

/-- Replica `i`'s executor has executed the instances `log`, in order, and its `ExecedUpTo[q]` is
`eut[q]` for `q < nR` (exclusive; held by replica `i`'s instance lock invariant): the code's status
EXECUTED is "in `log`" (plan §12.9). -/
def exFrag (γ : EpNames) (i : Nat) (log : List InstId) (eut : List Int) : IProp GF :=
  exFragB γ i log eut

theorem repFrag_agree (γ : EpNames) (S : CSys) (i : Nat) (σ : RS) :
    sysAuth (GF := GF) γ S -∗ repFrag γ i σ -∗ ⌜S.core.rs i = σ⌝ := by
  unfold sysAuth repFrag
  iintro Ha Hf
  ihave %hi := repFragB_lt γ i σ $$ Hf
  ihave ⟨Hi, -⟩ := sysAuthB_acc γ S i hi $$ Ha
  iapply rep_agree γ S i σ $$ Hi Hf

theorem repFrag_excl (γ : EpNames) (i : Nat) (σ σ' : RS) :
    repFrag (GF := GF) γ i σ -∗ repFrag γ i σ' -∗ False := repFragB_excl γ i σ σ'

/-- A step of replica `i`'s state: the authority and `i`'s fragment move together; the other
replicas' states do not change; `crtInstance` does not decrease (what keeps `crtLb` sound); the
outboxes and the executors' progress do not change and the channels only grow. -/
theorem sys_update (γ : EpNames) (S S' : CSys) (i : Nat) (σ : RS)
    (h : ∀ j, j ≠ i → S'.core.rs j = S.core.rs j)
    (hcrt : ∀ q, (S.core.rs i).crtInstance q ≤ (S'.core.rs i).crtInstance q)
    (hrest : S'.outbox = S.outbox ∧ S'.execCur = S.execCur ∧ S'.execIdx = S.execIdx ∧
      ∀ j, (S.proposeChan j).Subperm (S'.proposeChan j))
    (hex : S'.execLog = S.execLog ∧ S'.execedUpTo = S.execedUpTo) :
    sysAuth (GF := GF) γ S -∗ repFrag γ i σ ==∗ sysAuth γ S' ∗ repFrag γ i (S'.core.rs i) :=
  sys_updateB γ S S' i σ h hcrt hrest hex

/-- A step that changes no tracked field (the channels only grow). -/
theorem sys_update_norep (γ : EpNames) (S S' : CSys) (h : S'.core.rs = S.core.rs)
    (hrest : S'.outbox = S.outbox ∧ S'.execCur = S.execCur ∧ S'.execIdx = S.execIdx ∧
      ∀ j, (S.proposeChan j).Subperm (S'.proposeChan j))
    (hex : S'.execLog = S.execLog ∧ S'.execedUpTo = S.execedUpTo) :
    sysAuth (GF := GF) γ S ==∗ sysAuth γ S' := by
  unfold sysAuth
  iintro Ha
  imodintro
  iapply sysAuthB_chan_mono γ S S' h hrest.1 hrest.2.1 hrest.2.2.1 hrest.2.2.2 hex $$ Ha

/-- A lower bound of `crtInstance[q]`, read off replica `i`'s fragment. -/
theorem crtLb_get (γ : EpNames) (i q : Nat) (σ : RS) :
    repFrag (GF := GF) γ i σ -∗ repFrag γ i σ ∗ crtLb γ i q (σ.crtInstance q) := crtLb_getB γ i q σ

theorem crtLb_valid (γ : EpNames) (i q : Nat) (σ : RS) (n : Int) :
    repFrag (GF := GF) γ i σ -∗ crtLb γ i q n -∗ ⌜n ≤ σ.crtInstance q⌝ := crtLb_validB γ i q σ n

theorem crtLb_mono (γ : EpNames) (i q : Nat) (n n' : Int) (h : n' ≤ n) :
    crtLb (GF := GF) γ i q n -∗ crtLb γ i q n' := crtLb_monoB γ i q n n' h

/-- The re-proposal tokens are the model's channel content: those held are a sub-multiset of it. -/
theorem inChan_sub (γ : EpNames) (S : CSys) (i : Nat) (ps : List (Proposal WCmd)) :
    sysAuth (GF := GF) γ S -∗ ([∗list] p ∈ ps, inChan γ i p) -∗ ⌜ps.Subperm (S.proposeChan i)⌝ :=
  inChan_subB γ S i ps

theorem outbox_agree (γ : EpNames) (S : CSys) (i to : Nat) (ms : List (model.Msg WCmd)) :
    sysAuth (GF := GF) γ S -∗ outboxFrag γ i to ms -∗ ⌜S.outbox i to = ms⌝ := outbox_agreeB γ S i to ms

/-- The outbox fragments move with the authority (a step that sets replica `i`'s outbox to `to`; the
other tracked fields unchanged, the channels only grow). -/
theorem outbox_update (γ : EpNames) (S S' : CSys) (i to : Nat) (ms : List (model.Msg WCmd))
    (h : ∀ j t, (j, t) ≠ (i, to) → S'.outbox j t = S.outbox j t)
    (hrest : S'.core.rs = S.core.rs ∧ S'.execCur = S.execCur ∧
      S'.execIdx = S.execIdx ∧ ∀ j, (S.proposeChan j).Subperm (S'.proposeChan j))
    (hex : S'.execLog = S.execLog ∧ S'.execedUpTo = S.execedUpTo) :
    sysAuth (GF := GF) γ S -∗ outboxFrag γ i to ms ==∗ sysAuth γ S' ∗ outboxFrag γ i to (S'.outbox i to) :=
  outbox_updateB γ S S' i to ms h hrest hex

theorem cur_agree (γ : EpNames) (S : CSys) (i : Nat) (cur : List InstId) (idx : Nat) :
    sysAuth (GF := GF) γ S -∗ curFrag γ i cur idx -∗ ⌜S.execCur i = cur ∧ S.execIdx i = idx⌝ :=
  cur_agreeB γ S i cur idx

/-- Replica `i` idle (what the instance lock's invariant holds besides the state): its outboxes
empty, no component being executed. -/
def repIdle (γ : EpNames) (i : Nat) : IProp GF :=
  iprop(([∗list] to ∈ List.range nR, outboxFrag γ i to []) ∗ curFrag γ i [] 0)

/-- The protocol's ghost state, fresh: names (`ProtoNames`), the authority of the initial system,
each replica's initial fragment, idle. -/
theorem sys_alloc :
    ⊢ |==> ∃ pn : ProtoNames, ∀ γ : EpNames, ⌜γ.proto = pn⌝ -∗
      sysAuth (GF := GF) γ csInit ∗
      ([∗list] i ∈ List.range nR, repFrag γ i (rsInit i) ∗ repIdle γ i ∗ exFrag γ i [] eutInit) :=
  sys_allocB

/-! ## The handlers' outputs, as resources -/

/-- What a handler's output gives its replica `i` once the ghost step is taken (besides the
outboxes, `outsOk`): a re-proposal's channel token. -/
def outOk (γ : EpNames) (i : Nat) : Out WCmd → IProp GF
  | .send _ _ => iprop(True)
  | .repropose p => inChan γ i p
  | .ev _ => iprop(True)

/-- A handler's outputs as resources: its outboxes, now the sends of `outs` per destination (to hand
to `SendMsg` one by one), the executor's idle progress, and each output's `outOk`. -/
def outsOk (γ : EpNames) (i : Nat) (outs : List (Out WCmd)) : IProp GF :=
  iprop(([∗list] to ∈ List.range nR, outboxFrag γ i to (outs.filterMap (Out.sendTo to))) ∗
    curFrag γ i [] 0 ∗ [∗list] o ∈ outs, outOk γ i o)

/-! ## The protocol invariant -/

/-- The global protocol invariant (sealed): a reachable code-level system `S` (`CReachable`), whose
abstract key-value state is the replicas' half of the client's state (`kvHalf`), whose fired outputs
are the escrow's authority (`firedAuth`), whose streams are the wire layer's lists (the protocol
layer's `sentHalf`, one per direction, related by `netOk`, with the delivered positions' consumed
tokens), and each of whose client proposals is a registered client connection (its escrow,
`clientConn`) with its `PROPOSE` token (the acceptor's `connFresh cid true`) consumed and the op's
command. -/
def epInvDef (γ : EpNames) : IProp GF := epInvB γ

@[irreducible] def epInv (γ : EpNames) : IProp GF := epInvDef γ

theorem epInv_unseal : epInv (GF := GF) = epInvDef := by
  funext; with_unfolding_all rfl

theorem repIdle_eq (γ : EpNames) (i : Nat) : repIdle (GF := GF) γ i = repIdleB γ i := rfl
theorem outsOk_eq (γ : EpNames) (i : Nat) (outs : List (Out WCmd)) :
    outsOk (GF := GF) γ i outs = outsOkB γ i outs := by
  unfold outsOk outsOkB
  have : ∀ o, outOk (GF := GF) γ i o = outOkB γ i o := fun o => by cases o <;> rfl
  simp only [this]; rfl

/-- The invariant at the start (the start allocates `inv protoN (epInv γ)` from it): the initial
system's authority, the replicas' half of the initial abstract state, the empty fired map, the
empty message lists. -/
theorem epInv_init (γ : EpNames) :
    sysAuth (GF := GF) γ csInit -∗ kvHalf γ (kvScan w8).init -∗ firedAuth γ ∅ -∗
      ([∗list] fr ∈ List.range nR, [∗list] to ∈ List.range nR,
        if fr = to then iprop(True) else sentHalf γ fr to []) -∗
      epInv γ := by
  rw [epInv_unseal]; exact epInv_initB γ

/-- **The code-level invariant of the invariant's system**, from M2's invariant of reachable protocol
systems (`cInv_reachable`; `hI` is M2's theorem): read with the authority (to combine with a
fragment), which goes back unchanged. -/
theorem epInv_cinv (hI : ∀ T : Sys WCmd, Reachable T → Inv T) (γ : EpNames) :
    epInv (GF := GF) γ ⊢ ∃ S : CSys, ⌜CInv S⌝ ∗ sysAuth γ S ∗ (sysAuth γ S -∗ epInv γ) := by
  rw [epInv_unseal]; unfold epInvDef epInvB sysAuth
  iintro ⟨%S, Ha, %hR, Hrest⟩
  iexists S
  isplitr
  · ipureintro; exact ExecOrd.cInv_reachable hI hR
  iframe Ha
  iintro Ha
  iexists S
  iframe Ha Hrest
  ipureintro; exact hR

/-! ## The ghost steps -/

section steps
variable (γ : EpNames) (E : CoPset) (i : Nat)

/-- `BeTheLeader` (`CStep.beLeader`). -/
theorem ep_beTheLeader (σ : RS) (hE : ↑protoN ⊆ E) (hi : i < nR) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ £ 1 ={E}=∗
      repFrag γ i { σ with isLeader := true } := by
  rw [epInv_unseal]; unfold epInvDef repFrag
  exact ep_beTheLeaderB γ protoN E i σ hE hi

/-- The send update a handler hands to `SendMsg(to, w)` for the head `m` of its outbox, `w` the wire
message (`absMsg w = some m`): inside (at `⊤`, holding `r.M`), the code-level `hand` step; the protocol
layer's half and the framework's are appended together. `SendMsg` runs it only when the peer's writer
is not `nil`; otherwise the caller takes `ep_sendLost`. -/
theorem ep_sendUpd (to : Nat) (m : model.Msg WCmd) (rest : List (model.Msg WCmd)) (w : wmsg.Msg)
    (hw : absMsg w = some m) (hne : i ≠ to) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ outboxFrag γ i to (m :: rest) -∗
      sendUpd γ i to w (outboxFrag γ i to rest) := by
  rw [epInv_unseal]; unfold epInvDef outboxFrag sendUpd
  exact ep_sendUpdB γ protoN i to m rest w hw hne

/-- `SendMsg` found the peer's writer `nil`, or the code skipped the peer (a `!r.alive(q)` or a
thrifty `break`): nothing written, the code-level `hand` step drops the outbox head. -/
theorem ep_sendLost (to : Nat) (m : model.Msg WCmd) (rest : List (model.Msg WCmd))
    (hE : ↑protoN ⊆ E) (hne : i ≠ to) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ outboxFrag γ i to (m :: rest) ={E}=∗ outboxFrag γ i to rest := by
  rw [epInv_unseal]; unfold epInvDef outboxFrag
  exact ep_sendLostB γ protoN E i to m rest hE hne

/-- `startRecoveryForInstance(x)` on a request carrying `crtLb γ i x.q n` with `x.i ≤ n` (the request the
executor made from its fragment: `CStep.recover`, every peer alive, the lead's decision (c′): the peers
the code skips are dropped by `ep_sendLost`). -/
theorem ep_recover (σ : RS) (x : InstId) (n : Int) (hE : ↑protoN ⊆ E) (hi : i < nR) (hq : x.q < nR)
    (hn : (x.i : Int) ≤ n) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ repIdle γ i -∗ crtLb γ i x.q n -∗ £ 1 ={E}=∗
      repFrag γ i (hRecover σ (fun _ => true) x).1 ∗ outsOk γ i (hRecover σ (fun _ => true) x).2 := by
  rw [epInv_unseal, repIdle_eq, outsOk_eq]; unfold epInvDef repFrag crtLb
  exact ep_recoverB γ protoN E i σ x n hE hi hq hn

/-- `SendMsg` drops the head of the outbox (as `ep_sendLost`) and the code-level system loses it at
once (`CStep.hand`, then `CStep.lose`): nothing of it is left in the streams. -/
theorem ep_sendDrop (to : Nat) (m : model.Msg WCmd) (rest : List (model.Msg WCmd))
    (hE : ↑protoN ⊆ E) (hne : i ≠ to) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ outboxFrag γ i to (m :: rest) ={E}=∗ outboxFrag γ i to rest := by
  rw [epInv_unseal]; unfold epInvDef outboxFrag
  exact ep_sendDropB γ protoN E i to m rest hE hne

/-- **The run loop's receipt of a peer message** (`CStep.deliver`, every peer alive: (c′)): replica `i`,
idle, takes the wire message `w` at position `k` of the stream from `fr` (its `msgSent` fact and delivery
token, consumed), the model's `m` (`absMsg w = some m`). The stream is a bag (plan §12.11): `m` is any
handed message of it, the one the position's tag names. Also returns what the step knows of the
pre-state (`deliverPre`; M2's theorem gives its `CInv`). -/
theorem ep_deliver (σ : RS) (fr k : Nat) (w : wmsg.Msg) (m : model.Msg WCmd) (hE : ↑protoN ⊆ E)
    (hi : i < nR) (hfr : fr < nR) (hne : fr ≠ i) (hw : absMsg w = some m) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ repIdle γ i -∗ msgSent γ fr i k w -∗
      delivTok γ i fr k -∗ £ 1 ={E}=∗
      ⌜deliverPre fr i m σ⌝ ∗ repFrag γ i (hMsg σ (fun _ => true) m).1 ∗
        outsOk γ i (hMsg σ (fun _ => true) m).2 := by
  rw [epInv_unseal, repIdle_eq, outsOk_eq]; unfold epInvDef repFrag
  exact ep_deliverB γ protoN E i σ fr k w m hE hi hfr hne hw

/-- A wire message with a delivery token is a protocol message (`absMsg w = some m`): the beacons take no
position of the protocol list, and their receipt is no step. -/
theorem ep_deliver_abs (fr k : Nat) (w : wmsg.Msg) (hE : ↑protoN ⊆ E) (hi : i < nR) (hfr : fr < nR)
    (hne : fr ≠ i) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ msgSent γ fr i k w -∗ delivTok γ i fr k ={E}=∗
      delivTok γ i fr k ∗ ⌜∃ m, absMsg w = some m⌝ := by
  rw [epInv_unseal]; unfold epInvDef
  exact ep_deliver_absB γ protoN E i fr k w hE hi hfr hne

/-- A written message whose delivery token replica `i` gives up is lost (`CStep.lose`). -/
theorem ep_lose (fr k : Nat) (w : wmsg.Msg) (hE : ↑protoN ⊆ E) (hi : i < nR) (hfr : fr < nR)
    (hne : fr ≠ i) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ msgSent γ fr i k w -∗ delivTok γ i fr k ={E}=∗ True := by
  rw [epInv_unseal]; unfold epInvDef
  exact ep_loseB γ protoN E i fr k w hE hi hfr hne

/-- The executor starts component `C` (Tarjan popped it; `sort.Sort`): `CStep.execSCC`. -/
theorem ep_execSCC (σ : RS) (log : List InstId) (eut : List Int) (C : List InstId)
    (hE : ↑protoN ⊆ E) (hi : i < nR) (hC : sccReadyAt σ log C) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ curFrag γ i [] 0 -∗ exFrag γ i log eut -∗
      £ 1 ={E}=∗ repFrag γ i σ ∗ curFrag γ i (sccSort σ C) 0 ∗ exFrag γ i log eut := by
  rw [epInv_unseal]; unfold epInvDef repFrag curFrag exFrag
  exact ep_execSCCB γ protoN E i σ log eut C hE hi hC

/-- What a command's reply rests on (`slotFiredB`): unless the command is NONE, if its instance's
record holds its leader's proposals, the slot's proposal has fired with output `o`. -/
def slotFired (γ : EpNames) (w : InstRec WCmd) (idx : Nat) (c : WCmd) (o : KvO) : IProp GF :=
  slotFiredB γ w idx c o

/-- One iteration of the executor's per-command loop: command `idx` of instance `x` (record `w`),
`CStep.execCmd`. If its slot is executed for the first time anywhere, its op linearizes here (the
escrow fires from `S.kv` with the second credit), hence the mask with the escrows and the clients'
namespace. Either way the slot's op has fired with the command's output against the replica's
executed sequences (`lexecAt`, of which its store is the replay). `hI` is M2's theorem. -/
theorem ep_execCmd (hI : ∀ T : Sys WCmd, Reachable T → Inv T) (σ : RS) (x : InstId)
    (rest : List InstId) (w : InstRec WCmd) (idx : Nat) (log : List InstId) (eut : List Int)
    (hE : ↑protoN ⊆ E) (hEe : ↑escrowN ⊆ E) (hEc : ⊤ \ epEop ⊆ E) (hi : i < nR)
    (hw : σ.inst x = some w) (hidx : idx < (w.cmds.getD []).length) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ curFrag γ i (x :: rest) idx -∗
      exFrag γ i log eut -∗ £ 2 ={E}=∗
      repFrag γ i σ ∗ curFrag γ i (x :: rest) (idx + 1) ∗ exFrag γ i log eut ∗
      slotFired γ w idx ((w.cmds.getD []).getD idx default)
        (CSys.outOf (lexecAt σ log (x :: rest) idx) ((w.cmds.getD []).getD idx default)) := by
  rw [epInv_unseal]; unfold epInvDef repFrag curFrag exFrag slotFired
  exact ep_execCmdB hI γ protoN E i σ x rest w idx log eut hE hEe hEc protoN_escrowN_disj
    protoN_epEop hi hw hidx

/-- The executor ends instance `x` (`w.Status = EXECUTED`): `x` joins the log (`CStep.instDone`). -/
theorem ep_instDone (σ : RS) (x : InstId) (rest : List InstId) (w : InstRec WCmd) (log : List InstId)
    (eut : List Int) (hE : ↑protoN ⊆ E) (hi : i < nR) (hw : σ.inst x = some w) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗
      curFrag γ i (x :: rest) (w.cmds.getD []).length -∗ exFrag γ i log eut -∗ £ 1 ={E}=∗
      repFrag γ i σ ∗ curFrag γ i rest 0 ∗ exFrag γ i (log ++ [x]) eut := by
  rw [epInv_unseal]; unfold epInvDef repFrag curFrag exFrag
  exact ep_instDoneB γ protoN E i σ x rest w log eut hE hi hw

/-- The executor's scan moves `ExecedUpTo[q]` over an executed instance (`CStep.execBump`). -/
theorem ep_execBump (σ : RS) (cur : List InstId) (idx : Nat) (log : List InstId) (eut : List Int)
    (q : Nat) (e : Int) (hE : ↑protoN ⊆ E) (hi : i < nR) (hq : q < nR) (he : eut[q]? = some e)
    (hlog : (⟨q, (e + 1).toNat⟩ : InstId) ∈ log) :
    ⊢ inv protoN (epInv (GF := GF) γ) -∗ repFrag γ i σ -∗ curFrag γ i cur idx -∗ exFrag γ i log eut -∗
      £ 1 ={E}=∗ repFrag γ i σ ∗ curFrag γ i cur idx ∗ exFrag γ i log (eut.set q (e + 1)) := by
  rw [epInv_unseal]; unfold epInvDef repFrag curFrag exFrag
  exact ep_execBumpB γ protoN E i σ cur idx log eut q e hE hi hq he hlog

end steps

end ghost

/-! ## What a replica id gets at registration -/

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]
variable [EpCfg]

/-- Replica `i`'s protocol start resources (for `Registry.lean`'s `repStart`, carried by the
registration exchange, with the framework's `repFwStart γ i`): its initial fragment, idle, its
executor's empty log, and the protocol invariant (persistent). -/
def epRepStart (γ : EpNames) (i : Nat) : IProp GF :=
  iprop(repFrag γ i (rsInit i) ∗ repIdle γ i ∗ exFrag γ i [] eutInit ∗ inv protoN (epInv γ))

end start

end Perennial.github_com.imdea_software.swiftpaxos_epaxos

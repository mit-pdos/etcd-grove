/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/Model/StepEpaxos.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

gryff-star (notes/epaxos-optimized-quorum-plan.md §13-14, G1.1): the EPaxos* commit path of
`examples/dsverify/gryff-star/src/gryff/epaxosrmwhandler.go` (Fig. 3 of Ryabinin, Gotsman, Sutra,
OPODIS'25), statement by statement: `HandleRMW`, `handlePropose`, `startPhase1`, `handlePreAccept`
(with `storeBase`), `handlePreAcceptReply` (EPaxos*'s fast rule, non-thrifty), `acceptAsLeader`,
`commitAsLeader`, `committedHere`, `handleAccept`, `handleAcceptReply`, `handleCommit`; and the part
of the recovery that `commitAsLeader` reaches, the wait of Fig. 5 l. 69-79 (`recoveryLB`, `endWait`,
`checkWaiting`). Not modelled: `maxSeq` (written, never read but by checkpointing), the stable store
(not durable: `recordInstanceMetadata`, `recordCommands`, `sync`), statistics (`happy`, `slow`,
`conflicted`, `Stats`), checkpointing (`DO_CHECKPOINTING` is false), the clients' "all clear" in
`commitAsLeader` (every command is a CAS: `NeedsWaitForExecute` holds, Dreply).

Commands carried by messages are checked to be CAS on key 0 (`cmdsOk`, else `never`).

Go's pointers: a handler that reads `inst := e.InstanceSpace[q][i]` and `lb := inst.lb` and writes
their fields is a read of `s.inst q i` and a `setInst` of the changed copy; a callee that re-reads
the instance (`acceptAsLeader`, `commitAsLeader`) is given the state after the caller's writes.
-/
module

public import GryffStar.Proof.gryff.Model.StepBase

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.model

variable [GrN]

/-! ## Helpers -/

/-- `state.Conflict(gamma, delta)`. -/
def Cmd.conflict (g d : Cmd) : Bool :=
  g.k == d.k && (g.op == opPUT || g.op == opCAS || d.op == opPUT || d.op == opCAS)

/-- `state.ConflictBatch(batch1, batch2)`. -/
def conflictBatch (a b : List Cmd) : Bool := a.any (fun x => b.any (fun y => Cmd.conflict x y))

/-- `isPreAccepted(status)`. -/
def isPreAccepted (st : w8) : Bool := st == St.PREACCEPTED || st == St.PREACCEPTED_EQ

/-- `abal(vbal)`: every initial ballot (and -1, none) is ballot 0. -/
def abal (vbal : w32) : w32 := if slt vbal 0 || isInitialBallot vbal then 0 else vbal

/-- `inDeps(deps, replica, instance)`: `instance <= deps[replica]`. -/
def inDeps (deps : Deps) (replica islot : w32) : Bool := sle islot (deps.at replica.toNat)

/-- `isNop(cmds)`: `cmds != nil && len(cmds) == 0`, read only on committed copies, whose commands
are never `nil` (`Copy`). -/
def isNop (cmds : List Cmd) : Bool := cmds.isEmpty

/-- The status is COMMITTED or EXECUTED. -/
def isDecided (st : w8) : Bool := st == St.COMMITTED || st == St.EXECUTED

/-- `newInstance(replica, instance, cmds, ballot, status, seq, deps, base, vbal)`: no initial
payload (`initCmds` nil, `initSeq` -1, `initDeps` `nilDeps()`), `waitingK` 0. -/
def newInstance (q i : w32) (cmds : List Cmd) (ballot : w32) (status : w8) (seq : w32) (deps : Deps)
    (base : ValTag) (vbal : w32) : Copy :=
  { cmds, ballot, status, seq, deps, base, lb := none, slot := i, leader := q, vbal,
    initCmds := none, initSeq := -1, initDeps := nilDeps, initBase := vt0, waitingK := 0 }

/-- `newInstanceDefault(replica, instance)`. -/
def newInstanceDefault (q i : w32) : Copy :=
  newInstance q i [] 0 St.NONE (-1) nilDeps vt0 (-1)

/-- `newLeaderBookkeeping(proposals, ballot)`. -/
def newLB (proposals : List Proposal) (ballot : w32) : LB :=
  { clientProposals := proposals, ballot, status := St.NONE, allEqual := true, preAcceptOKs := 0,
    preAcceptsSent := 0, acceptOKs := 0, cmds := [], seq := -1, deps := nilDeps, base := vt0,
    preparing := false, validating := false, waiting := false, prepareReplies := [], qSize := 0,
    rmax := 0, validateOKs := [], nValidateOKs := 0, inv := [], numReplicasExecuted := 0,
    repliedClient := false }

namespace RState
variable (s : RState)

/-- `if instance >= e.crtInstance[replica] { e.crtInstance[replica] = instance + 1 }`. -/
def raiseCrt (q i : w32) : RState := if sge i (s.crt q) then s.setCrt q (i + 1) else s

/-- The copy `(q, i)`, `newInstanceDefault` stored if it is nil. -/
def instOrDefault (q i : w32) : RState × Copy :=
  match s.inst q i with
  | some c => (s, c)
  | none => let c := newInstanceDefault q i; (s.setInst q i c, c)

/-- A write through `inst.lb` (no change if the copy or its bookkeeping is nil). -/
def modLB (q i : w32) (f : LB → LB) : RState :=
  match s.inst q i with
  | some c => s.setInst q i { c with lb := c.lb.map f }
  | none => s
end RState

/-- `storeBase(cmds, base)`: the base raised to this replica's store of the command's key (key 0)
if that is newer. -/
def storeBase (s : RState) (cmds : List Cmd) (base : ValTag) : ValTag :=
  if cmds.isEmpty then base
  else if s.tag.gt base.t then s.storeVT
  else base

/-! ## Phase 1 at the leader -/

/-- `startPhase1(replica, instance, ballot, proposals, cmds, batchSize)` (Fig. 3 l. 8-10; `batchSize`
is read only by statistics): the leader's own vote, the initial attributes, its bookkeeping at
`ballot`, `bcastPreAccept` (which records `preAcceptsSent`: N - 1, every peer alive, not thrifty). -/
def startPhase1 (s : RState) (replica islot ballot : w32) (proposals : List Proposal)
    (cmds : List Cmd) : StepRes := do
  let some (seq, deps, _) := updateAttributes s cmds 0 nilDeps replica
    | dead -- dead: see updateAttributes
  let some _c0 := cmds.head?
    | dead -- dead: `cmds[0]`: a batch has its first proposal
  let base := s.storeVT -- `{GetCurrentValue(cmds[0].K), *GetStoreMetadata(cmds[0].K).Tag}`
  if !inBox replica islot then
    dead -- dead: a new instance's slot is below 2^21 (budget)
  let lb : LB := { newLB proposals ballot with
    status := St.PREACCEPTED, cmds, seq, deps, base }
  let c : Copy := { newInstance replica islot cmds ballot St.PREACCEPTED seq deps base ballot with
    initCmds := some cmds, initSeq := seq, initDeps := deps, initBase := base, lb := some lb }
  let s := s.setInst replica islot c
  let s := updateConflicts s cmds replica islot seq
  let some outs := bcastPreAccept s replica islot ballot cmds seq deps base
    | dead -- dead: the peers are valid
  let s := s.modLB replica islot (fun lb => { lb with preAcceptsSent := iw (outs.length) })
  return (s, outs)

/-- Slot `(q, i)` holds a committed or executed copy (H2b-R2's guard in `handlePropose`). -/
def slotDecided (s : RState) (q i : w32) : Bool :=
  match s.inst q i with
  | some c => c.status == St.COMMITTED || c.status == St.EXECUTED
  | none => false

/-- `handlePropose(propose)`'s body after its guards: a batch of `len(ProposeChan) + 1`
proposals (at most `MAX_BATCH`), the later ones taken from `ProposeChan` (oldest first). -/
def handleProposeBody (s : RState) (p : Proposal) : StepRes := do
  let b : w64 := BitVec.ofNat 64 (s.proposeQ.length + 1)
  let batchSize : w64 := if sgt b MAX_BATCH then MAX_BATCH else b
  let instNo := s.crt s.id
  let s := s.setCrt s.id (instNo + 1)
  let taken := s.proposeQ.take (batchSize.toNat - 1)
  let s := { s with proposeQ := s.proposeQ.drop (batchSize.toNat - 1) }
  let proposals := p :: taken
  startPhase1 s s.id instNo 0 proposals (proposals.map Proposal.cmd)

/-- `handlePropose(propose)`: `handleProposeBody` behind two `dead` guards (H2b-R2, H2b-R3). -/
def handlePropose (s : RState) (p : Proposal) : StepRes := do
  if s.proposeQ.length + 1 ≥ 2 ^ 63 then
    dead -- dead (H2b-R3): `len(ProposeChan) + 1` overflows `int`; `ProposeChan` holds only
         -- re-proposals, bounded by the budget
  if slotDecided s s.id (s.crt s.id) then
    dead -- dead (H2b-R2): the new proposal's slot `(Id, crtInstance[Id])` holds a committed or
         -- executed copy; own-row copies at or above `crtInstance[Id]` are bare NONE copies
  handleProposeBody s p

/-- A successful `handlePropose` passed its guards and is its body. -/
theorem handlePropose_ok {s : RState} {p : Proposal} {r : RState × List Out}
    (h : handlePropose s p = .ok r) :
    s.proposeQ.length + 1 < 2 ^ 63 ∧ slotDecided s s.id (s.crt s.id) = false ∧
      handleProposeBody s p = .ok r := by
  unfold handlePropose at h
  by_cases h1 : s.proposeQ.length + 1 ≥ 2 ^ 63
  · simp [h1] at h; cases h
  simp only [h1, ite_false] at h
  by_cases h2 : slotDecided s s.id (s.crt s.id) = true
  · simp [h2] at h; cases h
  simp only [h2, Bool.false_eq_true, ite_false] at h
  exact ⟨by omega, by simpa using h2, h⟩

/-- The client's RMW (`rmwChan` → `HandleRMW`): a proposal of `Command{CAS, K, NewValue,
OldValue}`, command id `RequestId`, writer `GetClientWriter(ClientId)`. `D` is not read by
`HandleRMW`; the guard asks for the system's shape (key 0, no dependency: `D.Key < 0`, Go's own
test, a client id ≥ 0), the budget and a fresh (client id, request id) here (`RState.used`). -/
def stepClientRMW (s : RState) (rid cid : w32) (k : w64) (d : Dep) (oldV newV : w64) :
    StepRes := do
  if !(k == 0 && slt d.key 0 && sge cid 0) then never
  if s.nReqs ≥ 1048576 then disabled
  if (cid, rid) ∈ s.used then disabled -- ghost guard: a fresh (client id, request id) here
  let s := { s with nReqs := s.nReqs + 1, used := (cid, rid) :: s.used }
  handlePropose s { cmdId := rid, client := cid, cmd := { op := opCAS, k, v := newV, oldV } }

/-! ## PreAccept (Fig. 3 l. 11-18) -/

/-- `handlePreAccept(preAccept)`: pre the message's ballot initial, `bal` initial, status NONE
(else no reply, after `crtInstance` and a default copy); records `cmd`, `initCmd`, `initDep` and
`dep` = D plus the known conflicts, the base raised to the store (`storeBase`). -/
def stepPreAccept (s : RState) (m : PreAcceptM) : StepRes := do
  if !cmdsOk m.cmds then never
  if !inBox m.replica m.inst then
    dead -- dead: PreAccepts are for instances of the instance space
  let s := s.raiseCrt m.replica m.inst
  let (s, inst) := s.instOrDefault m.replica m.inst
  if !isInitialBallot m.ballot || !isInitialBallot inst.ballot || inst.status != St.NONE then
    return (s, [])
  let some (seq, deps, _) := updateAttributes s m.cmds m.seq m.deps m.replica
    | dead -- dead: see updateAttributes
  let base := storeBase s m.cmds m.base
  let status := if seq == m.seq && depsEqual deps m.deps && base == m.base then St.PREACCEPTED_EQ
                else St.PREACCEPTED
  let inst := { inst with cmds := m.cmds, initCmds := some m.cmds, initSeq := m.seq,
                          initDeps := m.deps, initBase := m.base, seq, deps, base,
                          ballot := m.ballot, vbal := m.ballot, status }
  let s := s.setInst m.replica m.inst inst
  let s := updateConflicts s m.cmds m.replica m.inst m.seq
  let r : PreAcceptReplyM :=
    { replica := m.replica, inst := m.inst, ok := TRUE, ballot := inst.ballot, seq, deps, base }
  let some o := sendPeer s m.leaderId (.preAcceptReply r)
    | dead -- dead: PreAccepts come from peers
  return (s, [o])

/-! ## The leader's Accept and Commit -/

/-- `acceptAsLeader(replica, instance, cmds, seq, deps, base)` ("send Accept(b, id, c, D) to all"
at the leader's ballot b; the leader accepts at once). -/
def acceptAsLeader (s : RState) (q i : w32) (cmds : List Cmd) (seq : w32) (deps : Deps)
    (base : ValTag) : StepRes := do
  let some c := s.inst q i | dead -- dead: called on the copy the caller just read
  let some lb := c.lb | dead -- dead: called by the instance's leader, which has its bookkeeping
  let lb := { lb with preparing := false, validating := false, waiting := false,
                      status := St.ACCEPTED, acceptOKs := 0, cmds, seq, deps, base }
  let c := { c with lb := some lb, cmds, seq, deps, base, ballot := lb.ballot, vbal := lb.ballot,
                    status := St.ACCEPTED }
  let s := (s.setInst q i c).raiseCrt q i
  let s := updateConflicts s cmds q i seq
  let some outs := bcastAccept s q i lb.ballot cmds seq deps base | dead -- dead: peers
  return (s, outs)

/-- `acceptNop(replica, instance)`: Accept of the no-op (no command, no dependency, the zero base). -/
def acceptNop (s : RState) (q i : w32) : StepRes :=
  acceptAsLeader s q i [] 0 nilDeps vt0

/-- `committedHere(inst, replica)`: the committed prefix of the row, and, at the instance's initial
leader, the resubmission of its client proposals if it was committed as a no-op (Fig. 8 l. 91-92). -/
def committedHere (s : RState) (q i : w32) : Option RState := do
  let s ← updateCommitted s q
  match s.inst q i with
  | some c =>
    match c.lb with
    | some lb =>
      if q = s.id ∧ isNop c.cmds ∧ lb.clientProposals ≠ [] then
        let s := { s with proposeQ := s.proposeQ ++ lb.clientProposals }
        return s.setInst q i { c with lb := some { lb with clientProposals := [] } }
      else return s
    | none => return s
  | none => return s

/-- `commitAsLeader(replica, instance)` up to its final `checkWaiting()`: the leader's (c, D)
(`lb`'s) committed here, `committedHere`, `bcastCommit`. -/
def commitAsLeader0 (s : RState) (q i : w32) : StepRes := do
  let some c := s.inst q i | dead -- dead: called on the copy the caller just read
  let some lb := c.lb | dead -- dead: called by the instance's leader, which has its bookkeeping
  let lb := { lb with preparing := false, validating := false, waiting := false,
                      status := St.COMMITTED }
  let c := { c with lb := some lb, cmds := lb.cmds, seq := lb.seq, deps := lb.deps,
                    base := lb.base, ballot := lb.ballot, vbal := lb.ballot, status := St.COMMITTED }
  let s := (s.setInst q i c).raiseCrt q i
  let s := updateConflicts s c.cmds q i c.seq
  let some s := committedHere s q i | dead -- dead: see updateCommitted
  let some outs := bcastCommit s q i c.cmds c.seq c.deps c.base | dead -- dead: peers
  return (s, outs)

/-! ## The wait (Fig. 5 l. 69-79) -/

/-- `recoveryLB(replica, instance, b)`: the bookkeeping of a recovery of `(q, i)` that this replica
leads at ballot `b` and may continue; one overtaken (a higher promise, or the instance committed
here) has its three flags cleared. -/
def recoveryLB (s : RState) (q i b : w32) : Except Fail (RState × Option LB) := do
  if !inBox q i then dead -- dead: replies and waits name instances of the instance space
  let some c := s.inst q i | return (s, none)
  let some lb := c.lb | return (s, none)
  if lb.ballot ≠ b ∨ isInitialBallot b then return (s, none)
  if sgt c.ballot lb.ballot ∨ isDecided c.status then
    let lb := { lb with preparing := false, validating := false, waiting := false }
    return (s.setInst q i { c with lb := some lb }, none)
  return (s, some lb)

/-- `endWait`'s l. 70 loop over I (in order): `some true` if an instance of I committed here is
not a no-op and does not depend on `(q, i)` (the loop returns there), else `some allResolved`. -/
def endWait70 (s : RState) (q i : w32) :
    List (w32 × w32 × w32) → Bool → Except Fail (Bool × Bool)
  | [], all => return (false, all)
  | (oq, oi, _) :: rest, all => do
    if !inBox oq oi then
      dead -- dead: I holds the instances `invalidating` found, of the instance space
    match s.inst oq oi with
    | none => endWait70 s q i rest false
    | some o =>
      if !isDecided o.status then endWait70 s q i rest false
      else if !isNop o.cmds && !inDeps o.deps q i then return (true, all)
      else endWait70 s q i rest all

/-- `endWait`'s l. 74 loop: an instance of I whose `waitingK` exceeds n - f - e. -/
def endWait74 (s : RState) : List (w32 × w32 × w32) → Except Fail Bool
  | [] => return false
  | (oq, oi, _) :: rest => do
    if !inBox oq oi then dead -- dead: see endWait70
    match s.inst oq oi with
    | some o =>
      if sint.Z o.waitingK > ((slowQuorum : Nat) : Int) - fastE then return true
      else endWait74 s rest
    | none => endWait74 s rest

/-- `endWait(replica, instance)`: `none` if no case of the wait holds (no change), else the step
it takes, in the code's order (l. 76-79, 70-71, 72-73, 74-75). `cw` is the `checkWaiting()` that
`commitAsLeader` ends with (one level of fuel down). -/
def endWait (cw : RState → StepRes) (s : RState) (q i : w32) :
    Except Fail (Option (RState × List Out)) := do
  let some c := s.inst q i | dead -- dead: checkWaiting read the copy
  let some lb := c.lb | dead -- dead: checkWaiting read its bookkeeping
  -- l. 76-79: a RecoverOK beyond the quorum
  match (lb.prepareReplies.drop lb.qSize.toNat).find? (fun x =>
      isDecided x.status || x.status == St.ACCEPTED || x.acceptorId == q) with
  | some x =>
    if isDecided x.status then
      let s := s.modLB q i (fun lb => { lb with cmds := x.cmds, seq := x.seq, deps := x.deps,
                                                base := x.base })
      let (s, o1) ← commitAsLeader0 s q i
      let (s, o2) ← cw s
      return some (s, o1 ++ o2)
    else if x.status == St.ACCEPTED then
      return some (← acceptAsLeader s q i x.cmds x.seq x.deps x.base)
    else
      return some (← acceptNop s q i)
  | none =>
    let (found, allResolved) ← endWait70 s q i lb.inv true
    if found then return some (← acceptNop s q i)
    if allResolved then return some (← acceptAsLeader s q i lb.cmds lb.seq lb.deps lb.base)
    if ← endWait74 s lb.inv then return some (← acceptNop s q i)
    return none

/-- One pass of `checkWaiting`'s loop over the list `L` (`e.waitingRecoveries` when the pass
began): the state, the outputs, `still` and `progress`. -/
def checkWaitingPass (cw : RState → StepRes) :
    RState → List (w32 × w32) → Except Fail (RState × List Out × List (w32 × w32) × Bool)
  | s, [] => return (s, [], [], false)
  | s, (q, i) :: rest => do
    if !inBox q i then dead -- dead: waitingRecoveries holds instances of the instance space
    let some c := s.inst q i | dead -- dead: a waiting recovery's copy exists
    let next (s : RState) (outs : List Out) (keep : Bool) (pr : Bool) :
        Except Fail (RState × List Out × List (w32 × w32) × Bool) := do
      let (s, o, still, p) ← checkWaitingPass cw s rest
      return (s, outs ++ o, (if keep then [(q, i)] else []) ++ still, pr || p)
    match c.lb with
    | none => next s [] false true
    | some lb =>
      if !lb.waiting then next s [] false true else
      let (s, r) ← recoveryLB s q i lb.ballot
      match r with
      | none => next s [] false true
      | some _ =>
        match ← endWait cw s q i with
        | some (s, o) => next s o false true
        | none => next s [] true false

/-- `checkWaiting()` with fuel: passes until one makes no progress; `endWait`'s nested
`checkWaiting()` (through `commitAsLeader`) runs with one less. Out of fuel is `dead` (the Go
loop ends: G1.2's totality shows `checkWaiting`'s fuel suffices). -/
def checkWaitingF : Nat → RState → StepRes
  | 0, _ => dead -- dead: the fuel `checkWaiting` gives suffices (G1.2)
  | f + 1, s => do
    let (s, outs, still, progress) ← checkWaitingPass (checkWaitingF f) s s.waitingRecoveries
    let s := { s with waitingRecoveries := still }
    if progress then
      let (s, o2) ← checkWaitingF f s
      return (s, outs ++ o2)
    else return (s, outs)

/-- `checkWaiting()`: fuel `(L + 1)^2 + 1`, `L` the number of waiting recoveries (each progress
ends a recovery's wait or drops an entry; nesting is at most one level per recovery). -/
def checkWaiting (s : RState) : StepRes :=
  checkWaitingF ((s.waitingRecoveries.length + 1) ^ 2 + 1) s

/-- `commitAsLeader(replica, instance)`: `commitAsLeader0`, then `checkWaiting()`. -/
def commitAsLeader (s : RState) (q i : w32) : StepRes := do
  let (s, o1) ← commitAsLeader0 s q i
  let (s, o2) ← checkWaiting s
  return (s, o1 ++ o2)

/-! ## PreAcceptOK (Fig. 3 l. 19-25) -/

/-- `handlePreAcceptReply(pareply)`: pre the bookkeeping's ballot initial and status PREACCEPTED,
`bal` = its ballot, the copy pre-accepted, the reply of that ballot and OK. Fast path (l. 22-23):
`fastPathQuorum() - 1` votes, every one equal to the initial attributes (seq, deps, base). Slow path
(l. 24-25): `slowQuorum() - 1` votes and either a vote differs or every PreAccept sent is answered;
the union of the votes. -/
def stepPreAcceptReply (s : RState) (m : PreAcceptReplyM) : StepRes := do
  if !inBox m.replica m.inst then dead -- dead: a reply to this replica's PreAccept
  let some c := s.inst m.replica m.inst | return (s, [])
  let some lb := c.lb | return (s, [])
  if !isInitialBallot lb.ballot || lb.status != St.PREACCEPTED then return (s, [])
  if c.ballot != lb.ballot || !isPreAccepted c.status then return (s, [])
  if m.ballot != lb.ballot || m.ok == FALSE then return (s, [])
  let lb := { lb with preAcceptOKs := lb.preAcceptOKs + 1 }
  let equal := m.seq == c.initSeq && depsEqual m.deps c.initDeps && m.base == c.initBase
  let lb := if equal then lb else { lb with allEqual := false }
  let (seq, deps, _) := mergeAttributes s lb.seq lb.deps m.seq m.deps
  let lb := { lb with seq, deps }
  let lb := if m.base.t.gt lb.base.t then { lb with base := m.base } else lb
  let fastPossible := lb.allEqual && sge lb.preAcceptsSent (iw fastPathQuorum - 1)
  let s := s.setInst m.replica m.inst { c with lb := some lb }
  if lb.allEqual && sge lb.preAcceptOKs (iw fastPathQuorum - 1) then
    -- l. 23: Commit(0, id, cmd[id], D), D the initial attributes
    let s := s.modLB m.replica m.inst (fun lb => { lb with seq := c.initSeq, deps := c.initDeps,
                                                           base := c.initBase })
    commitAsLeader s m.replica m.inst
  else if sge lb.preAcceptOKs (iw slowQuorum - 1) &&
      (!fastPossible || sge lb.preAcceptOKs lb.preAcceptsSent) then
    -- l. 25: Accept(0, id, cmd[id], D), D the union of the votes
    acceptAsLeader s m.replica m.inst lb.cmds lb.seq lb.deps lb.base
  else
    return (s, [])

/-! ## Accept (Fig. 3 l. 26-36) and Commit (l. 37-42) -/

/-- `handleAccept(accept)`: pre `bal <= b`; a committed copy is final (no reply); a lower ballot
gets a FALSE reply. -/
def stepAccept (s : RState) (m : EAcceptM) : StepRes := do
  if !cmdsOk m.cmds then never
  if !inBox m.replica m.inst then dead -- dead: Accepts are for instances of the instance space
  if let some c := s.inst m.replica m.inst then
    if isDecided c.status then return (s, [])
  let s := s.raiseCrt m.replica m.inst
  let (s, c) := s.instOrDefault m.replica m.inst
  if slt m.ballot c.ballot then
    let r : AcceptReplyM := { replica := m.replica, inst := m.inst, ok := FALSE, ballot := c.ballot }
    let some o := sendPeer s m.leaderId (.acceptReply r) | dead -- dead: Accepts come from peers
    return (s, [o])
  let s := s.setInst m.replica m.inst
    { c with status := St.ACCEPTED, ballot := m.ballot, vbal := m.ballot, cmds := m.cmds,
             seq := m.seq, deps := m.deps, base := m.base }
  let s := updateConflicts s m.cmds m.replica m.inst m.seq
  let r : AcceptReplyM := { replica := m.replica, inst := m.inst, ok := TRUE, ballot := m.ballot }
  let some o := sendPeer s m.leaderId (.acceptReply r) | dead -- dead: Accepts come from peers
  return (s, [o])

/-- `handleAcceptReply(areply)`: pre the bookkeeping and the copy ACCEPTED at the bookkeeping's
ballot, the reply of that ballot and OK; commits once `acceptOKs + 1 >= slowQuorum()`. -/
def stepAcceptReply (s : RState) (m : AcceptReplyM) : StepRes := do
  if !inBox m.replica m.inst then dead -- dead: a reply to this replica's Accept
  let some c := s.inst m.replica m.inst | return (s, [])
  let some lb := c.lb | return (s, [])
  if lb.status != St.ACCEPTED || c.status != St.ACCEPTED then return (s, [])
  if c.ballot != lb.ballot || m.ballot != lb.ballot || m.ok == FALSE then return (s, [])
  let lb := { lb with acceptOKs := lb.acceptOKs + 1 }
  let s := s.setInst m.replica m.inst { c with lb := some lb }
  if sge (lb.acceptOKs + 1) (iw slowQuorum) then
    commitAsLeader s m.replica m.inst
  else
    return (s, [])

/-- `handleCommit(commit)`: a committed (or executed) copy is final; else the copy takes the
committed value (a nil copy is created with `vbal` 0), its bookkeeping's status COMMITTED,
`committedHere`, `checkWaiting()`. -/
def stepCommit (s : RState) (m : ECommitM) : StepRes := do
  if !cmdsOk m.cmds then never
  if !inBox m.replica m.inst then dead -- dead: Commits are for instances of the instance space
  let s := s.raiseCrt m.replica m.inst
  if let some c := s.inst m.replica m.inst then
    if isDecided c.status then return (s, [])
  let c : Copy := match s.inst m.replica m.inst with
    | some c => c
    | none => { newInstanceDefault m.replica m.inst with vbal := 0 }
  let c := { c with cmds := m.cmds, seq := m.seq, deps := m.deps, base := m.base,
                    status := St.COMMITTED, lb := c.lb.map (fun lb => { lb with status := St.COMMITTED }) }
  let s := s.setInst m.replica m.inst c
  let s := updateConflicts s m.cmds m.replica m.inst m.seq
  let some s := committedHere s m.replica m.inst | dead -- dead: see updateCommitted
  checkWaiting s

end Perennial.gryff.model

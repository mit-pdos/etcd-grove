/-
Ported from dsverify-lab examples/gryff/proof/GryffProof/Model/StepRecovery.lean (run gryff-bump-1, lab master 915f964; notes/dsv-gryff.md).

gryff-star (notes/epaxos-optimized-quorum-plan.md §13-14, G1.1): EPaxos*'s recovery (Fig. 5 of
Ryabinin, Gotsman, Sutra, OPODIS'25) as `examples/dsverify/gryff-star/src/gryff/epaxosrmwhandler.go`
runs it, statement by statement: `recoverOK`, `startRecoveryForInstance` (the recovery trigger, a
free event), `handlePrepare`, `handlePrepareReply`, `inQuorum`, `recoverFromQuorum`, `validateHere`,
`invalidating`, `handleValidate`, `handleValidateOK`, `addInvalidating`, `handleWaiting`. The wait
(`checkWaiting`, `endWait`) is in `StepEpaxos.lean`, as `commitAsLeader` ends with it.
-/
module

public import GryffStar.Proof.gryff.Model.StepEpaxos

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.model

variable [GrN]

/-- `recoverOK(inst, replica, instance)`: this replica's RecoverOK(b, id, abal, cmd, dep,
initDep, phase) for its copy `c` (VBallot the copy's `vbal`; `abal` is the reader's). -/
def recoverOK (s : RState) (c : Copy) (q i : w32) : PrepareReplyM :=
  { acceptorId := s.id, replica := q, inst := i, ok := TRUE, ballot := c.ballot, vbal := c.vbal,
    status := c.status, cmds := c.cmds, seq := c.seq, deps := c.deps, base := c.base,
    initSeq := c.initSeq, initDeps := c.initDeps, initBase := c.initBase }

/-- The recovery trigger `(q, i)` (`instancesToRecover` → `startRecoveryForInstance(q, i)`, Fig. 5
l. 43-45). Its guard: `q` a row, `0 ≤ i < crtInstance[q]` (the executor asks only for such
instances; the run loop handles the request later, when `crtInstance[q]` can only be larger). A
ballot owned by this replica above `bal`, joined at once; its own RecoverOK is the first reply;
Recover to every peer. -/
def stepRecover (s : RState) (q i : w32) : StepRes := do
  if !(rowOk q && sle 0 i && slt i (s.crt q)) then disabled
  if !inBox q i then dead -- dead: crtInstance[q] ≤ 2^21 (budget)
  if let some c := s.inst q i then
    if isDecided c.status then
      return (s, []) -- fix (G21)
  if let some c := s.inst q i then
    if sge (c.ballot.sshiftRight 4) maxBallotHi then
      return (s, []) -- fix (G39)
  let (s, c) := s.instOrDefault q i
  let s := s.raiseCrt q i
  let proposals := match c.lb with
    | some lb => lb.clientProposals
    | none => []
  let lb := newLB proposals (makeBallotLargerThan s.id c.ballot)
  let c := { c with lb := some lb, ballot := lb.ballot }
  let lb := { lb with prepareReplies := [recoverOK s c q i], preparing := true }
  let c := { c with lb := some lb }
  let s := s.setInst q i c
  let some outs := bcastPrepare s q i lb.ballot | dead -- dead: peers
  return (s, outs)

/-- `handlePrepare(prepare)` (Fig. 5 l. 46-49): pre `bal < b`, else no reply; joins `b`, answers
RecoverOK. -/
def stepPrepare (s : RState) (m : PrepareM) : StepRes := do
  if !inBox m.replica m.inst then dead -- dead: Prepares are for instances of the instance space
  let (s, c) := s.instOrDefault m.replica m.inst
  let s := s.raiseCrt m.replica m.inst
  if sle m.ballot c.ballot then return (s, [])
  let c := { c with ballot := m.ballot }
  let s := s.setInst m.replica m.inst c
  let some o := sendPeer s m.leaderId (.prepareReply (recoverOK s c m.replica m.inst))
    | dead -- dead: Prepares come from peers
  return (s, [o])

/-- `lb.inQuorum(q)`: `q` answered among the first `qSize` RecoverOKs. -/
def LB.inQuorum (lb : LB) (q : w32) : Bool :=
  (lb.prepareReplies.take lb.qSize.toNat).any (fun x => x.acceptorId == q)

/-! ## Validation (Fig. 5 l. 81-87) -/

/-- The instances `i` of row `q` that `invalidating`'s inner loop visits: from `deps[q] + 1` while
`i < crtInstance[q]` and `i < len(InstanceSpace[q])` (2^21), in order (`i++` never overflows:
`i < crtInstance[q]`). -/
def invRange (s : RState) (deps : Deps) (q : Nat) : List w32 :=
  let lo : Int := sint.Z (deps.at q + 1)
  let hi : Int := min (sint.Z (s.crt (BitVec.ofNat 32 q))) SLOTS
  (List.range (hi - lo).toNat).map (fun k : Nat => BitVec.ofInt 32 (lo + (k : Int)))

/-- `invalidating`'s test of instance `other` (Fig. 5 l. 86, I over deps only): committed here,
not a no-op, conflicting with `cmds` and not depending on the instance; otherwise its initial
payload known, conflicting, its initial dependencies without the instance. -/
def invalidates (other : Copy) (replica islot : w32) (cmds : List Cmd) : Bool :=
  if isDecided other.status then
    !other.cmds.isEmpty && conflictBatch other.cmds cmds && !inDeps other.deps replica islot
  else
    match other.initCmds with
    | some ic => conflictBatch ic cmds && !inDeps other.initDeps replica islot
    | none => false

/-- `invalidating(reply, replica, instance, cmds, deps)`: the set I, as the entries it appends
(row by row, in order), each with the instance's status (`int32(other.Status)`). -/
def invalidating (s : RState) (replica islot : w32) (cmds : List Cmd) (deps : Deps) :
    List (w32 × w32 × w32) :=
  replicaNats.flatMap (fun q =>
    (invRange s deps q).filterMap (fun i =>
      let qw : w32 := BitVec.ofNat 32 q
      if slt i 0 || (qw == replica && i == islot) then none
      else match s.inst qw i with
        | none => none
        | some other =>
          if invalidates other replica islot cmds then some (qw, i, other.status.signExtend 32)
          else none))

/-- `validateHere(inst, replica, instance, ballot, cmds, seq, deps, base)` (Fig. 5 l. 83-86), on
the copy `(replica, instance)`: its ValidateOK (I computed first), `cmd` set unless the copy is
committed here (departure 3), `initCmd`/`initDep` set, `crtInstance`, the payload registered. -/
def validateHere (s : RState) (replica islot ballot : w32) (cmds : List Cmd) (seq : w32)
    (deps : Deps) (base : ValTag) : Except Fail (RState × ValidateOKM) := do
  let inv := invalidating s replica islot cmds deps
  let reply : ValidateOKM :=
    { acceptorId := s.id, replica, inst := islot, ballot, iReplica := inv.map (·.1),
      iInstance := inv.map (·.2.1), iStatus := inv.map (·.2.2) }
  let some c := s.inst replica islot | dead -- dead: the callers read the copy
  let c := if isDecided c.status then c else { c with cmds }
  let c := { c with initCmds := some cmds, initSeq := seq, initDeps := deps, initBase := base }
  let s := (s.setInst replica islot c).raiseCrt replica islot
  let s := updateConflicts s cmds replica islot seq
  return (s, reply)

/-- `addInvalidating`'s loop: the first entry of `(q, i)` takes the higher status; appended if
there is none. -/
def addInv (q i st : w32) : List (w32 × w32 × w32) → List (w32 × w32 × w32)
  | [] => [(q, i, st)]
  | e :: rest =>
    if e.1 == q && e.2.1 == i then (if sgt st e.2.2 then (e.1, e.2.1, st) else e) :: rest
    else e :: addInv q i st rest

/-- `lb.addInvalidating(q, i, status)`: once, with the highest status reported. -/
def LB.addInvalidating (lb : LB) (q i st : w32) : LB := { lb with inv := addInv q i st lb.inv }

/-- `handleValidateOK(vok)` (Fig. 5 l. 61-68): one ValidateOK per member of Q; once all are in,
l. 63-64 (I empty: Accept), l. 65-66 (an instance of I committed, or Lemma 11's case: Nop), or
l. 68-69 (Waiting(id, |R_max|) to every peer and to itself, then the wait). -/
def stepValidateOK (s : RState) (m : ValidateOKM) : StepRes := do
  let (s, r) ← recoveryLB s m.replica m.inst m.ballot
  let some lb := r | return (s, [])
  if !lb.validating then return (s, [])
  if slt m.acceptorId 0 || sge m.acceptorId (BitVec.ofNat 32 nR) || !lb.inQuorum m.acceptorId ||
      lb.validateOKs.getD m.acceptorId.toNat false then
    return (s, [])
  let lb := { lb with validateOKs := lb.validateOKs.set m.acceptorId.toNat true,
                      nValidateOKs := lb.nValidateOKs + 1 }
  let lb := ((m.iReplica.zip (m.iInstance.zip m.iStatus))).foldl
    (fun lb e => lb.addInvalidating e.1 e.2.1 e.2.2) lb
  let q := m.replica
  let i := m.inst
  if slt lb.nValidateOKs lb.qSize then
    return (s.modLB q i (fun _ => lb), [])
  let lb := { lb with validating := false }
  let s := s.modLB q i (fun _ => lb)
  if lb.inv.isEmpty then
    -- l. 63-64
    return ← acceptAsLeader s q i lb.cmds lb.seq lb.deps lb.base
  let anyCommitted := lb.inv.any (fun e => sge e.2.2 (St.COMMITTED.signExtend 32))
  let coordOutside := lb.inv.any (fun e => !lb.inQuorum e.1)
  if anyCommitted || (lb.rmax == lb.qSize - iw fastE && coordOutside) then
    -- l. 65-66
    return ← acceptNop s q i
  -- l. 68-69
  let lb := { lb with waiting := true }
  let s := s.modLB q i (fun _ => lb)
  let w : WaitingM := { replica := q, inst := i, k := lb.rmax.setWidth 32 }
  let some c := s.inst q i | dead -- dead: recoveryLB read the copy
  let s := if sgt w.k c.waitingK then s.setInst q i { c with waitingK := w.k } else s
  let some outs := bcastIds s (.waiting w) | dead -- dead: peers
  let s := { s with waitingRecoveries := s.waitingRecoveries ++ [(q, i)] }
  let (s, o2) ← checkWaiting s
  return (s, outs ++ o2)

/-- `handleValidate(v)` (Fig. 5 l. 81-87): pre `bal = b` (no reply otherwise); ValidateOK to the
coordinator. -/
def stepValidate (s : RState) (m : ValidateM) : StepRes := do
  if !cmdsOk m.cmds then never
  if !inBox m.replica m.inst then dead -- dead: Validates are for instances of the instance space
  let some c := s.inst m.replica m.inst | return (s, [])
  if c.ballot != m.ballot then return (s, [])
  let (s, r) ← validateHere s m.replica m.inst m.ballot m.cmds m.seq m.deps m.base
  let some o := sendPeer s m.leaderId (.validateOK r) | dead -- dead: Validates come from peers
  return (s, [o])

/-! ## The decision over the quorum (Fig. 5 l. 50-60, 80) -/

/-- `recoverFromQuorum(replica, instance)` (l. 52-60 and 80) over Q (the first `qSize` replies):
l. 54 (a reply committed at `b_max`: Commit), l. 55 (accepted: Accept), l. 56 (the initial leader in
Q: Nop), l. 57-58 (R, the replies pre-accepted with their initial attributes; l. 80, Nop, if R is
empty or `|R| < |Q| - e`), l. 59-60 (Validate to Q, this replica's own ValidateOK at once). -/
def recoverFromQuorum (s : RState) (q i : w32) : StepRes := do
  let some c := s.inst q i | dead -- dead: handlePrepareReply read the copy
  let some lb := c.lb | dead -- dead: and its bookkeeping
  let Q := lb.prepareReplies.take lb.qSize.toNat
  let bmax : w32 := Q.foldl (fun b x => if sgt (abal x.vbal) b then abal x.vbal else b) 0
  let U := Q.filter (fun x => abal x.vbal == bmax)
  if let some x := U.find? (fun x => isDecided x.status) then
    -- l. 54
    let s := s.modLB q i (fun lb => { lb with cmds := x.cmds, seq := x.seq, deps := x.deps,
                                              base := x.base })
    return ← commitAsLeader s q i
  if let some x := U.find? (fun x => x.status == St.ACCEPTED) then
    -- l. 55
    return ← acceptAsLeader s q i x.cmds x.seq x.deps x.base
  if lb.inQuorum q then
    -- l. 56
    return ← acceptNop s q i
  -- l. 57-58
  let R := Q.filter (fun x => isPreAccepted x.status && x.seq == x.initSeq &&
    depsEqual x.deps x.initDeps && x.base == x.initBase)
  let rmax : w64 := iw R.length
  let some chosen := R.head? | acceptNop s q i -- l. 80
  if slt rmax (lb.qSize - iw fastE) then
    return ← acceptNop s q i -- l. 80
  -- l. 59-61
  let lb := { lb with rmax, cmds := chosen.cmds, seq := chosen.seq, deps := chosen.deps,
                      base := chosen.base, validating := true,
                      validateOKs := List.replicate nR false, nValidateOKs := 0, inv := [] }
  let s := s.modLB q i (fun _ => lb)
  let (s, own) ← validateHere s q i lb.ballot lb.cmds lb.seq lb.deps lb.base
  let v : ValidateM := { leaderId := s.id, replica := q, inst := i, ballot := lb.ballot,
                         cmds := lb.cmds, seq := lb.seq, deps := lb.deps, base := lb.base }
  let some outs := (Q.filter (fun x => x.acceptorId != s.id)).mapM
      (fun x => sendPeer s x.acceptorId (.validate v))
    | dead -- dead: the acceptors of Q are replica ids
  let (s, o2) ← stepValidateOK s own
  return (s, outs ++ o2)

/-- `handlePrepareReply(preply)` (Fig. 5 l. 50-51): a RecoverOK of a live recovery at its ballot,
from an acceptor not yet heard from, is kept; during the wait it may end it (l. 76); the first
`slowQuorum()` make Q, then `recoverFromQuorum`, then `checkWaiting()`. -/
def stepPrepareReply (s : RState) (m : PrepareReplyM) : StepRes := do
  if !cmdsOk m.cmds then never
  let (s, r) ← recoveryLB s m.replica m.inst m.ballot
  let some lb := r | return (s, [])
  if m.ok == FALSE then return (s, [])
  if !lb.preparing && !lb.validating && !lb.waiting then return (s, [])
  if lb.prepareReplies.any (fun x => x.acceptorId == m.acceptorId) then return (s, [])
  let lb := { lb with prepareReplies := lb.prepareReplies ++ [m] }
  let s := s.modLB m.replica m.inst (fun _ => lb)
  if lb.waiting then return ← checkWaiting s
  if !lb.preparing || lb.prepareReplies.length < slowQuorum then return (s, [])
  let s := s.modLB m.replica m.inst (fun lb =>
    { lb with preparing := false, qSize := iw lb.prepareReplies.length })
  let (s, o1) ← recoverFromQuorum s m.replica m.inst
  let (s, o2) ← checkWaiting s
  return (s, o1 ++ o2)

/-- `handleWaiting(w)`: the largest k received for the instance (a nil copy is created), then
`checkWaiting()`; a Waiting outside the instance space is ignored. -/
def stepWaiting (s : RState) (m : WaitingM) : StepRes := do
  if !inBox m.replica m.inst then return (s, [])
  let (s, c) := s.instOrDefault m.replica m.inst
  let s := if sgt m.k c.waitingK then s.setInst m.replica m.inst { c with waitingK := m.k } else s
  checkWaiting s

end Perennial.gryff.model

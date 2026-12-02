/-
The EPaxos* model (milestone M1 of notes/epaxos-optimized-quorum-plan.md §7.3; §10 is its record):
one replica's protocol state (`RState`), the messages (`Msg`), and the replica's handlers as pure
functions, mirroring `examples/dsverify/epaxos-star/epaxos/epaxos.go` (the M0 fork: EPaxos*'s
commit path, Fig. 3, and recovery, Fig. 5, of Ryabinin, Gotsman, Sutra, OPODIS'25, arXiv
2511.02743) statement by statement, in the style of `Epaxos/`'s model (`Model/State.lean`
there), with these differences, chosen for the proof of the invariant (M2):

* **Integers.** The Go `int32` fields (ballots, seq, deps entries, `crtInstance`, `waitingK`) are
  `Int` (the values the `int32`s hold; M3's refinement shows they stay in range: `nextBallot`
  refuses a ballot above `maxBallot`, the instance numbers are below `MAX_INSTANCE`), statuses
  `Nat`, counters `Nat`. Replica and instance numbers in messages and ids are `Nat`.
* **Commands** are a type `C` with the operations the code applies to `state.Command`
  (`EpCmd`): M3 instantiates it with the wire's `WCmd`; the replays (`Model/Replay.lean`) with a
  small command type.
* **The conflicts map** (`conflicts`, `lastScan`, `lastPut`, `maxSeqPerKey`) is the list of its
  registrations `regs` (each `updateConflicts` appends one per command): every map entry is the
  maximum over registrations, and the map is only ever raised (`updateConflicts` takes maxima), so
  the map is a function of the list (M3's representation invariant). Its reading by
  `updateAttributes` is `lastOf`/`maxSeqKey`.
* **Messages** carry slices as lists (`nil` and empty alike: the receiver decodes an empty slice
  either way; the only `nil` slices read are an instance's own, `Option` in `InstRec`).
* **Excluded** (as in `Epaxos/`'s model, plus): the executor and what only it reads
  (`ExecedUpTo`, `CommittedUpTo`, `updateCommitted`, `r.State`, `Index`/`Lowlink`: M2 frames
  `Epaxos/`'s execution model over this one; plan §7.3 "Framing only"), `maxSeq` (written,
  never read), `committedDeps` and `PreAcceptReply.CommittedDeps` (read only when `N > 7`: the model
  is the code at `N ≤ 7`, where `allCommitted` is true; M4 adds the gate, which only makes the
  fast path rarer), statistics, `recordInstanceMetadata`/`recordCommands`/`sync` (no-ops: not
  durable), beacons, `proposeTime`, the channels (a re-proposal is an output), the handlers'
  client replies (the deployment's `Dreply` is true: only the executor answers clients).

**Outputs.** A handler returns its new state and its outputs (`Out`): the messages it sends (in
order), its client replies and re-proposals, and ghost events (`Ev`) marking where a vote, a
validation, a commit or a fast-path commit happens, which the invariant (`InvDefs.lean`) speaks
of. A broadcast reads `r.alive(q)` peer by peer under the instance lock; the model takes the
values read as the step's function `alive` (each peer is read at most once per broadcast).
Only `hPropose`'s PreAccept broadcast needs those values exactly (its `preAcceptsSent` is state);
every other broadcast goes to all the alive peers it may reach, `thrifty` or not, and the code's
actual sends (a subsequence, under any `r.Alive` reads) are matched by M3's ghost drop.

Paper lines are cited as "l. N" (Fig. 3 l. 8-42, Fig. 5 l. 43-87; §8.3's concordance).
-/
module


@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-! ## Constants -/

/-- **The replica count and the quorums** (`r.N`, `r.quorumF`, `r.fastE`; `configureQuorums`):
`n` replicas tolerating `f` failures, with fast quorum `n - e`; EPaxos*'s validity condition
`n ≥ max(2e + f - 1, 2f + 1)` and `e ≤ f` (Theorem 14; `fastFailuresFor` only ever returns such
an `e`). The deployment fixes `n = 2F + 1`, `f = F` and `e` at the optimum, `min(f, ⌊(n-f+1)/2⌋)`
(fast quorum `F + ⌊(F+1)/2⌋`). -/
class EpN where
  n : Nat
  f : Nat
  e : Nat
  n_ge_f : 2 * f + 1 ≤ n
  n_ge_e : 2 * e + f ≤ n + 1
  e_le_f : e ≤ f

/-- `r.N`, irreducible (as `Epaxos/`'s `nR`: a term over it stays stuck at `nR`). -/
@[irreducible] def nR [EpN] : Nat := EpN.n
@[irreducible] def fR [EpN] : Nat := EpN.f
@[irreducible] def eR [EpN] : Nat := EpN.e

section EpNFacts
variable [EpN]
theorem nR_unfold : nR = EpN.n := by unfold nR; rfl
theorem fR_unfold : fR = EpN.f := by unfold fR; rfl
theorem eR_unfold : eR = EpN.e := by unfold eR; rfl
theorem nR_ge_f : 2 * fR + 1 ≤ nR := by rw [nR_unfold, fR_unfold]; exact EpN.n_ge_f
theorem nR_ge_e : 2 * eR + fR ≤ nR + 1 := by rw [nR_unfold, fR_unfold, eR_unfold]; exact EpN.n_ge_e
theorem eR_le_f : eR ≤ fR := by rw [eR_unfold, fR_unfold]; exact EpN.e_le_f
end EpNFacts

/-- `ep_n`: the facts on `nR`/`fR`/`eR` in the context, for `omega`. -/
macro "ep_n" : tactic => `(tactic| (
  have := nR_ge_f; have := nR_ge_e; have := eR_le_f))

/-- `slowQuorum()`: `n - f` (PreAcceptOKs with the coordinator's, AcceptOKs, RecoverOKs). -/
def slowQuorum [EpN] : Nat := nR - fR
/-- `fastQuorumReplies()`: `n - e - 1`. -/
def fastQuorumReplies [EpN] : Nat := nR - eR - 1

/-- `MAX_INSTANCE`, `maxBallot`. -/
def MAX_INSTANCE : Nat := 10 * 1024 * 1024
def maxBallot : Int := 2 ^ 31 - 1

/-- The instance statuses (`int8`). -/
def stNONE : Nat := 0
def stPREACCEPTED : Nat := 1
def stPREACCEPTED_EQ : Nat := 2
def stACCEPTED : Nat := 3
def stCOMMITTED : Nat := 4
def stEXECUTED : Nat := 5

/-- `isPreAccepted(status)`. -/
def isPreAccepted (st : Nat) : Bool := st == stPREACCEPTED || st == stPREACCEPTED_EQ

/-- Function update. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun a' => if a' = a then b else f a'

/-! ## Commands -/

/-- What the code uses of `state.Command`: equality, its operation (`GET`, `PUT`, `SCAN`, `NONE`),
the key comparison of the conflicts map (`cmds[i].K`), `state.Conflict` (l. 70, l. 86), and
`state.NOOP()`'s one command. -/
class EpCmd (C : Type) where
  isGet : C → Bool
  isPut : C → Bool
  isScan : C → Bool
  isNone : C → Bool
  sameKey : C → C → Bool
  conflict : C → C → Bool
  noopCmd : C

variable {C : Type} [DecidableEq C] [EpCmd C]

open EpCmd

/-- `state.NOOP()`. -/
def noop : List C := [noopCmd]
/-- `isNop(cmds)`: one command, op `NONE`. -/
def isNop (cmds : List C) : Bool :=
  match cmds with
  | [c] => isNone c
  | _ => false
/-- `state.ConflictBatch`. -/
def conflictBatch (a b : List C) : Bool := a.any fun c => b.any fun d => conflict c d

/-! ## Identities, messages, records -/

/-- An instance `replica.instance`. -/
structure InstId where
  q : Nat
  i : Nat
deriving DecidableEq, Inhabited, Repr

/-- `inDeps(deps, replica, instance)`: `instance <= deps[replica]` (vector deps, departure 1). -/
def inDeps (deps : List Int) (x : InstId) : Bool :=
  match deps[x.q]? with
  | some d => decide ((x.i : Int) ≤ d)
  | none => false

/-- A client proposal: its connection id and command. -/
structure Proposal (C : Type) where
  cid : Nat
  cmd : C
deriving DecidableEq

/-- `epaxos.Prepare` (Recover, l. 45). -/
structure Prepare where
  leaderId : Nat
  x : InstId
  ballot : Int
deriving DecidableEq

/-- `epaxos.PrepareReply` (RecoverOK, l. 47), with EPaxos*'s `InitSeq`/`InitDeps`. -/
structure PrepareReply (C : Type) where
  acceptorId : Nat
  x : InstId
  ballot : Int
  vballot : Int
  status : Nat
  command : List C
  seq : Int
  deps : List Int
  initSeq : Int
  initDeps : List Int
deriving DecidableEq

/-- `epaxos.PreAccept` (l. 10). -/
structure PreAccept (C : Type) where
  leaderId : Nat
  x : InstId
  ballot : Int
  command : List C
  seq : Int
  deps : List Int
deriving DecidableEq

/-- `epaxos.PreAcceptReply` (PreAcceptOK, l. 18; `CommittedDeps` excluded). -/
structure PreAcceptReply where
  x : InstId
  ballot : Int
  vballot : Int
  seq : Int
  deps : List Int
  status : Nat
deriving DecidableEq

/-- `epaxos.Accept` (l. 25, 55, 64, 73, 78) and `epaxos.Commit` (l. 23, 37), the same fields. -/
structure Accept (C : Type) where
  leaderId : Nat
  x : InstId
  ballot : Int
  command : List C
  seq : Int
  deps : List Int
deriving DecidableEq

/-- `epaxos.AcceptReply` (AcceptOK, l. 33). -/
structure AcceptReply where
  x : InstId
  ballot : Int
deriving DecidableEq

/-- `epaxos.ValidateOK` (l. 87): the invalidating instances found, `(replica, instance, status)`
(the code's three slices, read up to the shortest). -/
structure ValidateOK where
  acceptorId : Nat
  x : InstId
  ballot : Int
  inv : List (Nat × Nat × Nat)
deriving DecidableEq

/-- `epaxos.Waiting` (l. 68). -/
structure Waiting where
  x : InstId
  k : Int
deriving DecidableEq

/-- A peer message (beacons excluded). -/
inductive Msg (C : Type) where
  | prepare (m : Prepare)
  | prepareReply (m : PrepareReply C)
  | preAccept (m : PreAccept C)
  | preAcceptReply (m : PreAcceptReply)
  | accept (m : Accept C)
  | acceptReply (m : AcceptReply)
  | commit (m : Accept C)
  | validate (m : Accept C)
  | validateOK (m : ValidateOK)
  | waiting (m : Waiting)
deriving DecidableEq

/-- A registration of the conflicts map: `updateConflicts(cmds, q, i, seq)` registered command `c`
of instance `q.i` with `seq`. -/
structure Reg (C : Type) where
  x : InstId
  c : C
  seq : Int
deriving DecidableEq

/-- `LeaderBookkeeping` (the fields the code reads; `committedDeps` excluded). `validateOKs` is the
set of acceptors whose ValidateOK was counted. -/
structure LbRec (C : Type) where
  clientProposals : Option (List (Proposal C))
  ballot : Int
  preAcceptOKs : Nat
  allEqual : Bool
  acceptOKs : Nat
  prepareReplies : List (PrepareReply C)
  lastTriedBallot : Int
  cmds : Option (List C)
  status : Nat
  seq : Int
  deps : List Int
  preAcceptsSent : Nat
  preparing : Bool
  validating : Bool
  waiting : Bool
  qSize : Nat
  rmax : Nat
  validateOKs : List Nat
  inv : List (Nat × Nat × Nat)
deriving DecidableEq

/-- `Instance`, with EPaxos*'s `initCmds`/`initSeq`/`initDeps` (the payload and attributes of
the PreAccept or Validate it last took, l. 13, 83) and `waitingK` (the largest Waiting `k`
received, l. 69). -/
structure InstRec (C : Type) where
  cmds : Option (List C)
  bal : Int
  vbal : Int
  status : Nat
  seq : Int
  deps : List Int
  lb : Option (LbRec C)
  initCmds : Option (List C)
  initSeq : Int
  initDeps : Option (List Int)
  waitingK : Int
deriving DecidableEq

/-- One replica's protocol state. `peerOrder` is `PreferredPeerOrder`; `thrifty` the
configuration's flag, read only by `hPropose`'s PreAccept broadcast (the model's Accepts go to
every peer, the code's thrifty ones being a subsequence: `bcastAcceptOf`). -/
structure RState (C : Type) where
  id : Nat
  peerOrder : List Nat
  thrifty : Bool
  isLeader : Bool
  inst : InstId → Option (InstRec C)
  crtInstance : Nat → Int
  regs : List (Reg C)
  maxRecvBallot : Int
  waitingRecoveries : List InstId

variable [EpN]

/-- Replica `i` as `epaxos.New` leaves it. -/
def RState.init (thrifty : Bool) (i : Nat) : RState C where
  id := i
  peerOrder := (List.range nR).map (fun j => (i + 1 + j) % nR)
  thrifty := thrifty
  isLeader := false
  inst := fun _ => none
  crtInstance := fun _ => -1
  regs := []
  maxRecvBallot := -1
  waitingRecoveries := []

/-- A value of an instance: commands and attributes (the paper's `(c, D)`). -/
structure Val (C : Type) where
  cmds : List C
  seq : Int
  deps : List Int
deriving DecidableEq

/-- The Nop value: `state.NOOP()`, seq 0, every deps entry -1 (`recoveryAcceptNop`). -/
def nopVal : Val C := ⟨noop, 0, List.replicate nR (-1)⟩

/-- Ghost events (no code effect). -/
inductive Ev (C : Type) where
  /-- the replica pre-accepted `x` (l. 13; the coordinator's own at l. 10) at the initial ballot
  `b` with payload `cmds`, initial attributes `(iseq, ideps)` and reported attributes `v` -/
  | preAccepted (x : InstId) (b : Int) (cmds : List C) (iseq : Int) (ideps : List Int) (v : Val C)
  /-- the replica accepted `v` for `x` at ballot `b` (l. 32; the coordinator's own at l. 25, 55,
  64, 73, 78, 56/70/74/76 for a Nop) -/
  | accepted (x : InstId) (b : Int) (v : Val C)
  /-- the replica validated `x` at ballot `b` with payload `cmds` and attributes `(seq, deps)`
  (l. 83), reporting the invalidating instances `inv` (l. 86) -/
  | validated (x : InstId) (b : Int) (cmds : List C) (seq : Int) (deps : List Int)
      (inv : List (Nat × Nat × Nat))
  /-- the replica sent Waiting(`x`, `k`) (l. 68; it records `k` for itself at once) -/
  | waitingSent (x : InstId) (k : Int)
  /-- the replica's instance `x` became committed with `v` (`b`: the ballot it records) -/
  | committed (x : InstId) (b : Int) (v : Val C)
  /-- the fast path committed `v` (l. 23) -/
  | fastCommit (x : InstId) (v : Val C)
  /-- a recovery sent Accept(`b`, `x`, `v`) from the Validate phase (l. 64 or 73) -/
  | recAccept (x : InstId) (b : Int) (v : Val C)
  /-- the recovering replica's own RecoverOK `m` (l. 45: put in `prepareReplies`, sent to nobody) -/
  | selfReply (m : PrepareReply C)

/-- A handler's output. -/
inductive Out (C : Type) where
  | send (to : Nat) (m : Msg C)
  | repropose (p : Proposal C)
  | ev (e : Ev C)

/-! ## Helpers -/

namespace RState

def setInst (σ : RState C) (x : InstId) (r : InstRec C) : RState C :=
  { σ with inst := upd σ.inst x (some r) }

/-- `if b > r.maxRecvBallot { r.maxRecvBallot = b }`. -/
def bumpRecv (σ : RState C) (b : Int) : RState C :=
  if b > σ.maxRecvBallot then { σ with maxRecvBallot := b } else σ

/-- `if n > r.crtInstance[q] { r.crtInstance[q] = n }`. -/
def bumpCrt (σ : RState C) (q : Nat) (n : Int) : RState C :=
  if n > σ.crtInstance q then { σ with crtInstance := upd σ.crtInstance q n } else σ

/-- The seq of instance `q.d` (`r.InstanceSpace[q][d].Seq`; a `nil` instance there would make the
code panic, which M3 excludes: the conflicts map only names instances the replica holds). -/
def seqAt (σ : RState C) (q : Nat) (d : Int) : Int :=
  match σ.inst ⟨q, d.toNat⟩ with
  | some r => r.seq
  | none => -1

end RState

/-- `newInstanceDefault`. -/
def newInstanceDefault : InstRec C :=
  { cmds := none, bal := -1, vbal := -1, status := stNONE, seq := -1, deps := [], lb := none,
    initCmds := none, initSeq := -1, initDeps := none, waitingK := 0 }

/-- `newNilDeps()`. -/
def nilDeps : List Int := List.replicate nR (-1)

/-- `newLeaderBookkeepingDefault()` (and `newLeaderBookkeeping`'s defaults). -/
def lbDefault : LbRec C :=
  { clientProposals := none, ballot := -1, preAcceptOKs := 0, allEqual := true, acceptOKs := 0,
    prepareReplies := [], lastTriedBallot := 0, cmds := none, status := stNONE, seq := -1,
    deps := nilDeps, preAcceptsSent := 0, preparing := false, validating := false,
    waiting := false, qSize := 0, rmax := 0, validateOKs := [], inv := [] }

/-- The instance `x`, created by `newInstanceDefault` if `nil`. -/
def getOrDefault (σ : RState C) (x : InstId) : RState C × InstRec C :=
  match σ.inst x with
  | some r => (σ, r)
  | none => (σ.setInst x newInstanceDefault, newInstanceDefault)

/-- `updateConflicts(cmds, x.q, x.i, seq)`: one registration per command. -/
def updateConflicts (σ : RState C) (cmds : List C) (x : InstId) (seq : Int) : RState C :=
  { σ with regs := σ.regs ++ cmds.map (fun c => ⟨x, c, seq⟩) }

/-- The largest instance of row `q` registered for a command satisfying `p`, or -1 (the map's
`last`/`lastWrite`/`lastScan`/`lastPut`). -/
def lastOf (σ : RState C) (q : Nat) (p : C → Bool) : Int :=
  σ.regs.foldl (fun m r => if r.x.q = q ∧ p r.c = true then max m (r.x.i : Int) else m) (-1)

/-- `maxSeqPerKey[c.K]`, if present. -/
def maxSeqKey (σ : RState C) (c : C) : Option Int :=
  σ.regs.foldl (fun m r => if sameKey r.c c then some (match m with
    | some s => max s r.seq | none => r.seq) else m) none

/-- The candidate `d` for `deps[q]` from the map's key entry (`present` iff some registration has
the key). -/
def keyCand (σ : RState C) (q : Nat) (c : C) : Option Int :=
  if σ.regs.any (fun r => r.x.q = q ∧ sameKey r.c c) then
    some (if isGet c then lastOf σ q (fun c' => sameKey c' c ∧ !isGet c')
          else lastOf σ q (fun c' => sameKey c' c))
  else none

/-- One `if d > deps[q] { deps[q] = d; seq = max(seq, InstanceSpace[q][d].Seq + 1) }`. -/
def raise (σ : RState C) (q : Nat) (d : Int) (sd : Int × List Int) : Int × List Int :=
  let (seq, deps) := sd
  if d > deps.getD q (-1) then
    (if seq ≤ σ.seqAt q d then σ.seqAt q d + 1 else seq, deps.set q d)
  else (seq, deps)

/-- `updateAttributes(cmds, seq, deps, _, _)` (l. 16; T ⊇ `state.Conflict`, the map's relation):
the loops over rows and commands, then `maxSeqPerKey`. -/
def updateAttributes (σ : RState C) (cmds : List C) (seq : Int) (deps : List Int) :
    Int × List Int :=
  let sd := (List.range nR).foldl (fun sd q => cmds.foldl (fun sd c =>
      let sd := match keyCand σ q c with
        | some d => raise σ q d sd
        | none => sd
      let d2 : Int := if isScan c then lastOf σ q isPut
                      else if isPut c then lastOf σ q isScan else -1
      raise σ q d2 sd) sd) (seq, deps)
  cmds.foldl (fun (seq, deps) c => match maxSeqKey σ c with
    | some s => (if seq ≤ s then s + 1 else seq, deps)
    | none => (seq, deps)) sd

/-- `mergeAttributes`: max of seqs, pointwise max of deps. -/
def mergeAttributes (seq1 : Int) (deps1 : List Int) (seq2 : Int) (deps2 : List Int) :
    Int × List Int :=
  (max seq1 seq2, (List.range nR).map (fun q => max (deps1.getD q (-1)) (deps2.getD q (-1))))

/-- `sameDeps`. -/
def sameDeps (a b : List Int) : Bool := a == b

/-- `abal(vbal)`: every initial ballot (below `N`) read as 0 (departure 2). -/
def abal (vbal : Int) : Int := if vbal < nR then 0 else vbal
/-- `isInitial(ballot)`. -/
def isInitial (b : Int) : Bool := decide (b < nR)
/-- `isInitialBallot(ballot, replica, _)`. -/
def isInitialBallot (b : Int) (x : InstId) : Bool := b == x.q

/-- `nextBallot(inst, lastTried)`: the next ballot owned by the replica above `inst.bal` and
`lastTried` (and, as leader, at least `maxRecvBallot`), if it fits. -/
def nextBallot (σ : RState C) (bal lastTried : Int) : Option Int :=
  let b := max (max bal lastTried) 0
  let n0 := (b / nR + 1) * nR + σ.id
  let n := if σ.isLeader ∧ n0 < σ.maxRecvBallot then
      n0 + ((σ.maxRecvBallot - n0 + nR - 1) / nR) * nR else n0
  if n > maxBallot then none else some n

/-! ## Broadcasts -/

/-- The peers a `bcast*` over `PreferredPeerOrder` sends to: the first `N-1`, alive, at most
`need`. -/
def bcastTo (σ : RState C) (alive : Nat → Bool) (need : Nat) : List Nat :=
  ((σ.peerOrder.take (nR - 1)).filter alive).take need

def sendAll (to : List Nat) (m : Msg C) : List (Out C) := to.map (fun q => .send q m)

/-- `bcastPrepare`: every alive peer (cyclic order). -/
def bcastPrepare (σ : RState C) (alive : Nat → Bool) (x : InstId) (b : Int) : List (Out C) :=
  sendAll (((List.range (nR - 1)).map (fun j => (σ.id + 1 + j) % nR)).filter alive)
    (.prepare ⟨σ.id, x, b⟩)

/-! ## The handlers -/

/-- Update `x`'s bookkeeping (no-op without one). -/
def modLb (σ : RState C) (x : InstId) (f : LbRec C → LbRec C) : RState C :=
  match σ.inst x with
  | some r => match r.lb with
    | some lb => σ.setInst x { r with lb := some (f lb) }
    | none => σ
  | none => σ

/-- `bcastCommit(x)` from `lb`. -/
def bcastCommitOf (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    List (Out C) :=
  sendAll (bcastTo σ alive (nR - 1)) (.commit ⟨σ.id, x, lb.ballot, lb.cmds.getD [], lb.seq, lb.deps⟩)

/-- `bcastAccept(x)` from `lb`: to every alive peer among the first `N-1`, as `bcastCommitOf`,
whatever `thrifty` says. The code under `thrifty` sends to at most `slowQuorum - 1` of them, and
may read `r.Alive` several times in one handler (`replicaListener` writes it meanwhile), so its
sends are those of no single `alive`; but they are a subsequence of these, the rest dropped by
M3's ghost drop (`CStep.hand`). Fewer Accepts never hurt safety, and nothing in the state
counts them (unlike `hPropose`'s PreAccepts, `preAcceptsSent`: the one broadcast that keeps a
real `alive` and `thrifty`). -/
def bcastAcceptOf (σ : RState C) (alive : Nat → Bool) (x : InstId) (lb : LbRec C) :
    List (Out C) :=
  sendAll (bcastTo σ alive (nR - 1))
    (.accept ⟨σ.id, x, lb.lastTriedBallot, lb.cmds.getD [], lb.seq, lb.deps⟩)

/-- `committedHere(inst, x)`: the initial coordinator re-proposes a batch committed as a Nop
(l. 91-92). -/
def committedHere (σ : RState C) (x : InstId) : RState C × List (Out C) :=
  match σ.inst x with
  | some r =>
    if x.q = σ.id ∧ isNop (r.cmds.getD []) = true then
      match r.lb with
      | some lb => match lb.clientProposals with
        | some ps => (σ.setInst x { r with lb := some { lb with clientProposals := none } },
                      ps.map .repropose)
        | none => (σ, [])
      | none => (σ, [])
    else (σ, [])
  | none => (σ, [])

/-- `recoveryAccept(x, cmds, seq, deps)` (l. 55, 56, 64, 70, 73, 74, 76, 78): the coordinator
accepts and sends Accept at its ballot. `fromValidate`: l. 64/73 (the ghost `recAccept`). -/
def recoveryAccept (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C) (seq : Int)
    (deps : List Int) (fromValidate : Bool) : RState C × List (Out C) :=
  match σ.inst x with
  | some r => match r.lb with
    | some lb =>
      let lb' := { lb with preparing := false, validating := false, waiting := false,
                           cmds := some cmds, seq := seq, deps := deps, status := stACCEPTED,
                           ballot := lb.lastTriedBallot, acceptOKs := 0 }
      let r' := { r with lb := some lb', cmds := some cmds, seq := seq, deps := deps,
                         bal := lb.lastTriedBallot, vbal := lb.lastTriedBallot, status := stACCEPTED }
      let σ := updateConflicts ((σ.setInst x r').bumpCrt x.q x.i) cmds x seq
      let v : Val C := ⟨cmds, seq, deps⟩
      (σ, [.ev (.accepted x lb.lastTriedBallot v)] ++
          (if fromValidate then [.ev (.recAccept x lb.lastTriedBallot v)] else []) ++
          bcastAcceptOf σ alive x lb')
    | none => (σ, [])
  | none => (σ, [])

/-- `recoveryAcceptNop(x)`. -/
def recoveryAcceptNop (σ : RState C) (alive : Nat → Bool) (x : InstId) :
    RState C × List (Out C) :=
  recoveryAccept σ alive x noop 0 nilDeps false

/-- `recoveryCommit(x, cmds, seq, deps)` (l. 54, 77). -/
def recoveryCommit (σ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C) (seq : Int)
    (deps : List Int) : RState C × List (Out C) :=
  match σ.inst x with
  | some r => match r.lb with
    | some lb =>
      let lb' := { lb with preparing := false, validating := false, waiting := false,
                           cmds := some cmds, seq := seq, deps := deps, status := stCOMMITTED,
                           ballot := lb.lastTriedBallot }
      let r' := { r with lb := some lb', cmds := some cmds, seq := seq, deps := deps,
                         bal := lb.lastTriedBallot, vbal := lb.lastTriedBallot, status := stCOMMITTED }
      let σ := updateConflicts ((σ.setInst x r').bumpCrt x.q x.i) cmds x seq
      let (σ, o1) := committedHere σ x
      ((σ, [.ev (.committed x lb.lastTriedBallot ⟨cmds, seq, deps⟩)] ++ o1 ++
          bcastCommitOf σ alive x lb'))
    | none => (σ, [])
  | none => (σ, [])

/-- `recoveryLB(x, b)`: the bookkeeping of a live recovery of `x` at ballot `b`; a recovery
overtaken (a higher promise, or the instance committed) has its flags cleared. -/
def recoveryLB (σ : RState C) (x : InstId) (b : Int) : RState C × Option (LbRec C) :=
  match σ.inst x with
  | some r => match r.lb with
    | some lb =>
      if lb.lastTriedBallot ≠ b ∨ isInitialBallot b x = true then (σ, none)
      else if r.bal > lb.lastTriedBallot ∨ r.status ≥ stCOMMITTED then
        let lb' := { lb with preparing := false, validating := false, waiting := false }
        (σ.setInst x { r with lb := some lb' }, none)
      else (σ, some lb)
    | none => (σ, none)
  | none => (σ, none)

/-- `lb.inQuorum(q)`: `q` answered among the first `qSize` RecoverOKs. -/
def inQuorum (lb : LbRec C) (q : Nat) : Bool :=
  (lb.prepareReplies.take lb.qSize).any (fun e => e.acceptorId == q)

/-- `endWait(x)` (l. 69-79, cases in the order 76, 70, 72, 74): `none` if the wait goes on. -/
def endWait (σ : RState C) (alive : Nat → Bool) (x : InstId) : Option (RState C × List (Out C)) :=
  match σ.inst x with
  | none => none
  | some r => match r.lb with
    | none => none
    | some lb =>
      -- l. 76-79: a late RecoverOK (beyond the quorum)
      match (lb.prepareReplies.drop lb.qSize).find? (fun e =>
          e.status ≥ stCOMMITTED ∨ e.status = stACCEPTED ∨ e.acceptorId = x.q) with
      | some e =>
        if e.status ≥ stCOMMITTED then some (recoveryCommit σ alive x e.command e.seq e.deps)
        else if e.status = stACCEPTED then some (recoveryAccept σ alive x e.command e.seq e.deps false)
        else some (recoveryAcceptNop σ alive x)
      | none =>
        let other := fun (k : Nat × Nat × Nat) => σ.inst ⟨k.1, k.2.1⟩
        let resolved := fun (k : Nat × Nat × Nat) => match other k with
          | some o => decide (o.status ≥ stCOMMITTED)
          | none => false
        -- l. 70-71: an invalidating command committed without x in its deps
        if lb.inv.any (fun k => match other k with
            | some o => decide (o.status ≥ stCOMMITTED) && !isNop (o.cmds.getD []) &&
                        !inDeps o.deps x
            | none => false) then some (recoveryAcceptNop σ alive x)
        -- l. 72-73: every invalidating command committed (with x in its deps)
        else if lb.inv.all resolved then
          some (recoveryAccept σ alive x (lb.cmds.getD []) lb.seq lb.deps true)
        -- l. 74-75: an invalidating command's recovery waits with k > n - f - e
        else if lb.inv.any (fun k => match other k with
            | some o => decide (o.waitingK > ((slowQuorum : Nat) : Int) - eR)
            | none => false) then some (recoveryAcceptNop σ alive x)
        else none

/-- One pass of `checkWaiting`'s loop over `waitingRecoveries` (`still` in order); `true` if it
made progress. -/
def checkWaitingPass (σ : RState C) (alive : Nat → Bool) :
    RState C × List (Out C) × Bool :=
  let (σ, outs, still, progress) := σ.waitingRecoveries.foldl (fun (σ, outs, still, pr) iid =>
    match (σ.inst iid).bind (·.lb) with
    | none => (σ, outs, still, true)
    | some lb =>
      if !lb.waiting then (σ, outs, still, true) else
      match recoveryLB σ iid lb.lastTriedBallot with
      | (σ, none) => (σ, outs, still, true)
      | (σ, some _) => match endWait σ alive iid with
        | some (σ, o) => (modLb σ iid (fun lb => { lb with waiting := false }), outs ++ o, still, true)
        | none => (σ, outs, still ++ [iid], pr)) (σ, [], [], false)
  ({ σ with waitingRecoveries := still }, outs, progress)

/-- `checkWaiting()`: passes until one makes no progress (each progress removes an entry, so
`waitingRecoveries.length + 1` passes suffice). -/
def checkWaitingN (alive : Nat → Bool) : Nat → RState C → RState C × List (Out C)
  | 0, σ => (σ, [])
  | k + 1, σ =>
    let (σ, o, pr) := checkWaitingPass σ alive
    if pr then let (σ, o') := checkWaitingN alive k σ; (σ, o ++ o') else (σ, o)

def checkWaiting (σ : RState C) (alive : Nat → Bool) : RState C × List (Out C) :=
  checkWaitingN alive (σ.waitingRecoveries.length + 1) σ

/-- `startPhase1(cmds, id, n, id, proposals)` (l. 8-10): the coordinator pre-accepts its own
command at its initial ballot `id` and sends PreAccept. -/
def startPhase1 (σ : RState C) (alive : Nat → Bool) (cmds : List C) (x : InstId)
    (props : List (Proposal C)) : RState C × List (Out C) :=
  let (seq, deps) := updateAttributes σ cmds 0 nilDeps
  let b : Int := σ.id
  let lb : LbRec C := { lbDefault with clientProposals := some props, lastTriedBallot := b,
                                       cmds := some cmds, status := stPREACCEPTED, seq := seq, deps := deps }
  let r : InstRec C := { cmds := some cmds, bal := b, vbal := b, status := stPREACCEPTED,
                         seq := seq, deps := deps, lb := none, initCmds := some cmds,
                         initSeq := seq, initDeps := some deps, waitingK := 0 }
  let to := bcastTo σ alive (if σ.thrifty then fastQuorumReplies else nR - 1)
  let σ := updateConflicts (σ.setInst x { r with lb := some { lb with preAcceptsSent := to.length } })
    cmds x seq
  (σ, [.ev (.preAccepted x b cmds seq deps ⟨cmds, seq, deps⟩)] ++
      sendAll to (.preAccept ⟨σ.id, x, b, cmds, seq, deps⟩))

/-- `handlePropose` with the batch `props` (the first proposal and those taken from
`ProposeChan`). -/
def hPropose (σ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    RState C × List (Out C) :=
  if σ.crtInstance σ.id + 1 ≥ (MAX_INSTANCE : Int) - 1 then (σ, []) else
  let n := σ.crtInstance σ.id + 1
  let σ := { σ with crtInstance := upd σ.crtInstance σ.id n }
  startPhase1 σ alive (props.map (·.cmd)) ⟨σ.id, n.toNat⟩ props

/-- `handlePreAccept` (l. 11-18): pre-accept at the initial ballot only, once (a fresh instance). -/
def hPreAccept (σ : RState C) (m : PreAccept C) : RState C × List (Out C) :=
  let σ := (σ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i
  let (σ, r) := getOrDefault σ m.x
  if isInitialBallot m.ballot m.x = false ∨ isInitial r.bal = false ∨ r.status ≠ stNONE then (σ, [])
  else
  let (seq, deps) := updateAttributes σ m.command m.seq m.deps
  let st := if seq = m.seq ∧ sameDeps deps m.deps = true then stPREACCEPTED_EQ else stPREACCEPTED
  let r' := { r with cmds := some m.command, initCmds := some m.command, initSeq := m.seq,
                     initDeps := some m.deps, seq := seq, deps := deps, bal := m.ballot,
                     vbal := m.ballot, status := st }
  let σ := updateConflicts (σ.setInst m.x r') m.command m.x m.seq
  (σ, [.ev (.preAccepted m.x m.ballot m.command m.seq m.deps ⟨m.command, seq, deps⟩),
       .send m.leaderId (.preAcceptReply ⟨m.x, m.ballot, m.ballot, seq, deps, st⟩)])

/-- `handlePreAcceptReply` (l. 19-25): EPaxos*'s fast rule (every reply equal to the initial
attributes, `n - e - 1` of them, l. 22), else the slow path at `n - f - 1` replies. -/
def hPreAcceptReply (σ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    RState C × List (Out C) :=
  match σ.inst m.x with
  | none => (σ, [])
  | some r => match r.lb with
  | none => (σ, [])
  | some lb =>
  let σ := σ.bumpRecv m.ballot
  if r.status ≥ stCOMMITTED then (σ, []) else
  if isInitialBallot lb.lastTriedBallot m.x = false then (σ, []) else
  if r.bal ≠ lb.lastTriedBallot ∨ isPreAccepted r.status = false then (σ, []) else
  if m.ballot ≠ lb.lastTriedBallot then (σ, []) else
  if lb.status ≠ stPREACCEPTED ∧ lb.status ≠ stPREACCEPTED_EQ then (σ, []) else
  let oks := lb.preAcceptOKs + 1
  let allEq := lb.allEqual && (m.seq == r.initSeq && sameDeps m.deps (r.initDeps.getD []))
  let (mseq, mdeps) := mergeAttributes lb.seq lb.deps m.seq m.deps
  let lb := { lb with preAcceptOKs := oks, allEqual := allEq, seq := mseq, deps := mdeps }
  let fastPossible := allEq && decide (lb.preAcceptsSent ≥ fastQuorumReplies)
  if allEq ∧ oks ≥ fastQuorumReplies then
    -- l. 22-23: the fast path, with the initial attributes
    let ideps := r.initDeps.getD []
    let lb := { lb with status := stCOMMITTED, ballot := lb.lastTriedBallot, seq := r.initSeq,
                        deps := ideps }
    let v : Val C := ⟨lb.cmds.getD [], r.initSeq, ideps⟩
    let r' := { r with lb := some lb, status := stCOMMITTED, vbal := lb.lastTriedBallot,
                       cmds := lb.cmds, deps := ideps, seq := r.initSeq }
    let σ := σ.setInst m.x r'
    let (σ, o1) := committedHere σ m.x
    let (σ, o2) := checkWaiting σ alive
    (σ, [.ev (.committed m.x lb.lastTriedBallot v), .ev (.fastCommit m.x v)] ++ o1 ++ o2 ++
        bcastCommitOf σ alive m.x lb)
  else if oks ≥ slowQuorum - 1 ∧ (fastPossible = false ∨ oks ≥ lb.preAcceptsSent) then
    -- l. 24-25: the slow path, with the union of the replies' attributes
    let lb := { lb with status := stACCEPTED, ballot := lb.lastTriedBallot, acceptOKs := 0 }
    let r' := { r with lb := some lb, status := stACCEPTED, vbal := lb.lastTriedBallot,
                       cmds := lb.cmds, deps := lb.deps, seq := lb.seq }
    let σ := σ.setInst m.x r'
    (σ, [.ev (.accepted m.x lb.lastTriedBallot ⟨lb.cmds.getD [], lb.seq, lb.deps⟩)] ++
        bcastAcceptOf σ alive m.x lb)
  else (σ.setInst m.x { r with lb := some lb }, [])

/-- `handleAccept` (l. 26-33): accept unless the promise is higher; a committed replica answers
without accepting (departure 3; §8.5 watch item 2). -/
def hAccept (σ : RState C) (m : Accept C) : RState C × List (Out C) :=
  let σ := (σ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i
  let (σ, r) := getOrDefault σ m.x
  if m.ballot < r.bal then (σ, []) else
  let (σ, r, evs) :=
    if r.status ≥ stCOMMITTED then (σ, r, [])
    else
      let r' := { r with cmds := some m.command, deps := m.deps, seq := m.seq, bal := m.ballot,
                         vbal := m.ballot, status := stACCEPTED }
      (updateConflicts (σ.setInst m.x r') m.command m.x m.seq, r',
       [Out.ev (.accepted m.x m.ballot ⟨m.command, m.seq, m.deps⟩)])
  (σ, evs ++ [.send m.leaderId (.acceptReply ⟨m.x, r.bal⟩)])

/-- `handleAcceptReply` (l. 34-36): commit at `n - f` AcceptOKs, the coordinator's own counted. -/
def hAcceptReply (σ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    RState C × List (Out C) :=
  match σ.inst m.x with
  | none => (σ, [])
  | some r => match r.lb with
  | none => (σ, [])
  | some lb =>
  let σ := σ.bumpRecv m.ballot
  if lb.status ≠ stACCEPTED ∨ r.status ≥ stCOMMITTED then (σ, []) else
  if r.bal > lb.lastTriedBallot then (σ, []) else
  if lb.lastTriedBallot ≠ m.ballot then (σ, []) else
  let lb := { lb with acceptOKs := lb.acceptOKs + 1 }
  if lb.acceptOKs + 1 ≥ slowQuorum then
    let lb := { lb with status := stCOMMITTED }
    let σ := σ.setInst m.x { r with lb := some lb, status := stCOMMITTED }
    let v : Val C := ⟨r.cmds.getD [], r.seq, r.deps⟩
    let (σ, o1) := committedHere σ m.x
    let bc := bcastCommitOf σ alive m.x lb
    let (σ, o2) := checkWaiting σ alive
    (σ, [.ev (.committed m.x r.vbal v)] ++ o1 ++ bc ++ o2)
  else (σ.setInst m.x { r with lb := some lb }, [])

/-- `handleCommit` (l. 37-42): at `b ≥ bal` (departure 3), once. -/
def hCommit (σ : RState C) (alive : Nat → Bool) (m : Accept C) : RState C × List (Out C) :=
  let σ := (σ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot
  let (σ, r) := getOrDefault σ m.x
  if r.status ≥ stCOMMITTED then (σ, []) else
  if m.ballot < r.bal then (σ, []) else
  let r' := { r with bal := m.ballot, vbal := m.ballot, cmds := some m.command, seq := m.seq,
                     deps := m.deps, status := stCOMMITTED }
  let σ := updateConflicts (σ.setInst m.x r') m.command m.x m.seq
  let (σ, o1) := committedHere σ m.x
  let (σ, o2) := checkWaiting σ alive
  (σ, [.ev (.committed m.x m.ballot ⟨m.command, m.seq, m.deps⟩)] ++ o1 ++ o2)

/-- `recoverOK(inst, x)` (l. 47). -/
def recoverOK (σ : RState C) (r : InstRec C) (x : InstId) : PrepareReply C :=
  ⟨σ.id, x, r.bal, r.vbal, r.status, r.cmds.getD [], r.seq, r.deps, r.initSeq,
   r.initDeps.getD []⟩

/-- `startRecoveryForInstance(x)` (l. 43-45): join a fresh ballot of the replica's, answer
itself, send Recover. -/
def hRecover (σ : RState C) (alive : Nat → Bool) (x : InstId) : RState C × List (Out C) :=
  let (σ, r, stop) := match σ.inst x with
    | none => (σ.setInst x newInstanceDefault, newInstanceDefault, false)
    | some r => (σ, r, decide (r.status ≥ stCOMMITTED) && r.cmds.isSome)
  if stop then (σ, []) else
  match nextBallot σ r.bal 0 with
  | none => (σ, [])
  | some b =>
    let props := r.lb.bind (·.clientProposals)
    let r := { r with bal := b }
    let own := recoverOK σ r x
    let lb := { (lbDefault : LbRec C) with clientProposals := props, lastTriedBallot := b,
                                           prepareReplies := [own], preparing := true }
    (σ.setInst x { r with lb := some lb }, [.ev (.selfReply own)] ++ bcastPrepare σ alive x b)

/-- `handlePrepare` (l. 46-49): promise a higher ballot and answer. -/
def hPrepare (σ : RState C) (m : Prepare) : RState C × List (Out C) :=
  let σ := σ.bumpRecv m.ballot
  let (σ, r) := getOrDefault σ m.x
  if m.ballot ≤ r.bal then (σ, []) else
  let r := { r with bal := m.ballot }
  (σ.setInst m.x r, [.send m.leaderId (.prepareReply (recoverOK σ r m.x))])

/-- `invalidating(reply, x, cmds, deps)` (l. 86): every instance past `deps` (but `x`) whose
committed payload, or else initial payload, conflicts with `cmds` and does not hold `x` in its
(initial) deps. -/
def invalidating (σ : RState C) (x : InstId) (cmds : List C) (deps : List Int) :
    List (Nat × Nat × Nat) :=
  (List.range nR).flatMap fun q =>
    let from_ : Int := deps.getD q (-1) + 1
    ((List.range ((σ.crtInstance q + 1).toNat)).filter (fun (i : Nat) => decide ((i : Int) ≥ from_))).filterMap
      fun i =>
        if q = x.q ∧ i = x.i then none else
        match σ.inst ⟨q, i⟩ with
        | none => none
        | some o =>
          let add := if o.status ≥ stCOMMITTED then
              (match o.cmds with
               | some oc => !isNop oc && conflictBatch oc cmds && !inDeps o.deps x
               | none => false)
            else (match o.initCmds with
               | some ic => conflictBatch ic cmds && !inDeps (o.initDeps.getD []) x
               | none => false)
          if add then some (q, i, o.status) else none

/-- `validateHere(inst, x, b, cmds, seq, deps)` (l. 83-87): report the invalidating commands, then
store the payload (it is registered in the conflicts map, Inv. 6). -/
def validateHere (σ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : RState C × ValidateOK × List (Out C) :=
  let inv := invalidating σ x cmds deps
  let (σ, r) := getOrDefault σ x
  let r := { r with cmds := some cmds, initCmds := some cmds, initSeq := seq,
                    initDeps := some deps }
  let σ := updateConflicts ((σ.setInst x r).bumpCrt x.q x.i) cmds x seq
  (σ, ⟨σ.id, x, b, inv⟩, [.ev (.validated x b cmds seq deps inv)])

/-- `lb.addInvalidating(q, i, status)`: the highest status reported for each instance. -/
def addInvalidating (inv : List (Nat × Nat × Nat)) (k : Nat × Nat × Nat) :
    List (Nat × Nat × Nat) :=
  if inv.any (fun k' => k'.1 = k.1 ∧ k'.2.1 = k.2.1) then
    inv.map (fun k' => if k'.1 = k.1 ∧ k'.2.1 = k.2.1 ∧ k.2.2 > k'.2.2 then k else k')
  else inv ++ [k]

/-- `handleValidateOK` (l. 61-68): after the quorum's ValidateOKs, accept the candidate (no
invalidating command, l. 63-64), give up (l. 65-66: one committed, or Lemma 11's case), or wait
(l. 67-68). -/
def hValidateOK (σ : RState C) (alive : Nat → Bool) (m : ValidateOK) : RState C × List (Out C) :=
  let σ := σ.bumpRecv m.ballot
  match recoveryLB σ m.x m.ballot with
  | (σ, none) => (σ, [])
  | (σ, some lb) =>
  if !lb.validating then (σ, []) else
  if !inQuorum lb m.acceptorId || lb.validateOKs.contains m.acceptorId then (σ, []) else
  let lb := { lb with validateOKs := lb.validateOKs ++ [m.acceptorId],
                      inv := m.inv.foldl addInvalidating lb.inv }
  let σ := modLb σ m.x (fun _ => lb)
  if lb.validateOKs.length < lb.qSize then (σ, []) else
  let σ := modLb σ m.x (fun lb => { lb with validating := false })
  if lb.inv = [] then recoveryAccept σ alive m.x (lb.cmds.getD []) lb.seq lb.deps true else
  let anyCommitted := lb.inv.any (fun k => decide (k.2.2 ≥ stCOMMITTED))
  let coordOutside := lb.inv.any (fun k => !inQuorum lb k.1)
  if anyCommitted ∨ (lb.rmax = lb.qSize - eR ∧ coordOutside = true) then
    recoveryAcceptNop σ alive m.x
  else
  let σ := modLb σ m.x (fun lb => { lb with waiting := true })
  let k : Int := lb.rmax
  let σ := match σ.inst m.x with
    | some r => if k > r.waitingK then σ.setInst m.x { r with waitingK := k } else σ
    | none => σ
  let ws := ((List.range nR).filter (· ≠ σ.id)).map (fun q => Out.send q (.waiting ⟨m.x, k⟩))
  let σ := { σ with waitingRecoveries := σ.waitingRecoveries ++ [m.x] }
  let (σ, o) := checkWaiting σ alive
  (σ, [.ev (.waitingSent m.x k)] ++ ws ++ o)

/-- `recoverFromQuorum(x)` (l. 52-60): from the first `n - f` RecoverOKs. -/
def recoverFromQuorum (σ : RState C) (alive : Nat → Bool) (x : InstId) :
    RState C × List (Out C) :=
  match (σ.inst x).bind (·.lb) with
  | none => (σ, [])
  | some lb =>
  let Q := lb.prepareReplies.take lb.qSize
  let bmax := Q.foldl (fun b e => max b (abal e.vballot)) 0
  let atMax := Q.filter (fun e => abal e.vballot = bmax)
  match atMax.find? (fun e => e.status ≥ stCOMMITTED) with
  | some e => recoveryCommit σ alive x e.command e.seq e.deps                  -- l. 53-54
  | none =>
  match atMax.find? (fun e => e.status = stACCEPTED) with
  | some e => recoveryAccept σ alive x e.command e.seq e.deps false            -- l. 55
  | none =>
  if inQuorum lb x.q then recoveryAcceptNop σ alive x else                      -- l. 56
  let R := Q.filter (fun e => isPreAccepted e.status && e.seq == e.initSeq &&
                               sameDeps e.deps e.initDeps)
  match R.head? with
  | none => recoveryAcceptNop σ alive x                                         -- l. 59-60
  | some chosen =>
  if R.length < lb.qSize - eR then recoveryAcceptNop σ alive x else             -- l. 57
  -- l. 58: Validate to the quorum, own ValidateOK at once
  let lb := { lb with rmax := R.length, cmds := some chosen.command, seq := chosen.seq,
                      deps := chosen.deps, validating := true, validateOKs := [], inv := [] }
  let σ := modLb σ x (fun _ => lb)
  let (σ, own, o1) := validateHere σ x lb.lastTriedBallot chosen.command chosen.seq chosen.deps
  let v : Accept C := ⟨σ.id, x, lb.lastTriedBallot, chosen.command, chosen.seq, chosen.deps⟩
  let sends := (Q.filter (fun e => e.acceptorId ≠ σ.id)).map (fun e => Out.send e.acceptorId (.validate v))
  let (σ, o2) := hValidateOK σ alive own
  (σ, o1 ++ sends ++ o2)

/-- `handlePrepareReply` (l. 50-51): RecoverOKs from distinct acceptors; the quorum is the first
`n - f`; later ones serve the wait (l. 76). -/
def hPrepareReply (σ : RState C) (alive : Nat → Bool) (m : PrepareReply C) :
    RState C × List (Out C) :=
  let σ := σ.bumpRecv m.ballot
  match recoveryLB σ m.x m.ballot with
  | (σ, none) => (σ, [])
  | (σ, some lb) =>
  if !lb.preparing && !lb.validating && !lb.waiting then (σ, []) else
  if lb.prepareReplies.any (fun e => e.acceptorId == m.acceptorId) then (σ, []) else
  let lb := { lb with prepareReplies := lb.prepareReplies ++ [m] }
  let σ := modLb σ m.x (fun _ => lb)
  if lb.waiting then checkWaiting σ alive else
  if !lb.preparing || lb.prepareReplies.length < slowQuorum then (σ, []) else
  let σ := modLb σ m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
  let (σ, o1) := recoverFromQuorum σ alive m.x
  let (σ, o2) := checkWaiting σ alive
  (σ, o1 ++ o2)

/-- `handleValidate` (l. 81-87): at the promised ballot only; the ValidateOK goes to the
coordinator. -/
def hValidate (σ : RState C) (m : Accept C) : RState C × List (Out C) :=
  let σ := σ.bumpRecv m.ballot
  let (σ, r) := getOrDefault σ m.x
  if r.bal ≠ m.ballot then (σ, []) else
  let (σ, ok, o) := validateHere σ m.x m.ballot m.command m.seq m.deps
  (σ, o ++ [.send m.leaderId (.validateOK ok)])

/-- `handleWaiting` (l. 69): record the largest `k`. -/
def hWaiting (σ : RState C) (alive : Nat → Bool) (m : Waiting) : RState C × List (Out C) :=
  if m.x.q ≥ nR ∨ m.x.i ≥ MAX_INSTANCE then (σ, []) else
  let (σ, r) := getOrDefault σ m.x
  let σ := if m.k > r.waitingK then σ.setInst m.x { r with waitingK := m.k } else σ
  checkWaiting σ alive

/-- A received peer message. -/
def hMsg (σ : RState C) (alive : Nat → Bool) : Msg C → RState C × List (Out C)
  | .prepare m => hPrepare σ m
  | .prepareReply m => hPrepareReply σ alive m
  | .preAccept m => hPreAccept σ m
  | .preAcceptReply m => hPreAcceptReply σ alive m
  | .accept m => hAccept σ m
  | .acceptReply m => hAcceptReply σ alive m
  | .commit m => hCommit σ alive m
  | .validate m => hValidate σ m
  | .validateOK m => hValidateOK σ alive m
  | .waiting m => hWaiting σ alive m

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

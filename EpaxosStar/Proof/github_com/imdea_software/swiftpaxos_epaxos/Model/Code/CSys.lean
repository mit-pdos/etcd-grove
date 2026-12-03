/-
The code-level system of EPaxos* (`CSys`, notes/epaxos-optimized-quorum-plan.md §12.4): the protocol
system `Sys WCmd` (M1, `Model/Sys.lean`) as `core`, plus what the code keeps and the protocol model
leaves out: the messages decided but not yet handed to `SendMsg` (`outbox`), the client proposals
(`ops`, `proposeChan`, `owner`), and the executor with its store and the global execution sequences
(`execLog`, `execCur`, `execIdx`, `execedUpTo`, `store`, `gexec`, `fired`), as `Epaxos/`'s
`Model/Sys.lean` has them. Design: h140's `csys-design.md` (plan §12.4's record).

**Steps** (`CStep`). Every step is a protocol `Step` of `core` with the code fields updated from the
same outputs, or leaves `core` unchanged (`CStep.core`: `Reach S.core S'.core`, so
`CReachable S → Reachable S.core` and M2's theorems hold of `S.core`).
* A handler's core step is taken at its start: its messages enter `core.net` and `outbox` together,
  and each `SendMsg` takes the outbox head (`hand`: written, or dropped when the peer's writer is
  `nil`). A delivery, or a loss, takes any message of `core.net` (`Picked`, as M1) that was handed
  over (it is not in the outbox): `outbox` stays a suffix of `core.net`.
* **Executed** is "in `execLog`": the code's status EXECUTED is not a protocol status (every protocol
  test is `>= COMMITTED`); the Iris relation reads the code's status as 5 exactly there.
* The executor's steps are per component start, per command and per instance end, as in `Epaxos/`
  (fix B8); `execBump` is the scan's `ExecedUpTo[q]` step.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.Cmd
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Basic

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

open github_com.imdea_software.swiftpaxos_epaxos.kvs

variable [EpN]

/-- A slot: an instance and a position in its command batch. -/
abbrev Slot := InstId × Nat

/-- The code-level system. -/
structure CSys where
  /-- the protocol system -/
  core : Sys WCmd
  /-- the messages replica `fr`'s handlers decided to send to `to` (already in `core.net fr to`) and
  not yet handed to `SendMsg`, in order -/
  outbox : Nat → Nat → List (Msg WCmd)
  /-- the client proposals, with the replica whose `ProposeChan` they reached -/
  ops : List (Nat × Proposal WCmd)
  /-- each replica's `ProposeChan` (a bag) -/
  proposeChan : Nat → List (Proposal WCmd)
  /-- each instance's batch, as its leader's `handlePropose` created it -/
  owner : InstId → Option (List (Proposal WCmd))
  /-- each replica's store (`r.State`) -/
  store : Nat → w64 → Option (List w8)
  /-- each replica's `ExecedUpTo[q]` -/
  execedUpTo : Nat → Nat → Int
  /-- each replica's executed instances, in execution order -/
  execLog : Nat → List InstId
  /-- the rest of the component each executor is executing, in execution order -/
  execCur : Nat → List InstId
  /-- the next command of `execCur`'s head -/
  execIdx : Nat → Nat
  /-- each key's global execution sequence (the slots touching it, with their commands) -/
  gexec : w64 → List (Slot × WCmd)
  /-- the fired outputs, by connection id -/
  fired : Nat → Option (KvsOutput (List w8))

/-- The start: the protocol's start, nothing proposed or executed. -/
def CSys.init (thrifty : Bool) : CSys where
  core := Sys.init thrifty
  outbox := fun _ _ => []
  ops := []
  proposeChan := fun _ => []
  owner := fun _ => none
  store := fun _ _ => none
  execedUpTo := fun _ _ => -1
  execLog := fun _ => []
  execCur := fun _ => []
  execIdx := fun _ => 0
  gexec := fun _ => []
  fired := fun _ => none

/-! ## The executor's view of a replica (`exec.go`, unchanged by EPaxos*) -/

/-- `x` is COMMITTED with commands and not yet executed (what `strongconnect` requires of a node it
visits: the code's status COMMITTED, not EXECUTED). -/
def CSys.ready (S : CSys) (i : Nat) (x : InstId) : Prop :=
  ∃ w, (S.core.rs i).inst x = some w ∧ stCOMMITTED ≤ w.status ∧ w.cmds ≠ none ∧ x ∉ S.execLog i

/-- The edge `x → y` `strongconnect` follows: `y.i ≤ x.deps[y.q]`. -/
def depEdge (σ : RState WCmd) (x y : InstId) : Prop :=
  ∃ w, σ.inst x = some w ∧ y.q < nR ∧ inDeps w.deps y = true

/-- `C` is a component `strongconnect` executes: non-empty, distinct, ready, closed (every edge out
of `C` reaches an executed instance or `C`), strongly connected inside `C`. -/
def CSys.sccReady (S : CSys) (i : Nat) (C : List InstId) : Prop :=
  C ≠ [] ∧ C.Nodup ∧ (∀ x ∈ C, S.ready i x) ∧
  (∀ x ∈ C, ∀ y, depEdge (S.core.rs i) x y → y ∈ S.execLog i ∨ y ∈ C) ∧
  (∀ x ∈ C, ∀ y ∈ C, x = y ∨
    Relation.TransGen (fun a b => depEdge (S.core.rs i) a b ∧ a ∈ C ∧ b ∈ C) x y)

/-- `nodeArray.Less` (fix E2): `(Seq, replica, instance)` lexicographically. -/
def sccLe (σ : RState WCmd) (a b : InstId) : Bool :=
  let sa : Int := ((σ.inst a).map (·.seq)).getD 0
  let sb : Int := ((σ.inst b).map (·.seq)).getD 0
  decide (sa < sb) || (sa == sb && (decide (a.q < b.q) || (a.q == b.q && decide (a.i ≤ b.i))))

/-- The component in execution order. -/
def sccSort (σ : RState WCmd) (C : List InstId) : List InstId := C.mergeSort (sccLe σ)

/-- `Command.Execute` on the store: a PUT stores the value (and returns `NIL`), a GET returns the
key's value or `NIL`, a SCAN the values of its range's present keys, in key order, concatenated;
anything else returns `NIL`. -/
def execOn (st : w64 → Option (List w8)) (c : WCmd) : (w64 → Option (List w8)) × List w8 :=
  if c.op = opPUT then (upd st c.key (some c.val), [])
  else if c.op = opGET then (st, (st c.key).getD [])
  else if c.op = opSCAN then (st, ((rangeKeys c).filterMap st).flatten)
  else (st, [])

/-- One iteration of `strongconnect`'s per-command loop on the store (`Dreply` is true): NONE does
nothing; with `w.lb.clientProposals` non-nil, `Execute` (and the reply, which the Iris layer sends
with the `fired` witness); otherwise a PUT is executed (a GET is not). -/
def execStoreAt (st : w64 → Option (List w8)) (w : InstRec WCmd) (idx : Nat) :
    w64 → Option (List w8) :=
  let c := (w.cmds.getD []).getD idx default
  if c.op = opNONE then st
  else match w.lb.bind (·.clientProposals) with
    | some _ => (execOn st c).1
    | none => if c.op = opPUT then (execOn st c).1 else st

/-! ## Slots and the global sequences -/

namespace CSys

/-- The command of a slot as replica state `σ` holds it. -/
def slotCmd (σ : RState WCmd) (s : Slot) : WCmd :=
  (((σ.inst s.1).bind (·.cmds)).getD []).getD s.2 default

/-- Command `c` touches key `k`: `k` is its key, or it is a SCAN and `k` is a key of its range. -/
def touches (c : WCmd) (k : w64) : Prop := c.key = k ∨ (c.op = opSCAN ∧ k ∈ rangeKeys c)

instance (c : WCmd) (k : w64) : Decidable (touches c k) := by unfold touches; infer_instance

/-- The slots (with their commands) of the instances `xs`, in order, whose command is not NONE and
touches key `k`. -/
def slotsOn (σ : RState WCmd) (xs : List InstId) (k : w64) : List (Slot × WCmd) :=
  xs.flatMap (fun x =>
    let cmds := ((σ.inst x).bind (·.cmds)).getD []
    ((List.range cmds.length).map (fun idx => ((x, idx), cmds.getD idx default))).filter
      (fun e => e.2.op ≠ opNONE ∧ touches e.2 k))

/-- The value of a key after a sequence: the last PUT's value. -/
def lastPut (seq : List (Slot × WCmd)) : Option (List w8) :=
  seq.foldl (fun v e => if e.2.op = opPUT then some e.2.val else v) none

/-- The output of command `c` after the sequences `G` of the keys it touches. -/
def outOf (G : w64 → List (Slot × WCmd)) (c : WCmd) : KvsOutput (List w8) :=
  if c.op = opGET then .got (lastPut (G c.key))
  else if c.op = opSCAN then .scanned (((rangeKeys c).filterMap (fun k => lastPut (G k))).flatten)
  else .done

/-- The part of a sequence before entry `e`. -/
def before (seq : List (Slot × WCmd)) (e : Slot × WCmd) : List (Slot × WCmd) :=
  seq.takeWhile (· ≠ e)

/-- The op of a slot: its owner's proposal at the slot's position. -/
def slotOp (S : CSys) (s : Slot) : Option (Proposal WCmd) := (S.owner s.1).bind (·[s.2]?)

/-- The slots of key `k` replica `i`'s executor has executed in the instance it is executing. -/
def curSlots (S : CSys) (i : Nat) (k : w64) : List (Slot × WCmd) :=
  match S.execCur i with
  | [] => []
  | x :: _ => (slotsOn (S.core.rs i) [x] k).filter (fun e => e.1.2 < S.execIdx i)

/-- Replica `i`'s executed sequence of key `k`. -/
def lexec (S : CSys) (i : Nat) (k : w64) : List (Slot × WCmd) :=
  slotsOn (S.core.rs i) (S.execLog i) k ++ S.curSlots i k

/-- The PUTs of a sequence. -/
def writes (seq : List (Slot × WCmd)) : List (Slot × WCmd) := seq.filter (fun e => e.2.op = opPUT)

/-- The abstract key-value state: the replay of the global per-key sequences. -/
def kv (S : CSys) : w64 → Option (List w8) := fun k => lastPut (S.gexec k)

/-- Slot `e` executed: if for the first time anywhere, its op fires with the output against the
global sequences, and it is appended to the sequence of every key it touches. -/
def fire (S : CSys) (e : Slot × WCmd) : CSys :=
  if e ∈ S.gexec e.2.key then S
  else
    let S' := match S.slotOp e.1 with
      | some p => { S with fired := upd S.fired p.cid (some (outOf S.gexec e.2)) }
      | none => S
    { S' with gexec := fun k => if touches e.2 k then S'.gexec k ++ [e] else S'.gexec k }

/-- The executor starts component `C` (sorted). -/
def startSCC (S : CSys) (i : Nat) (C : List InstId) : CSys :=
  { S with execCur := upd S.execCur i (sccSort (S.core.rs i) C), execIdx := upd S.execIdx i 0 }

/-- The executor runs command `execIdx i` of instance `x` (record `w`): the store as `execStoreAt`
leaves it, the next command, and the first execution's `fire` (not for NONE). -/
def execCmd (S : CSys) (i : Nat) (x : InstId) (w : InstRec WCmd) : CSys :=
  let idx := S.execIdx i
  let c := (w.cmds.getD []).getD idx default
  let S2 := { S with store := upd S.store i (execStoreAt (S.store i) w idx),
                     execIdx := upd S.execIdx i (idx + 1) }
  if c.op = opNONE then S2 else S2.fire ((x, idx), c)

/-- The executor ends instance `x` (`w.Status = EXECUTED`): appended to the log. -/
def instDone (S : CSys) (i : Nat) (x : InstId) (rest : List InstId) : CSys :=
  { S with execLog := upd S.execLog i (S.execLog i ++ [x]), execCur := upd S.execCur i rest,
           execIdx := upd S.execIdx i 0 }

/-! ## Handler steps -/

/-- Replica `i` is idle: no component being executed (the executor holds the instance lock through
a whole component). -/
def idle (S : CSys) (i : Nat) : Prop := S.execCur i = []

/-- The code fields of handler outputs `outs` of replica `i`: its sends appended to its outboxes,
its re-proposals to its `ProposeChan`; the core becomes `core'`. -/
def handle (S : CSys) (core' : Sys WCmd) (i : Nat) (outs : List (Out WCmd)) : CSys :=
  { S with core := core',
           outbox := upd S.outbox i (fun to => S.outbox i to ++ outs.filterMap (Out.sendTo to)),
           proposeChan := upd S.proposeChan i (S.proposeChan i ++ outs.filterMap Out.repOf) }

/-- The instance `handlePropose` creates at replica state `σ` (unless the row is full). -/
def newInst (σ : RState WCmd) : InstId := ⟨σ.id, (σ.crtInstance σ.id + 1).toNat⟩

/-- `handlePropose`'s row-full test (`crtInstance[id] + 1 >= MAX_INSTANCE - 1`). -/
def rowFull (σ : RState WCmd) : Prop := σ.crtInstance σ.id + 1 ≥ (MAX_INSTANCE : Int) - 1

instance (σ : RState WCmd) : Decidable (rowFull σ) := by unfold rowFull; infer_instance

/-- `handlePropose` at replica `i` on `batch` (a sub-multiset of its channel, removed from it); the
new instance (unless the row is full) is owned by the batch. -/
def propose (S : CSys) (i : Nat) (alive : Nat → Bool) (batch : List (Proposal WCmd)) : CSys :=
  let σ := S.core.rs i
  let r := hPropose σ alive batch
  let S1 := { S with proposeChan := upd S.proposeChan i ((S.proposeChan i).diff batch) }
  let S2 := if rowFull σ then S1 else { S1 with owner := upd S1.owner (newInst σ) (some batch) }
  S2.handle (S.core.apply i r.1 r.2) i r.2

/-- The message taken out of the stream `fr → to`, leaving `rest`, was handed to `SendMsg`: the
outbox (what was not) is untouched, a suffix of `rest`. -/
def handed (S : CSys) (fr to : Nat) (rest : List (Msg WCmd)) : Prop :=
  ∃ W, rest = W ++ S.outbox fr to

/-- Delivery of a message `m` of the stream `fr → to` (`rest` the others) to replica `to`. -/
def deliver (S : CSys) (fr to : Nat) (alive : Nat → Bool) (m : Msg WCmd) (rest : List (Msg WCmd)) :
    CSys :=
  let S' := { S.core with net := upd S.core.net fr (upd (S.core.net fr) to rest) }
  let r := hMsg (S'.rs to) alive m
  S.handle (S'.apply to r.1 r.2) to r.2

/-- `startRecoveryForInstance(x)` at replica `i`. -/
def recover (S : CSys) (i : Nat) (alive : Nat → Bool) (x : InstId) : CSys :=
  let r := hRecover (S.core.rs i) alive x
  S.handle (S.core.apply i r.1 r.2) i r.2

end CSys

open CSys in
/-- The steps. -/
inductive CStep : CSys → CSys → Prop where
  /-- a client's `PROPOSE` reaches replica `i`'s `ProposeChan`; its connection id is fresh, its
  command's range does not wrap -/
  | clientPropose (S : CSys) (i : Nat) (p : Proposal WCmd) :
      i < nR → p.cid ∉ S.ops.map (·.2.cid) → scanOk p.cmd →
      CStep S { S with ops := S.ops ++ [(i, p)],
                       proposeChan := upd S.proposeChan i (S.proposeChan i ++ [p]) }
  /-- the run loop's `handlePropose` on a non-empty sub-multiset of the channel (one proposal if
  the row is full); no client command is NONE (the protocol's premise, M2) -/
  | propose (S : CSys) (i : Nat) (alive : Nat → Bool) (batch : List (Proposal WCmd)) :
      i < nR → S.idle i → batch ≠ [] → batch.Subperm (S.proposeChan i) →
      (rowFull (S.core.rs i) → batch.length = 1) →
      (∀ p ∈ batch, EpCmd.isNone p.cmd = false) →
      CStep S (S.propose i alive batch)
  /-- the run loop handles a message of the stream `fr → to`, handed over -/
  | deliver (S : CSys) (fr to : Nat) (alive : Nat → Bool) (m : Msg WCmd) (rest : List (Msg WCmd)) :
      to < nR → S.idle to → Picked (S.core.net fr to) m rest → S.handed fr to rest →
      CStep S (S.deliver fr to alive m rest)
  /-- a message of the stream `fr → to`, handed over, is lost -/
  | lose (S : CSys) (fr to : Nat) (m : Msg WCmd) (rest : List (Msg WCmd)) :
      Picked (S.core.net fr to) m rest → S.handed fr to rest →
      CStep S { S with core := { S.core with net := upd S.core.net fr (upd (S.core.net fr) to rest) } }
  /-- `SendMsg` takes the head of replica `i`'s outbox to `to` (writes it, or drops it) -/
  | hand (S : CSys) (i to : Nat) (m : Msg WCmd) (rest : List (Msg WCmd)) :
      S.outbox i to = m :: rest →
      CStep S { S with outbox := upd S.outbox i (upd (S.outbox i) to rest) }
  /-- the run loop's `startRecoveryForInstance` on an executor's request -/
  | recover (S : CSys) (i : Nat) (alive : Nat → Bool) (x : InstId) :
      i < nR → S.idle i → x.q < nR → (x.i : Int) ≤ (S.core.rs i).crtInstance x.q →
      CStep S (S.recover i alive x)
  /-- `BeTheLeader` -/
  | beLeader (S : CSys) (i : Nat) :
      i < nR →
      CStep S { S with core := { S.core with rs := upd S.core.rs i { S.core.rs i with isLeader := true } } }
  /-- the executor starts a component -/
  | execSCC (S : CSys) (i : Nat) (C : List InstId) :
      i < nR → S.idle i → S.sccReady i C → CStep S (S.startSCC i C)
  /-- the executor runs the next command of the instance it is executing -/
  | execCmd (S : CSys) (i : Nat) (x : InstId) (rest : List InstId) (w : InstRec WCmd) :
      i < nR → S.execCur i = x :: rest → (S.core.rs i).inst x = some w →
      S.execIdx i < (w.cmds.getD []).length →
      CStep S (S.execCmd i x w)
  /-- the executor ends the instance it is executing (all its commands run) -/
  | instDone (S : CSys) (i : Nat) (x : InstId) (rest : List InstId) (w : InstRec WCmd) :
      i < nR → S.execCur i = x :: rest → (S.core.rs i).inst x = some w →
      S.execIdx i = (w.cmds.getD []).length →
      CStep S (S.instDone i x rest)
  /-- the executor's scan moves `ExecedUpTo[q]` over an executed instance -/
  | execBump (S : CSys) (i q : Nat) :
      i < nR → q < nR → (⟨q, (S.execedUpTo i q + 1).toNat⟩ : InstId) ∈ S.execLog i →
      CStep S { S with execedUpTo := upd S.execedUpTo i (upd (S.execedUpTo i) q (S.execedUpTo i q + 1)) }

/-- Reachability. -/
inductive CReach : CSys → CSys → Prop where
  | refl (S : CSys) : CReach S S
  | step (S S' S'' : CSys) : CReach S S' → CStep S' S'' → CReach S S''

/-- The reachable code-level systems. -/
def CReachable (S : CSys) : Prop := ∃ thrifty, CReach (CSys.init thrifty) S

/-! ## Every step is a protocol step of `core`, or none -/

/-- `handlePropose` as a protocol step (the one place that names `Step.propose`'s premises: M2 adds
"no proposed command is NONE", `hn`). -/
theorem propose_core_step (S : Sys WCmd) (i : Nat) (alive : Nat → Bool)
    (batch : List (Proposal WCmd)) (hi : i < nR) (hb : batch ≠ [])
    (hn : ∀ p ∈ batch, EpCmd.isNone p.cmd = false) :
    Step S (let r := hPropose (S.rs i) alive batch; S.apply i r.1 r.2) :=
  Step.propose S i alive batch hi hb hn

theorem reach_one {S S' : Sys WCmd} (h : Step S S') : Reach S S' :=
  Reach.step _ _ _ (Reach.refl _) h

theorem reach_trans {S S' S'' : Sys WCmd} (h : Reach S S') (h' : Reach S' S'') : Reach S S'' := by
  induction h' with
  | refl => exact h
  | step _ _ _ hs ih => exact Reach.step _ _ _ ih hs

theorem CStep.core {S S' : CSys} (h : CStep S S') : Reach S.core S'.core := by
  cases h with
  | clientPropose => exact Reach.refl _
  | propose i alive batch hi _ hb _ _ hn =>
    exact reach_one (propose_core_step S.core i alive batch hi hb hn)
  | deliver fr to alive m rest hto _ hnet _ =>
    exact reach_one (Step.deliver S.core fr to alive m rest hto hnet)
  | lose fr to m rest hnet _ => exact reach_one (Step.lose S.core fr to m rest hnet)
  | hand => exact Reach.refl _
  | recover i alive x hi _ hq hx => exact reach_one (Step.recover S.core i alive x hi hq hx)
  | beLeader i hi => exact reach_one (Step.beLeader S.core i hi)
  | execSCC => exact Reach.refl _
  | execCmd i x rest w =>
    unfold CSys.execCmd CSys.fire; dsimp only; split
    · exact Reach.refl _
    · split
      · exact Reach.refl _
      · split <;> exact Reach.refl _
  | instDone => exact Reach.refl _
  | execBump => exact Reach.refl _

theorem CReach.core {S S' : CSys} (h : CReach S S') : Reach S.core S'.core := by
  induction h with
  | refl => exact Reach.refl _
  | step _ _ _ hs ih => exact reach_trans ih (CStep.core hs)

/-- **The protocol's theorems hold of a reachable code-level system's core.** -/
theorem CReachable.core {S : CSys} (h : CReachable S) : Reachable S.core := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, h.core⟩

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

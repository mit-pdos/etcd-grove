/-
The EPaxos* system (`Sys`) and its steps (`Step`): the replicas' `RState`s, the peer streams, and
the ghost history (every message sent, every event). M1 of notes/epaxos-optimized-quorum-plan.md
(§10).

**The network is a bag per ordered pair of replicas** (`net fr to`, oldest first): a delivery or a
loss takes any message of it (`Picked`). The driver's TCP connections are FIFO, but the replica hands
each decoded message to its run loop from a goroutine of its own, through one channel per message
type (`replica/replica.go`, `replicaListener`), so a peer's messages are handled in any order (helper
h148's reorder scenarios, `epaxos/star_reorder_test.go`). There is no duplication and no resend: each
message sent is delivered at most once, which is what the code's per-message reply counting
(PreAcceptOKs, AcceptOKs) relies on.

**Crashes** are crash-stop: a replica that stops takes no more steps, which the step relation
allows (nothing forces a step). Its streams' contents may still be delivered or lost.

A step's `alive` is the values `r.alive(q)` returns during the step's broadcasts (any function:
the framework writes `r.Alive` at any time). It matters only for `hPropose` (`preAcceptsSent`);
the other broadcasts' code sends are a subsequence of the model's (`bcastAcceptOf`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.State

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `rest` is the stream `l` with one occurrence of `m` taken out, anywhere in it. -/
def Picked {α : Type} (l : List α) (m : α) (rest : List α) : Prop :=
  ∃ l1 l2, l = l1 ++ m :: l2 ∧ rest = l1 ++ l2

/-- The system: the replicas `0 .. n-1`, the streams, the ghost history. -/
structure Sys (C : Type) where
  /-- replica `i`'s protocol state -/
  rs : Nat → RState C
  /-- the messages from `fr` to `to` sent, not yet delivered or lost, oldest first -/
  net : Nat → Nat → List (Msg C)
  /-- ghost: every message ever sent, `(fr, to, m)` -/
  sent : List (Nat × Nat × Msg C)
  /-- ghost: every event, with its replica -/
  evs : List (Nat × Ev C)
  /-- ghost: every re-proposal `committedHere` made, with its replica -/
  reproposed : List (Nat × Proposal C)

/-- The initial system (every replica as `epaxos.New` leaves it). -/
def Sys.init (thrifty : Bool) : Sys C where
  rs := RState.init thrifty
  net := fun _ _ => []
  sent := []
  evs := []
  reproposed := []

/-- Apply replica `i`'s handler result: its new state, its messages appended to its streams and
logged, its events and re-proposals logged. -/
def Sys.apply (S : Sys C) (i : Nat) (σ : RState C) (outs : List (Out C)) : Sys C :=
  outs.foldl (fun S o => match o with
    | .send to m => { S with net := upd S.net i (upd (S.net i) to (S.net i to ++ [m])),
                             sent := S.sent ++ [(i, to, m)] }
    | .repropose p => { S with reproposed := S.reproposed ++ [(i, p)] }
    | .ev e => { S with evs := S.evs ++ [(i, e)] })
    { S with rs := upd S.rs i σ }

/-- The steps. -/
inductive Step : Sys C → Sys C → Prop where
  /-- replica `i` takes a batch of proposals (`handlePropose`). No proposed command is a `NONE`
  op: `handlePropose` accepts any op, but a batch that is one `NONE` command is `isNop`, and
  `invalidating` skips a committed Nop, so a conflicting command can commit without it in its
  deps and a later recovery of it commits `nopVal`, a value different from the one it was
  fast-committed with: Agreement (and `fastSafe`) would be false of the model (the trace: helper
  h134's design, §0, recorded in `nonissues/epaxos-star-none-op-proposal-breaks-agreement.md`).
  The driver (`examples/epaxosnet`) proposes only GET, PUT and SCAN, which discharges the premise
  (M3). -/
  | propose (S : Sys C) (i : Nat) (alive : Nat → Bool) (props : List (Proposal C)) :
      i < nR → props ≠ [] → (∀ p ∈ props, EpCmd.isNone p.cmd = false) →
      Step S (let r := hPropose (S.rs i) alive props; S.apply i r.1 r.2)
  /-- replica `to` handles a message from `fr`, any of those in flight -/
  | deliver (S : Sys C) (fr to : Nat) (alive : Nat → Bool) (m : Msg C) (rest : List (Msg C)) :
      to < nR → Picked (S.net fr to) m rest →
      Step S (let S' := { S with net := upd S.net fr (upd (S.net fr) to rest) }
              let r := hMsg (S'.rs to) alive m; S'.apply to r.1 r.2)
  /-- a message from `fr` to `to`, any of those in flight, is lost -/
  | lose (S : Sys C) (fr to : Nat) (m : Msg C) (rest : List (Msg C)) :
      Picked (S.net fr to) m rest →
      Step S { S with net := upd S.net fr (upd (S.net fr) to rest) }
  /-- replica `i`'s executor asks for the recovery of `x` (`startRecoveryForInstance`), at any
  time, for any instance up to `crtInstance[x.q]` (`executeCommands` recovers only those: a
  recovery of an instance nobody proposed would let its owner's later `startPhase1` overwrite a
  promise, review watch item 5; unlike `Epaxos/`'s model, which lets any in-range instance be
  recovered) -/
  | recover (S : Sys C) (i : Nat) (alive : Nat → Bool) (x : InstId) :
      i < nR → x.q < nR → (x.i : Int) ≤ (S.rs i).crtInstance x.q →
      Step S (let r := hRecover (S.rs i) alive x; S.apply i r.1 r.2)
  /-- replica `i` becomes the leader (`BeTheLeader`) -/
  | beLeader (S : Sys C) (i : Nat) :
      i < nR → Step S { S with rs := upd S.rs i { S.rs i with isLeader := true } }

/-- Reachability. -/
inductive Reach : Sys C → Sys C → Prop where
  | refl (S : Sys C) : Reach S S
  | step (S S' S'' : Sys C) : Reach S S' → Step S' S'' → Reach S S''

/-- The reachable systems (from the initial one, thrifty or not). -/
def Reachable (S : Sys C) : Prop := ∃ thrifty, Reach (Sys.init thrifty) S

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

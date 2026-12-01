/-
**The client's hooks** (#68 H2b, `notes/hraft-antithesis-h2-refinement.md` §5): the parameters of raft's
contracts that its client chooses, so that a client that watches raft (the traced deployment's tracer)
can learn, at its report points, what raft knows. One bundle `RaftHooks GF`, a field of raft's context
(`core.RCtx.hk`), passed to the transport's, the RPC channel's and the FSM's contracts (`iface/Net.lean`,
`iface/FSM.lean`); raft's own window families, observer filter and specs reach it through `rc.hk`.

* `net` (R1, R2, R5): the annotations a message carries besides raft's protocol facts. A request
  delivered to `j` carries its sender's term token (`term`, for an append, a vote and an install
  request), a vote request its vote token (`vote`), every request its own annotation (`req`: an
  append's copy token, a TimeoutNow's fact) and an exclusive flight token (`flight`); `j`'s answer on
  the request's response channel carries `done`, made from the flight token at `Respond` (R5); a
  response returned to the requester carries its responder's annotation (`resp`; a vote or pre-vote
  response its responder's term token, `term`).
* `elect` (R3, R6): the client's mirror of the role (`role`, helper rx): raft keeps it in its `state`
  cell's invariant, the client's law `core.roleLaw` moves it at every store of the cell (`setState`), and
  `Raft.State()` lets the client read it with the cell (its third form);
* `commit` (R4): the commit indexes restored at boot.

A client that watches nothing instantiates `RaftHooks.trivial` (every predicate `True`): the kits.
-/
module

public import Perennial.Proof.ProofPrelude
public import Dsverify.Proof.github_com.hashicorp.raft.proto.Model
public import Perennial.Golang.Theory.IrisTactics
public import Perennial.Golang.Theory.Chan.Idioms.Spsc

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.hashicorp.raft

open proto

/-- **A request, as the hooks see it**: the protocol-level fields of each of the five kinds raft sends
(`aeReq`'s, `rvReq`'s, `pvReq`'s, `tnReq`'s, `isReq`'s): an AppendEntries from `snd` of term `T` with
previous entry `(prev, pt)`, entries `ents` and commit index `lci`; a RequestVote of candidate `c` in
`T` with last entry `(li, lt)`; a pre-vote of `c` for `T` with last entry `(li, lt)` (#68 H2b, helper ho: P4), sent in the candidate's pre-election epoch `e` (a ghost field, helper hr: P5-G1, so that its answer names the round it answers); a TimeoutNow from `c`; an InstallSnapshot
from `snd` of term `T` for the snapshot `(s, st)`. -/
inductive NetMsg where
  | ae (snd : SID) (T prev pt : Nat) (ents : RLog) (lci : Nat)
  | rv (c : SID) (T li lt : Nat)
  | pv (c : SID) (T li lt : Nat) (e : Nat)
  | tn (c : SID)
  | is (snd : SID) (T s st : Nat)

/-- **The network hooks** (R1, R2, R5): what a message carries for the client besides raft's facts.
- `term j t` (persistent): `j` was in term `t` as the client sees it (a term token). A request of
  term `T` from `snd` carries `term snd T` (appends, votes, installs); a vote response of `j` carries
  `term j rt` of its term, a pre-vote response the same unless its term is the request's;
- `vote c T li lt` (persistent): `c`'s election in `T` with last entry `(li, lt)` (the vote fact's
  token), carried by its vote requests;
- `req j m`: the rest of request `m`'s annotation as delivered to `j` (exclusive: an append's copy);
- `resp j m ok rt` (persistent): the annotation of `j`'s response to `m` (success or grant `ok`, term
  `rt`), returned to the requester;
- `flight j m`: the token of request `m` handed to `j`'s raft (exclusive; R5): raft lends it to the
  windows of the log writes it makes for `m` (`core.winFlight`) and spends it at its `Respond`;
- `done j m γc ok rt`: what `j`'s response to `m` (success or grant `ok`, term `rt`) on the response
  channel of spsc names `γc` carries back to the channel's owner (R5; `raftAnn`'s response annotation): raft makes it at its `Respond` from the flight
  token, by the client's law `core.respLaw` (with the stores' contents then, `iface.respFresh`);
- `tn j` (persistent): `j` received a TimeoutNow (carried by every TimeoutNow delivered to `j`). -/
structure NetHooks (GF : BundledGFunctors) where
  term : SID → Nat → IProp GF
  vote : SID → Nat → Nat → Nat → IProp GF
  req : SID → NetMsg → IProp GF
  resp : SID → NetMsg → Bool → Nat → IProp GF
  flight : SID → NetMsg → IProp GF
  /-- (R5) `done j m γc ok rt`: `j`'s answer to `m` on the channel `γc`, made at its `Respond` from `flight j m`
  and `chan j m γc` (`core.respLaw`); it names the channel (#68 H2b, helper da: hook class (a)), so a `done` is
  only ever carried by the answer on its own channel. -/
  done : SID → NetMsg → SpscNames → Bool → Nat → IProp GF
  /-- (R5) `fseen j m` (persistent): `m` is a request handed to `j`'s raft as its request in flight, minted
  from its flight token (`fseen_mint`); `appendEntries` records it in a follower commit's provenance
  (`core.cidxProv`), so the client knows which request a commit index was learnt from. -/
  fseen : SID → NetMsg → IProp GF
  /-- (#68 H2b, helper fm: C3'') `chan j m γc`: the request `m` delivered to `j` is answered on the response
  channel of spsc names `γc` (exclusive, made by whoever made the channel; `rpcP` carries it with the channel's
  producer token, under the same names). Raft passes it to the client's response law (`core.respLaw`), so
  that the client knows on which channel the answer it lets raft make is sent. `True` by default. -/
  chan : SID → NetMsg → SpscNames → IProp GF := fun _ _ _ => iprop(True)
  /-- (#68 H2b, helper fmc: Q1) `tie j pw`: raft's pending-write record of `j`'s running context is named `pw`
  (`NewRaft` takes it, `srvDurInv` keeps it, `core.respLaw` gets it), so that the client knows the half it is lent
  at an answer is the one the windows of its writes split. Persistent by use (always under `□`). `True` by
  default. -/
  tie : SID → GName → IProp GF := fun _ _ => iprop(True)
  /-- (#68 H2b, helper hc: FC2) `tieC j ci`: the commit index's monotone ghost of `j`'s running context is named `ci`
  (`NewRaft` takes it, `srvDurInv` keeps it), so that the client can read the commit lower bound a success answer to an
  AppendEntries carries (`iface.aeRespQ`, `ChanAnn.tc`) as one of its raft's commit index (`core.cidxLb`). Persistent
  by use (always under `□`). `True` by default. -/
  tieC : SID → GName → IProp GF := fun _ _ => iprop(True)
  /-- (#68 H2b, helper hl: R7) `hb`: a success answer on raft's RPC channel (`iface.raftAnn`) to a heartbeat-shaped
  AppendEntries may come without its acknowledgement (`iface.aeRespQ`'s `isHb` disjunct, `ChanAnn.hb`). Raft's channel
  is answered by `appendEntries`, which always acknowledges; the disjunct is the heartbeat handler's
  (`processHeartbeat`, `iface.hbAnn`), which a transport may answer on the same channel. `True` by default; a client
  whose transport registers no heartbeat handler may take `False`. -/
  hb : Prop := True
  /-- `tn j`: `j` received a TimeoutNow (persistent; the client reported its receipt). -/
  tn : SID → IProp GF
  term_pers : ∀ j t, Persistent (term j t)
  vote_pers : ∀ c T li lt, Persistent (vote c T li lt)
  resp_pers : ∀ j m ok rt, Persistent (resp j m ok rt)
  /-- (#68 H2b, helper lcc) the term and response annotations are timeless (a leader's crash state keeps its
  election's, `core.ldrFacts`) -/
  term_tl : ∀ j t, Timeless (term j t) := by intros; infer_instance
  resp_tl : ∀ j m ok rt, Timeless (resp j m ok rt) := by intros; infer_instance
  tn_pers : ∀ j, Persistent (tn j)
  fseen_pers : ∀ j m, Persistent (fseen j m)
  /-- (#68 H2b, helper hc: FC1) the answer's `done` is persistent: `appendEntries` records it in a follower commit's
  provenance (`core.cidxWhy`), naming the delivery (its channel `γc`) the commit was learnt from. -/
  done_pers : ∀ j m γc ok rt, Persistent (done j m γc ok rt) := by intros; infer_instance
  /-- (R5) The flight token gives `fseen` (the client's flight token holds it). -/
  fseen_mint : ∀ j m, flight j m ⊢ flight j m ∗ fseen j m

/-- **The election hooks** (R3, R6). `role j st` (#68 H2b, helper rx; exclusive; `True` by default): the
client's mirror of `j`'s role, `st` the value of `j`'s `state` cell. `NewRaft`'s caller gives it at `Follower`;
raft keeps it in the cell's invariant (`core.stateCell`) and moves it at every store of the cell, by the
client's law (`core.roleLaw`, `NewRaft`'s premise), in the same atomic step; `Raft.State()` hands it to the
client at its read, with the value read (`Raft.State.spec`'s third form). -/
structure ElectHooks (GF : BundledGFunctors) where
  role : SID → w32 → IProp GF := fun _ _ => iprop(True)
  /-- (#68 H2b, helper lc) `ready j` (exclusive; `True` by default): **no role change of `j` is awaiting its
  observers**. `NewRaft`'s caller gives it; raft keeps it in the `state` cell's invariant, hands it to the role law
  at each store of the cell (`core.roleLaw`), and gets it back from the client at the end of that `setState`
  (`roleLaw`'s second part, the observation's return), so a role change's observation is always settled before the
  next role change. -/
  ready : SID → IProp GF := fun _ => iprop(True)
  /-- (#68 H2b, helper lc) `due j st k` (exclusive; `True` by default): **the observation of `j`'s role change to
  `st`**, minted by the role law at the change, passed by `Raft.observe` to every registered observer's filter and
  handed back by `setState` (`roleLaw`'s second part). `k = 1`: the client had registered an observer at the change
  (the role law then gives raft its registration, `core.obsRegW`), so a filter must run (`k ≠ 1` after it); `k ≠ 1`:
  settled (no observer was registered, or a filter ran). (#68 H2b, helper af) `T` is the term of the protocol state the
  change was made at (`roleLaw`'s `s.term`: for `Leader`, the term led), so the client can tie what it records for the
  observation to the term `setState` gives back. -/
  due : SID → w32 → Nat → Nat → IProp GF := fun _ _ _ _ => iprop(True)
  /-- (#68 H2b, helper lcc) `ran j T` (persistent; `True` by default): **`j`'s election write of `T` was made**, as
  the client saw it: the stable store gives it back with the election's term write (`core.winPost`), `electSelf`
  returns it, the candidacy carries it to `setState(Leader)`, and the leader's observers and crash state hold it
  (`core.obsArg`, `core.ldrFacts`). -/
  ran : SID → Nat → IProp GF := fun _ _ => iprop(True)
  ran_pers : ∀ j T, Persistent (ran j T) := by intros; infer_instance
  ran_tl : ∀ j T, Timeless (ran j T) := by intros; infer_instance
  /-- (#68 H2b, helper tn) `led j T` (persistent; `True` by default): **`j` was observed as the leader** of the
  term `T`: the client gives it back with the observation of `j`'s change to `Leader` (`core.roleLaw`'s second part),
  (helper af) at the term `j` leads (`setState`'s `s.term`, raft's protocol state, lent to the client then), `setState`
  returns it, the main goroutine keeps it while leader (`core.mainOwn`), and the leader loop hands it to its
  transfers' `TimeoutNow` and its replication goroutines' `AppendEntries` (`isTransport`'s premises). -/
  led : SID → Nat → IProp GF := fun _ _ => iprop(True)
  led_pers : ∀ j T, Persistent (led j T) := by intros; infer_instance
  /-- (#68 H2b, helper hk: X1, design G) `tnSt j b` (exclusive, two-state; `True` by default): **the TimeoutNow
  token**. `NewRaft`'s caller gives it at `false`; the main goroutine owns it (`core.mainOwnAt`'s slot). The client's
  response law at a TimeoutNow (`core.respLaw`, `core.tnArg`) takes it and returns it `true`; its role law
  (`core.roleLaw`) at a change to a role other than `Candidate` takes it and returns it `false`; an election's term
  write lends it in its window (`core.winElect`: `true` justifies an election without a pre-election) and the store
  gives it back `false` (`core.winPost`). -/
  tnSt : SID → Bool → IProp GF := fun _ _ => iprop(True)
  /-- (#68 H2b, helper hr: P5a, notes §12.6.1) `pvSt j o` (exclusive; `True` by default): **the pre-election epoch
  token**. `NewRaft`'s caller gives it at `none`; the main goroutine owns it (`core.mainOwnAt`'s slot, `none` unless a
  candidate). The client's open law (`core.pvOpen`, at `preElectSelf`) takes it and returns it at `some (e, T, li, lt)`:
  main is in the pre-election epoch `e` for the request of term `T` with last entry `(li, lt)`. Every store of the role
  (`core.roleLaw`, `Candidate` too: P5-G3) and the election's term write (`core.winPost`) give it back at `none`; the
  election's window lends it (`core.winElect`: a pre-election won cites its epoch), and a follower's log write's window
  lends it at `none` (`core.winFlight`). -/
  pvSt : SID → Option (Nat × Nat × Nat × Nat) → IProp GF := fun _ _ => iprop(True)
  /-- (#68 H2b, helper hr: P5b, P5d) `pvRd j e T li lt` (persistent; `True` by default): **`j`'s pre-election epoch `e`
  was opened for the request of term `T` with last entry `(li, lt)`**: the client's open law (`core.pvOpen`) gives it
  with the epoch, `preElectSelf`'s goroutines pass it to the transport with each pre-vote request (`isTransport`). -/
  pvRd : SID → Nat → Nat → Nat → Nat → IProp GF := fun _ _ _ _ _ => iprop(True)
  pvRd_pers : ∀ j e T li lt, Persistent (pvRd j e T li lt) := by intros; infer_instance

/-- **The commit hooks** (R4): `boot c`, a commit index `c` restored at boot (`RestoreCommittedLogs` on:
`NewRaft`'s caller gives every `boot c` then; a client with the option off may take `False`). Persistent;
`True` by default. The rest of a commit index's provenance (`core.cidxProv`) is written in raft's facts and
the network hooks' response annotations (`respAnn`). -/
structure CommitHooks (GF : BundledGFunctors) where
  boot : Nat → IProp GF := fun _ => iprop(True)
  boot_pers : ∀ c, Persistent (boot c) := by intros; infer_instance

/-- (#68 H2b, hook R9) **A store write, as the image hooks see it**: a log store's `StoreLogs` at `first` of
`es` or `DeleteRange(mn, mx)`, a stable store's `SetUint64(key, v)` or `Set(key, vb)`. -/
inductive WOp where
  | store (first : Nat) (es : RLog)
  | del (mn mx : Nat)
  | setU (key : List w8) (v : Nat)
  | set (key vb : List w8)

/-- (#68 H2b, hook R9) **The image hooks**: at each step of raft that moves its server's image
(`gprot.imgQ`, the client's quarter), raft calls the client's image law (`core.imgLaw`), whose
invariants are under `N`; at a store write's commit, the store hands raft `ar i op` (the client's
evidence that the write is announced), and raft hands back `cl i op` (the evidence that its step was
made), both through the store contracts (`iface/Stores.lean`). A client that watches nothing: `True`. -/
structure ImgHooks (GF : BundledGFunctors) where
  N : Namespace := nroot .@ "hraftimg"
  ar : SID → WOp → IProp GF := fun _ _ => iprop(True)
  cl : SID → WOp → IProp GF := fun _ _ => iprop(True)
  /-- (#68 H2b, helper fy) **A write window's deposit receipt**: what a store that took the second quarter of the
  window's pending-write record `g` (`pwW`, the client's deposit) leaves in its place, for raft to lend at the
  write's step. None by default (`False`: the window comes back as lent). -/
  wb : SID → GName → IProp GF := fun _ _ => iprop(False)
  /-- `N` is apart from raft's (`raftN`), the protocol's (`gprotN`) and the stores' (`storeN`)
  namespaces, which raft holds open where it calls the law. -/
  N_disj : (↑N : CoPset) ## ↑(nroot .@ "raft" : Namespace) ∧ (↑N : CoPset) ## ↑(nroot .@ "gprot" : Namespace) ∧
    (↑N : CoPset) ## ↑(nroot .@ "hraftstore" : Namespace) := by solve_ndisj

/-- **The client's hooks** of one raft deployment (the same at every server: a message's annotations are
produced by its sender's side and consumed by its receiver's). -/
structure RaftHooks (GF : BundledGFunctors) where
  net : NetHooks GF
  elect : ElectHooks GF
  commit : CommitHooks GF
  /-- (#68 H2b, hook R9) -/
  img : ImgHooks GF := {}
  /-- (#68 H2b, helper rb: sd's finding 2, route B) **No snapshot ever exists**: every server's snapshot
  store keeps its latest snapshot `none` (its contract's `snapNone` clause, `iface/Stores.lean`), so its log
  store is never compacted and the leaders never send one. Raft then proves the binding's `lci < c` at a
  follower's reply (`gprot.lcW`): the failure answers carry `failW` and the requests `lcBelow`
  (`iface/Net.lean`'s `aeFail`, `aePrev`). `false` (the default: the kits) asks nothing. **When H4 restores
  snapshots, `noSnap` must go or be set `false` everywhere**, and route A's two gaps
  (`notes/hraft-antithesis-plan.md`, "H4: required work deferred from H2b") be proved first. -/
  noSnap : Bool := false

section inst
variable {GF : BundledGFunctors}

instance NetHooks.term_persistent (h : NetHooks GF) (j : SID) (t : Nat) : Persistent (h.term j t) :=
  h.term_pers j t

instance NetHooks.vote_persistent (h : NetHooks GF) (c : SID) (T li lt : Nat) :
    Persistent (h.vote c T li lt) :=
  h.vote_pers c T li lt

instance NetHooks.fseen_persistent (h : NetHooks GF) (j : SID) (m : NetMsg) : Persistent (h.fseen j m) :=
  h.fseen_pers j m

instance NetHooks.tn_persistent (h : NetHooks GF) (j : SID) : Persistent (h.tn j) := h.tn_pers j

instance NetHooks.done_persistent (h : NetHooks GF) (j : SID) (m : NetMsg) (γc : SpscNames) (ok : Bool) (rt : Nat) :
    Persistent (h.done j m γc ok rt) :=
  h.done_pers j m γc ok rt

instance NetHooks.resp_persistent (h : NetHooks GF) (j : SID) (m : NetMsg) (ok : Bool) (rt : Nat) :
    Persistent (h.resp j m ok rt) :=
  h.resp_pers j m ok rt

instance ElectHooks.ran_persistent (h : ElectHooks GF) (j : SID) (T : Nat) : Persistent (h.ran j T) :=
  h.ran_pers j T

instance ElectHooks.led_persistent (h : ElectHooks GF) (j : SID) (T : Nat) : Persistent (h.led j T) :=
  h.led_pers j T

instance ElectHooks.pvRd_persistent (h : ElectHooks GF) (j : SID) (e T li lt : Nat) : Persistent (h.pvRd j e T li lt) :=
  h.pvRd_pers j e T li lt

instance ElectHooks.ran_timeless (h : ElectHooks GF) (j : SID) (T : Nat) : Timeless (h.ran j T) :=
  h.ran_tl j T

instance NetHooks.term_timeless (h : NetHooks GF) (j : SID) (t : Nat) : Timeless (h.term j t) := h.term_tl j t

instance NetHooks.resp_timeless (h : NetHooks GF) (j : SID) (m : NetMsg) (ok : Bool) (rt : Nat) :
    Timeless (h.resp j m ok rt) := h.resp_tl j m ok rt

instance CommitHooks.boot_persistent (h : CommitHooks GF) (c : Nat) : Persistent (h.boot c) :=
  h.boot_pers c

/-- The network hooks of a client that watches nothing: every annotation `True`. -/
def NetHooks.trivial : NetHooks GF where
  term := fun _ _ => iprop(True)
  vote := fun _ _ _ _ => iprop(True)
  req := fun _ _ => iprop(True)
  resp := fun _ _ _ _ => iprop(True)
  flight := fun _ _ => iprop(True)
  done := fun _ _ _ _ _ => iprop(True)
  fseen := fun _ _ => iprop(True)
  tn := fun _ => iprop(True)
  term_pers := fun _ _ => by infer_instance
  vote_pers := fun _ _ _ _ => by infer_instance
  resp_pers := fun _ _ _ _ => by infer_instance
  tn_pers := fun _ => by infer_instance
  fseen_pers := fun _ _ => by infer_instance
  done_pers := fun _ _ _ _ _ => by infer_instance
  fseen_mint := fun _ _ => by iintro H; isplitl [H] <;> itrivial

/-- **The hooks of a client that watches nothing** (the kits). -/
def RaftHooks.trivial : RaftHooks GF := { net := NetHooks.trivial, elect := {}, commit := {} }

/-- (#68 H2b, helper fmc: Q1) The trivial hooks' tie holds. -/
theorem RaftHooks.tie_trivial (i : SID) (g : GName) : ⊢ □ (RaftHooks.trivial (GF := GF)).net.tie i g := by
  simp only [RaftHooks.trivial, NetHooks.trivial]
  iintro !>; itrivial

/-- (#68 H2b, helper hc: FC2) The trivial hooks' commit tie holds. -/
theorem RaftHooks.tieC_trivial (i : SID) (g : GName) : ⊢ □ (RaftHooks.trivial (GF := GF)).net.tieC i g := by
  simp only [RaftHooks.trivial, NetHooks.trivial]
  iintro !>; itrivial

end inst

end github_com.hashicorp.raft

end Perennial

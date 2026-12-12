/-
Port of `election_proof/defs.v` (at 857d09190): shared vocabulary for the election
proof.

Lean notes:
* The Rocq records `logstate.t`, `nstate.t`, `inflights.t`, `progress.t`, `trk.t`
  and the inductives `prole.t`, `prstate.t` are `LogState`, `NState`, `Inflights`,
  `Progress`, `Trk`, `PRole`, `PRState` (in namespace `Perennial.EtcdGrove`, so
  distinct from the Goose types `tracker.Inflights` and `tracker.Progress`); fields
  are lowerCamel (`sent_commit` → `sentCommit`, `max_bytes` → `maxBytes`).
  Constructors are lowerCamel (`prole.PreCandidate` → `PRole.preCandidate`).
* The Rocq tactics `w32_ne`, `intros_ambient` and `logstate_simpl` have no
  counterpart (`decide`, the section variables and `simp only [...]` do their jobs).
* stdpp's `map_imap` has no counterpart on `GMap`; `GMap.imap` below is the one this
  file needs (with `GMap.lookup_imap`).
* Lemma names keep the lowerCamel definition name the old port used
  (`nstateWf_becomeFollower`, `toPState_sendMsgs`, `replSends_prvals`).

**Shared vocabulary for the Raft proof**
-/
module

public import Proof.go_etcd_io.raft.v3.Base
public import Proof.go_etcd_io.raft.v3.Protocol

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial

/-- stdpp's `map_imap`: a map whose value at `k` is `f k v`, where the map has `v`. -/
def GMap.imap {K : Type _} {V V' : Type _} [DecidableEq K] (f : K → V → Option V')
    (m : GMap K V) : GMap K V' :=
  ⟨fun k => (m.lookup k).bind (f k),
   by
    obtain ⟨l, hl⟩ := m.finite
    refine ⟨l, fun k h => hl k ?_⟩
    cases e : m.lookup k <;> simp_all⟩

theorem GMap.lookup_imap {K : Type _} {V V' : Type _} [DecidableEq K]
    (f : K → V → Option V') (m : GMap K V) (k : K) :
    (GMap.imap f m) !! k = (m !! k).bind (f k) := rfl

namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

/-! ## Physical roles (2026-10-04, pre-vote)

`r.state` has four values; the protocol's `Role` (`Protocol/Model.lean`) has three.
`preCandidate` (`StatePreCandidate`, `becomePreCandidate`) is an implementation detail
of pre-vote: protocol-wise a pre-candidate is a follower with no leader and an empty
tally (`toPState` below; notes/raft-replication-model.md, "Phase 3 ... Pre-vote"). -/

inductive PRole where
  | follower | candidate | leader | preCandidate
  deriving DecidableEq, Inhabited

/-- The protocol reading of a physical role. -/
def proleRole : PRole → Role
  | .follower | .preCandidate => .follower
  | .candidate => .candidate
  | .leader => .leader

theorem proleRole_leader (ro : PRole) : proleRole ro = .leader ↔ ro = .leader := by
  cases ro <;> simp [proleRole]

theorem proleRole_not_leader (ro : PRole) (Hne : ro ≠ .leader) : proleRole ro ≠ .leader :=
  fun Hr => Hne ((proleRole_leader ro).1 Hr)

/-! ## Message-type constants, as Lean values

`raftpb.MessageType` is a `w32`; the Goose constants are opaque `val`s, so we name the
underlying numbers (`raftpb.v:74-120`). -/

def MsgHup : w32 := W32 0
def MsgProp : w32 := W32 2
def MsgApp : w32 := W32 3
def MsgAppResp : w32 := W32 4
def MsgVote : w32 := W32 5
def MsgVoteResp : w32 := W32 6
def MsgSnap : w32 := W32 7
def MsgHeartbeat : w32 := W32 8
def MsgHeartbeatResp : w32 := W32 9
def MsgReadIndex : w32 := W32 15
def MsgReadIndexResp : w32 := W32 16
def MsgPreVote : w32 := W32 17
def MsgPreVoteResp : w32 := W32 18
def MsgStorageAppendResp : w32 := W32 20
-- (2026-10-13) the local reports, leader transfer and `ForgetLeader`
def MsgUnreachable : w32 := W32 10
def MsgSnapStatus : w32 := W32 11
-- (2026-10-17) `CheckQuorum` on: the leader's quorum check, which `tickHeartbeat` steps
def MsgCheckQuorum : w32 := W32 12
def MsgTransferLeader : w32 := W32 13
def MsgTimeoutNow : w32 := W32 14
def MsgForgetLeader : w32 := W32 23

def StateFollower : w64 := W64 0
def StateCandidate : w64 := W64 1
def StateLeader : w64 := W64 2
def StatePreCandidate : w64 := W64 3

section consts
variable [GooseExts]

def campaignElection : CampaignType := go!"CampaignElection"
def campaignPreElection : CampaignType := go!"CampaignPreElection"
def campaignTransfer : CampaignType := go!"CampaignTransfer"

end consts

/-- The `Context` of `campaign(t)`'s vote requests (2026-10-13): the leader-transfer
marker for a transfer's campaign (`[]byte(t)`), nothing otherwise. -/
def transferCtx [GooseExts] (t : CampaignType) : List w8 :=
  if t = campaignTransfer then campaignTransfer else []

def VotePending : w8 := W8 1
def VoteLost : w8 := W8 2
def VoteWon : w8 := W8 3

def stateW64 : PRole → w64
  | .follower => StateFollower
  | .candidate => StateCandidate
  | .leader => StateLeader
  | .preCandidate => StatePreCandidate

/-! ## Abstraction of physical messages

Every message type raft sends between nodes has an abstraction (`MsgType`); the local
ones (`MsgHup`, `MsgBeat`, `MsgStorage*`, `MsgCheckQuorum`, ...) do not, and
`ownRaftPhys` lets them drop out of the abstract outbox. (Until 2026-10-01 only the
four election types had one, and `MsgAppResp` -- which `appendEntry` queues -- dropped
out too.) -/

def mtypeOf (t : w32) : Option MsgType :=
  match uint.Z t with
  | 2 => some .propose
  | 3 => some .app
  | 4 => some .appResp
  | 5 => some .vote
  | 6 => some .voteResp
  | 7 => some .snap
  | 8 => some .heartbeat
  | 9 => some .heartbeatResp
  | 15 => some .readIndex
  | 16 => some .readIndexResp
  | 17 => some .preVote
  | 18 => some .preVoteResp
  | _ => none

theorem mtypeOf_MsgVote : mtypeOf MsgVote = some .vote := rfl
theorem mtypeOf_MsgVoteResp : mtypeOf MsgVoteResp = some .voteResp := rfl
theorem mtypeOf_MsgApp : mtypeOf MsgApp = some .app := rfl
theorem mtypeOf_MsgAppResp : mtypeOf MsgAppResp = some .appResp := rfl
theorem mtypeOf_MsgHeartbeat : mtypeOf MsgHeartbeat = some .heartbeat := rfl
theorem mtypeOf_MsgHeartbeatResp : mtypeOf MsgHeartbeatResp = some .heartbeatResp := rfl
theorem mtypeOf_MsgSnap : mtypeOf MsgSnap = some .snap := rfl
theorem mtypeOf_MsgProp : mtypeOf MsgProp = some .propose := rfl
theorem mtypeOf_MsgPreVoteResp : mtypeOf MsgPreVoteResp = some .preVoteResp := rfl

/-- (2026-11-12, trace-check implementation step 3) **What `raft.send.spec` takes of a traced node's
message** (the design's §3.6 physical half): a type the model describes, not a snapshot. -/
theorem mtypeOf_send_of {t : w32} (h : mtypeOf t ≠ none) (h2 : mtypeOf t ≠ some .snap) :
    ∃ ty, mtypeOf t = some ty ∧ ty ≠ .snap := by
  cases e : mtypeOf t with
  | none => exact absurd e h
  | some ty => exact ⟨ty, rfl, fun h' => h2 (by rw [e, h'])⟩

/-- `mtypeOf_send_of` at a message whose type is a constant `u` (decided). -/
theorem mtypeOf_send_eq {t u : w32} (h : t = u) (h1 : mtypeOf u ≠ none := by decide)
    (h2 : mtypeOf u ≠ some .snap := by decide) : ∃ ty, mtypeOf t = some ty ∧ ty ≠ .snap :=
  h ▸ mtypeOf_send_of h1 h2

/-- Only `MsgSnap` is abstracted as a `snap`. -/
theorem mtypeOf_Snap (t : w32) (H : mtypeOf t = some .snap) : t = MsgSnap := by
  unfold mtypeOf at H
  split at H <;> simp_all
  rename_i h
  exact uint_Z_inj.1 (by rw [h]; rfl)

/-- A message type the model does not describe is none of the ones it does. -/
theorem mtypeOf_None_ne (t : w32) (Hn : mtypeOf t = none) :
    t ≠ MsgProp ∧ t ≠ MsgApp ∧ t ≠ MsgAppResp ∧ t ≠ MsgVote ∧ t ≠ MsgVoteResp ∧
    t ≠ MsgSnap ∧ t ≠ MsgHeartbeat ∧ t ≠ MsgHeartbeatResp ∧ t ≠ MsgReadIndex ∧
    t ≠ MsgReadIndexResp ∧ t ≠ MsgPreVote ∧ t ≠ MsgPreVoteResp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rintro rfl; exact absurd Hn (by decide))

section msgs
variable [GooseExts]

/-- The abstraction of a physical message `m` whose `Entries` slice holds `ents`, with
the sender and term given separately: `send` stamps both (`From := r.id` when unset,
`Term := r.Term` for most types), so what reaches the queue is `m` with those two
fields replaced. -/
def absMsgFrom (ty : MsgType) (m : MessageM) (src term : w64)
    (ents : List EntryM) (ctx : List w8 := []) : Msg :=
  Msg.mkV ty src m.To' term m.Reject' m.Index' m.LogTerm' m.Commit' m.RejectHint' ents [] ctx

/-- The abstraction of a physical message. Not a function of `m` alone: `m.Entries` is
a slice, and `ents` is the list it points to -- `ownRaftPhys` holds `m.Entries ↦*□ ents`
for every queued message (`outboxRel`, `InvRaftPhys.lean`). Not for a `MsgSnap`: see
`absSnap`. -/
def absMsg (ty : MsgType) (m : MessageM) (ents : List EntryM)
    (ctx : List w8 := []) : Msg :=
  absMsgFrom ty m m.From' m.Term' ents ctx

-- (D22 S-b′, 2026-10-20) `CSLists` is `Protocol/Model.lean`'s (a `Msg` field)

-- (D22 S-b′3, 2026-10-20) `SnapTrip` and `msgSnapTrip` are `Protocol/Model.lean`'s

/-- The abstraction of a `MsgSnap` (2026-10-02). What the protocol reads of a snapshot
is behind the pointer `m.Snapshot`: `sv` is the `Snapshot` it points to (since the raft v3.7
retarget, stage R1, its record `SnapshotM`), and `voters`
the lists behind `sv`'s `Metadata.ConfState` slices (since 2026-10-14, stage B8, all four;
the abstract message kept the incoming voters until D22 S-b′, 2026-10-20: now all four and the
`AutoLeave`, which the message's certificate is about). `index`/`logterm` are the
snapshot's `Metadata.Index`/`Metadata.Term` -- not `m`'s own `Index`/`LogTerm`, which
`maybeSendSnapshot` leaves at `0` -- and there are no entries. As for `absMsgFrom`,
`src`/`term` are given separately because `send` stamps them. -/
def absSnapFrom (m : MessageM) (src term : w64) (sv : SnapshotM)
    (voters : CSLists) : Msg :=
  Msg.mkS .snap src m.To' term m.Reject' sv.Metadata'.Index' sv.Metadata'.Term'
    m.Commit' m.RejectHint' [] voters sv.Metadata'.ConfState'.AutoLeave' []

def absSnap (m : MessageM) (sv : SnapshotM) (voters : CSLists) : Msg :=
  absSnapFrom m m.From' m.Term' sv voters

end msgs

section msgs_ghost
variable [GooseExts] {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF]

/-- What a message other than a heartbeat or its response carries as a protocol message
does not depend on its `Context` (2026-10-12; a heartbeat's is a read-index position): the
branches that do not echo it work at the abstraction with none. -/
theorem isMessage_absMsg_ctx (γ : RaftNames) (ty : MsgType) (m : MessageM)
    (ents : List EntryM) (ctx : List w8)
    (hty : ty ≠ .heartbeat ∧ ty ≠ .heartbeatResp) :
    isMessage (GF := GF) γ (absMsg ty m ents ctx) = isMessage γ (absMsg ty m ents) := by
  obtain ⟨h1, h2⟩ := hty
  cases ty <;> first | contradiction | rfl

theorem isMessage_ctx_intro (γ : RaftNames) (ty : MsgType) (m : MessageM)
    (ents : List EntryM) (ctx : List w8)
    (hty : ty ≠ .heartbeat ∧ ty ≠ .heartbeatResp) :
    isMessage (GF := GF) γ (absMsg ty m ents) ⊢ isMessage γ (absMsg ty m ents ctx) := by
  rw [isMessage_absMsg_ctx γ ty m ents ctx hty]

end msgs_ghost

/-! ## The abstract state of a `raftLog`

What every `raftLog` spec is stated at.
* `prev`, `sents`, `uents`: the entry list, as described above.
* `committed`, `applied`: `l.committed` and `l.applied`. Nothing on the election path
  writes them; they are in the state because `hasUnappliedConfChanges` and
  `maybeSendAppend` read them and a spec has to be able to say what was read.

Every field is physical. Until 2026-09-29 there was a sixth, `page`: a slice
`raftLog.slice` had handed out while sharing memory with the log, on loan, with a wand
back in `ownRaftLog`. It went when the log started holding its entries read-only
(`↦*□`, `InvRaftlog.lean`): a slice `slice` returns is then the caller's for good, and
there is no loan to record.

(Until 2026-09-23 the log had three shapes: `own_raftLog_at l prev sents uents`, the
existential `own_raftLog l`, and the "page out" shape that `slice`/`entries` returned
as `l ↦ lv ∗ s ↦*{dq} es ∗ (l ↦ lv -∗ s ↦*{dq} es -∗ own_raftLog_at …)`.
notes/decisions.md, "One predicate per object".) -/

/-- (U8 v2, 2026-10-29) Raft's internal ghost names for its storage (`InvStorage.lean`): the
authority over the applied lower bounds it publishes (`ga`, the API's `nodeAppliedLb`), over the
snapshot index it last handed out to install (`gg`, `snapGiven`), and the pin of the storage's
snapshot validity (`gsv`, `svCert`). Fixed when the log is made. -/
structure StorNames where
  ga : Nat := 0
  gg : Nat := 0
  gsv : Nat := 0
  /-- (U8 v2, the snapshot's bound) the terms raft certified at committed indices (`raftDL`) -/
  gd : Nat := 0
  /-- (U8 v2) the pin of a received snapshot's certificate (`ksnCert`) -/
  gk : Nat := 0
  /-- (2026-11-01, durability stage I-6: the attach record) the applied bound raft handed out at
  the attach (`restartStorage`'s continuation: `max σ.b A`): compacting up to it is safe from the
  attach on (`raftBnd`'s third reading), although raft's floor reaches it only once `newRaft` has
  applied up to it (`storCaught`). `0` for a log no attach record covers. -/
  a0 : Nat := 0
  /-- (durability stage I-6) the stored commit at the attach (`σ.commit`) -/
  c0 : Nat := 0
  /-- (durability stage I-6) the stored log's terms at the attach, on `[σ.b, σ.commit]`, as
  (index, term) pairs (`raftDL`'s third reading: a valid snapshot at a recorded index has the
  recorded term) -/
  ct : List (Nat × w64) := []
  /-- (out_size C2) the storage is sized (`isStorageP`'s flag): its `Entries` returns entry objects
  at contents of bounded size, cut at `maxSize` (`entsPtsC`, `entsCut`). The node pins it to
  `γ.maxData.isSome` (the node API's `isStorage`); `false` for a storage of no such contract. -/
  sz : Bool := false
  /-- The ordered history of this attachment’s snapshot restores and Ready handouts. -/
  history : Nat := 0
  /-- The committed bounds and successful snapshot installations of this attachment. -/
  installs : Nat := 0
  /-- (2026-11-24, the lifetime law: `notes/etcd-dist-d6.md`, T4 round 5) the stored term at the
  attach (`σ.hs.Term`, the term `newRaft` loads; `0` for a fresh node): the node's term never goes
  below it, and a term it leads or campaigns at in this attachment is past it (`LifeOk`), so every
  `MsgSnap` its `Ready`s hand out is past it (`handoutOrigins`) -/
  t0 : w64 := W64 0

/-- (durability stage I-6) The same names with no attach record: raft's view of its storage before
it has caught up with the record (`newRaft`'s window between `InitialState` and `appliedTo`: the
view's floor and certified terms still at the base, `ownStorage sn.unrec`). -/
def StorNames.unrec (sn : StorNames) : StorNames := { sn with a0 := 0, c0 := 0, ct := [] }

structure LogState [GooseExts] where
  prev : entryID
  sents : List EntryM
  uents : List EntryM
  committed : w64
  applied : w64
  /-- the pending, not yet stored snapshot's id (`unstable.snapshot`, set by
  `raftLog.restore`); `none` when there is none. Added 2026-10-02 with `MsgSnap`: with
  a snapshot pending, `prev` is its id and `sents = []` (`InvRaftlog.lean`,
  `LogStoreOk`). -/
  snap : Option entryID
  /-- `unstable.offsetInProgress` (2026-10-05, for `Ready`): the unstable entries below
  it have been handed to the application by a `Ready` (`acceptUnstable`);
  `nextUnstableEnts` is the rest. Between `unstable.offset` and the end of the log
  (`InvRaftlog.lean`, `Hipb`). -/
  inprogress : w64
  /-- `l.applying` (2026-10-05): the last index handed to the application for applying
  (`acceptApplying`); `nextCommittedEnts` starts after it.
  `applied <= applying <= committed`. -/
  applying : w64
  /-- The entries the last `Ready` handed out (`Ready.Entries`) that the application
  has **not yet appended to the `Storage`** (2026-10-05); `[]` when there are none.
  This is the storage handshake, recorded as a field of the log's state ("a loan is a
  field of the state", notes/decisions.md): `ownRaftLog` still owns the `Storage` --
  `Step` reads it on most paths, so it cannot be lent out -- and promises that once
  the storage also holds these entries, the in-progress prefix of the log is persisted
  (`InvRaftlog.lean`, `Hpersist`, `StorApp`). Since 2026-10-10 they are also the
  storage's pending batch (`StorState.pend`, `PendLogOk`): `acceptUnstable` hands out
  the right to append them, and `ownRaftLog_absorb` takes the receipt back and empties
  the field (until then `ownRaftLog_persist` lent the storage itself); `Advance`
  requires it empty. -/
  unpersisted : List EntryM
  /-- What the `Storage` holds (its entries after `prev`) once the application has
  appended `unpersisted` (2026-10-10), while no snapshot is pending (`InvRaftlog.lean`,
  `Hstored`): ghost, not a Go field. Only a `Ready` changes it (`logAcceptUnstable`: the
  whole log, which the storage holds once the entries handed out are appended); a
  truncating `MsgApp` leaves it, so after one the storage may hold entries the log no
  longer has. `stableTo` needs it (`StableOk`, `InvReadylog.lean`): an acknowledgement
  `Advance` steps after a truncation is right only because the storage still agrees
  with the log up to the acknowledged entry. -/
  stored : List EntryM
  /-- `l.applyingEntsSize` and `l.maxApplyingEntsSize` (2026-10-05): the flow control
  on handing out committed entries. In the state because `acceptApplying` calls
  `maxAppliableIndex` between updating the size and the paused flag, and only what the
  state records survives that call (`ownRaftLog`'s `Hpaused` needs the size to be
  under the limit while applying is not paused). -/
  apsize : w64
  apmax : w64
  /-- `l.storage`, the `Storage` interface value the log reads (2026-10-10). Constant:
  nothing writes the field after `newLogWithSize`. In the state so that a client can
  name the storage it appends to (`RNState.storage`): the receipt of an append
  (`appendedTok st σ p`, `InvStorage.lean`) is for one storage, and only the log that
  reads that storage may absorb it (`ownRaftLog_absorb`). -/
  storage : Storage
  /-- The snapshots the node may send (2026-10-15, stage S): ghost, not a Go field. The
  `Storage`'s snapshot (once it is not the empty one) and every snapshot the log restored are
  in it (`ownRaftLog`'s `Hsksn`, `Hpksn`), so `raftLog.snapshot` returns one of them. Only a
  restore (`logRestore`) adds to it. The protocol does not read it (`toPState`). -/
  ksn : List SnapTrip
  /-- (D19i part 1, 2026-10-18) The floor raft has published to the application
  (`StorState.fl`, `InvStorage.lean`): the storage may be compacted, and its snapshot replaced,
  up to it. Ghost, not a Go field. At most `applied` (`ownRaftLog`'s `Hfl`): raft's
  `hasUnappliedConfChanges` reads the log from `applied + 1`. -/
  fl : w64 := 0
  /-- (D22 S-d1, 2026-10-20) `unstable.snapshotInProgress`: the pending snapshot has been handed
  to the application by a `Ready` (`acceptInProgress`), so `nextSnapshot` no longer returns it.
  `false` with no snapshot pending (`ownRaftLog`'s `Hsipn`); `restore` clears it. -/
  sip : Bool := false
  /-- (D22 S-d1b, 2026-10-21) The storage is lent to the application (ghost): a `Ready` that hands
  out a snapshot hands out the storage itself, for `ApplySnapshot` and the `Append` of the entries
  after it (`ownRaftLog_lend`); `ownRaftLog` then holds no `ownStorage` (`lentStor`), which is
  sound because raft reads no storage while a snapshot is pending. Only with a snapshot pending
  (`Hlent`); the application's receipt ends it (`ownRaftLog_absorb_snap`). -/
  lent : Bool := false
  /-- (D22 S-d1b) The storage holds the pending snapshot and the entries after it (ghost): set by
  the absorption of the application's receipt of the snapshot in progress, cleared by
  `stableSnapTo`'s hit (and by `restore`). Only `ownRaftLogW` admits it (the acknowledgement's arm
  of `raft.Step`, `raftLog.stableTo`, `raftLog.stableSnapTo`); `ownRaftLog` has it `false`. -/
  sapp : Bool := false
  /-- (D22 S-d1b) `raft.appliedSnap` between its two calls (ghost): `stableSnapTo` dropped the
  snapshot, and `applied` is still below the boundary until `appliedTo` moves it there. Only
  `ownRaftLogW` admits it; `ownRaftLog` has it `false`. -/
  aps : Bool := false
  /-- (D22 S-d2, 2026-10-21) The storage is at the pending snapshot (ghost): the application's
  receipt of the snapshot in progress is absorbed (`ownRaftLog_absorb_snap`), so the storage holds
  the snapshot and what the `Ready` asked it to store (`SatOk`). Set by the absorption only;
  cleared by `restore`, a `Ready`'s `acceptUnstable` and `stableSnapTo`'s hit. Quiet: the
  acknowledgement's arm turns it into the `sapp` window (`ownRaftLog_sapp`). -/
  sat : Bool := false
  /-- (D22 S-d4 item 3, 2026-10-21) With a snapshot pending and the storage not lent, a lower
  bound of what the storage holds (ghost): it holds the log up to `sxt`, and unless it is at the
  pending snapshot `applying ≤ sxt` (`StorExtOk`), so that the floor can be raised to `applying`
  with a snapshot pending. Set by `restore` (to `applying`) and by the absorption of a snapshot
  `Ready`'s receipt (to the snapshot the storage is then at, which `appliedSnap` moves `applying`
  to also when a later snapshot was restored meanwhile: `SnpOk`'s link to the lent snapshot). -/
  sxt : w64 := 0
  /-- (2026-10-28, stage U4a) With a snapshot pending and the storage not lent, the terms the
  storage holds after the index `stb` (ghost): index `stb + k + 1` has the term `sdt[k]`, up to
  `applying` (`StorExtOk`), so that the floor raised to `applying` with a snapshot pending comes
  with the storage's terms (`ownRaftLog_terms`). Set by a restore when none was pending
  (`restoreSdt`: the log's boundary and its terms up to `applying`, which the storage holds), kept
  by a second one, reset by the absorption of a snapshot `Ready`'s receipt (the snapshot's index,
  nothing after it: `applying ≤ sxt` there). The `RawNode` ties them to the committed log it
  handed out (`SdtTie`). -/
  stb : w64 := 0
  sdt : List w64 := []
  /-- (U8 v2, 2026-10-29) Raft's ghost names for its storage (`StorNames`): constant. -/
  sn : StorNames := {}
  /-- (U8 v2) The snapshot index last handed out to install (ghost; `snapGiven`'s authority,
  `InvStorage.lean`): raised by a snapshot `Ready`'s hand-out, at most `prev.index`. -/
  sg : Nat := 0
  /-- (U8 v2 step 4, 2026-10-29) The certification bound (ghost): every index raft certified a term
  at (`sn.gd`, `raftDL`; `DtOk`, `InvRaftlog.lean`) is at most it, so a certificate at a larger
  index is fresh. Only `ownRaftLog_certify` raises it (to the index it certifies, at most
  `committed`); every step keeps it. -/
  dtk : Nat := 0

/-! ## The tracker's records (2026-10-02)

The public representation predicates of the tracker side -- `ownInflights l i`,
`ownProgress pr p` and `ownTracker cfg tv t` (`InvTracker.lean`) -- are indexed by
these records rather than by the Goose struct types: each holds exactly the state the
exported methods' specs need (notes/raft-replication-model.md, "Public representation
predicates"). They live here and not in `InvTracker.lean` because `NState.prvals`
below is a map of `Progress`, and `InvTracker.lean` builds on this file -- the same
reason `LogState` is here. -/


/-- An `Inflights` window, as its methods' callers see it: how many messages and bytes
are in flight, and the two limits. The ring buffer (`start`, `buffer` and its
contents) is internal to `Inflights` (`ownInflightsRaw`, `InvTracker.lean`). `count`
and `size` are Go `int`s, `bytes` and `maxBytes` `uint64`s; all four as the integers
they denote. -/
structure Inflights where
  count : Int
  size : Int
  bytes : Int
  maxBytes : Int

/-- `StateType`, as an inductive: `StateProbe`/`StateReplicate`/`StateSnapshot` =
`0`/`1`/`2` (new/code/go_etcd_io/raft/v3/tracker.v:47-51). No other value is reachable
-- `Progress.IsPaused` panics on one. -/
inductive PRState where
  | probe | replicate | snapshot
  deriving DecidableEq, Inhabited

/-- A `Progress`, with the state an inductive. `learner` is `IsLearner` (since 2026-10-13,
reconfiguration stage L; until then the abstraction function below was undefined on a
learner). `paused` is
`MsgAppFlowPaused`; `infl` is the window `Inflights` points at. `active` is `RecentActive`
(out of it from 2026-10-08 to 2026-12-12, when no spec stated it; back for snapk: what
`maybeSendSnapshot`'s gate reads, raft.go:686, and `PrActOk` ties to the "heard from" and fresh
records `NGhost.hd`/`fr`). -/
structure Progress where
  matched : w64
  next : w64
  sentCommit : w64
  state : PRState
  pendingSnapshot : w64
  paused : Bool
  infl : Inflights
  learner : Bool
  /-- (2026-12-12, snapk) `RecentActive`: `false` by `reset` (raft.go:828-837) and by
  `MsgCheckQuorum` but for the leader itself (:1337-1341); `true` for the leader itself by
  `becomeLeader` (:988), by a `MsgAppResp` (:1429) or `MsgHeartbeatResp` (:1626), and by
  `initProgress` (confchange.go:269). -/
  active : Bool := false

/-- The tracker, as `ownTracker` is indexed by it: the vote tally, the progress map (id
to `*Progress` -- physical state, like `NState.log`, because callers hold a raw
`*Progress` across calls) and each peer's `Progress`. (`tracker` is the Goose module's
name.) -/
structure Trk where
  votes : GMap w64 Bool
  prs : GMap w64 Loc
  peers : GMap w64 Progress

/-! ### Abstraction functions -/

def prstateW64 : PRState → w64
  | .probe => W64 0
  | .replicate => W64 1
  | .snapshot => W64 2

def prstateOfW64 (st : w64) : Option PRState :=
  if st = W64 0 then some .probe
  else if st = W64 1 then some .replicate
  else if st = W64 2 then some .snapshot
  else none

theorem prstateOfW64_Some (st : w64) (p : PRState) :
    prstateOfW64 st = some p ↔ st = prstateW64 p := by
  unfold prstateOfW64
  constructor
  · intro Hp
    split at Hp
    · cases Hp; simp_all [prstateW64]
    split at Hp
    · cases Hp; simp_all [prstateW64]
    split at Hp
    · cases Hp; simp_all [prstateW64]
    cases Hp
  · rintro rfl; cases p <;> decide

theorem prstateOfW64_w64 (p : PRState) : prstateOfW64 (prstateW64 p) = some p :=
  (prstateOfW64_Some _ _).2 rfl

theorem prstateW64_inj (p1 p2 : PRState) (H : prstateW64 p1 = prstateW64 p2) : p1 = p2 := by
  have H' := (prstateOfW64_Some _ _).2 H
  rw [prstateOfW64_w64] at H'
  exact (Option.some.inj H')

section abs
variable [GooseExts]

def inflightsAbs (iv : tracker.Inflights) : Inflights :=
  ⟨sint.Z iv.count', sint.Z iv.size', uint.Z iv.bytes', uint.Z iv.maxBytes'⟩

/-- `none` on a state outside the three: what the pure conjunct of `ownProgress` rules
out. (Until 2026-10-13 also `none` on a learner.) -/
def progressAbs (pv : tracker.Progress) (i : Inflights) : Option Progress :=
  (prstateOfW64 pv.State').map fun st =>
    ⟨pv.Match', pv.Next', pv.sentCommit', st, pv.PendingSnapshot', pv.MsgAppFlowPaused', i,
      pv.IsLearner', pv.RecentActive'⟩

/-- What `progressAbs pv i = some p` says, field by field. -/
theorem progressAbs_Some (pv : tracker.Progress) (i : Inflights) (p : Progress) :
    progressAbs pv i = some p ↔
    pv.IsLearner' = p.learner ∧
    pv.State' = prstateW64 p.state ∧
    pv.Match' = p.matched ∧
    pv.Next' = p.next ∧
    pv.sentCommit' = p.sentCommit ∧
    pv.PendingSnapshot' = p.pendingSnapshot ∧
    pv.MsgAppFlowPaused' = p.paused ∧
    i = p.infl ∧
    pv.RecentActive' = p.active := by
  unfold progressAbs
  obtain ⟨m, n, sc, st, ps, pa, inf, l, a⟩ := p
  rw [← prstateOfW64_Some]
  cases hs : prstateOfW64 pv.State' with
  | none => simp
  | some st' =>
    simp only [Option.map_some, Option.some.injEq, Progress.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨h8, h4 ▸ rfl, h1, h2, h3, h5, h6, h7, h9⟩
    · rintro ⟨h8, h4, h1, h2, h3, h5, h6, h7, h9⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end abs

/-! ### The `Inflights` methods, on the record -/

/-- `Full()` (tracker.v:201):
`in.count == in.size || (in.maxBytes != 0 && in.bytes >= in.maxBytes)`. `Add` panics
when it is `true`. -/
def inflightsFull (i : Inflights) : Bool :=
  decide (i.count = i.size) || (decide (i.maxBytes ≠ 0) && decide (i.maxBytes ≤ i.bytes))

/-- `reset()`: nothing in flight. (`start` is internal.) -/
def inflightsReset (i : Inflights) : Inflights :=
  { i with count := 0, bytes := 0 }

/-- `Add(index, bytes)`, on a window that is not full: one more message, `bytes` more
bytes (`uint64` addition, which wraps). -/
def inflightsAdd (i : Inflights) (b : w64) : Inflights :=
  { i with count := i.count + 1, bytes := (i.bytes + uint.Z b) % 2 ^ 64 }

/-- `FreeLE(to)`'s result is not a function of the record -- it depends on the indices
in the ring buffer -- so it is a relation: the limits are unchanged and no more
messages are in flight than before. -/
def InflightsFreed (i i' : Inflights) : Prop :=
  i'.size = i.size ∧ i'.maxBytes = i.maxBytes ∧ i'.count ≤ i.count

/-- `NewInflights(size, maxBytes)`. -/
def inflightsNew (size maxBytes : w64) : Inflights :=
  ⟨0, sint.Z size, 0, uint.Z maxBytes⟩

/-! ### The `Progress` methods, on the record (progress.go)

Each is the method's effect, read off its body; the spec files give the line. `Match`
is written only by `MaybeUpdate` (Match discipline, notes/raft-replication-model.md).
The first four were in the spec files, on `tracker.Progress`, until 2026-10-02. -/

/-- `ResetState(state)`. -/
def progressResetState (p : Progress) (st : PRState) : Progress :=
  { p with paused := false, pendingSnapshot := W64 0, state := st,
           infl := inflightsReset p.infl }

/-- `BecomeProbe()`: the new `Next`, then the whole update. -/
def progressBecomeProbeNext (p : Progress) : w64 :=
  if p.state = .snapshot then w64Max (p.matched + W64 1) (p.pendingSnapshot + W64 1)
  else p.matched + W64 1

def progressBecomeProbe (p : Progress) : Progress :=
  { progressResetState p .probe with
      next := progressBecomeProbeNext p,
      sentCommit := w64Min p.sentCommit (progressBecomeProbeNext p - W64 1) }

/-- `BecomeReplicate()`. -/
def progressBecomeReplicate (p : Progress) : Progress :=
  { progressResetState p .replicate with next := p.matched + W64 1 }

/-- `BecomeSnapshot(snapshoti)`. -/
def progressBecomeSnapshot (p : Progress) (snapshoti : w64) : Progress :=
  { progressResetState p .snapshot with
      pendingSnapshot := snapshoti, next := snapshoti + W64 1, sentCommit := snapshoti }

/-- `IsPaused()`. -/
def progressIsPaused (p : Progress) : Bool :=
  match p.state with
  | .snapshot => true
  | _ => p.paused

/-- `SentEntries(entries, bytes)`. `StateSnapshot` panics; the spec's premise excludes
it, and this leaves the record alone there. -/
def progressSentEntries (p : Progress) (entries bytes : w64) : Progress :=
  match p.state with
  | .replicate =>
      if 0 < sint.Z entries then
        { p with next := p.next + entries, infl := inflightsAdd p.infl bytes,
                 paused := inflightsFull (inflightsAdd p.infl bytes) }
      else { p with paused := inflightsFull p.infl }
  | .probe => if 0 < sint.Z entries then { p with paused := true } else p
  | .snapshot => p

/-- `SentCommit(commit)`. -/
def progressSentCommit (p : Progress) (commit : w64) : Progress :=
  { p with sentCommit := commit }

/-- `CanBumpCommit(index)`. -/
def progressCanBumpCommit (p : Progress) (index : w64) : Bool :=
  decide (uint.Z p.sentCommit < uint.Z index ∧
          uint.Z p.sentCommit < uint.Z (p.next - W64 1))

/-- `MaybeUpdate(n)`: the new value; it is `p` itself when the ack is stale. The method
returns `decide (matched < n)`. -/
def progressMaybeUpdate (p : Progress) (n : w64) : Progress :=
  if uint.Z p.matched < uint.Z n then
    { p with matched := n, next := w64Max p.next (n + W64 1), paused := false }
  else p

/-- `MaybeDecrTo(rejected, matchHint)`: the answer and the new value. -/
def progressMaybeDecrTo (p : Progress) (rejected matchHint : w64) : Bool × Progress :=
  if p.state = .replicate then
    if uint.Z rejected ≤ uint.Z p.matched then (false, p)
    else
      let nx := p.matched + W64 1
      (true, { p with next := nx, sentCommit := w64Min p.sentCommit (nx - W64 1) })
  else if p.next - W64 1 = rejected then
    let nx := w64Max (w64Min rejected (matchHint + W64 1)) (p.matched + W64 1)
    (true, { p with next := nx, sentCommit := w64Min p.sentCommit (nx - W64 1),
                    paused := false })
  else (false, p)

/-! The `Progress` methods keep `IsLearner` (2026-10-13): what a give-back to the tracker
needs (`ownTracker_lookup`). -/

@[simp] theorem progressSentEntries_learner (p : Progress) (e b : w64) :
    (progressSentEntries p e b).learner = p.learner := by
  unfold progressSentEntries; split <;> (try split) <;> rfl

@[simp] theorem progressMaybeUpdate_learner (p : Progress) (n : w64) :
    (progressMaybeUpdate p n).learner = p.learner := by
  unfold progressMaybeUpdate; split <;> rfl

@[simp] theorem progressMaybeDecrTo_learner (p : Progress) (a b : w64) :
    (progressMaybeDecrTo p a b).2.learner = p.learner := by
  unfold progressMaybeDecrTo; split <;> (try split) <;> rfl

/-! The `Progress` methods keep `RecentActive` (2026-12-12, snapk): only the steps that
write the field change `active` (`PrActOk`'s give-backs). -/

@[simp] theorem progressSentEntries_active (p : Progress) (e b : w64) :
    (progressSentEntries p e b).active = p.active := by
  unfold progressSentEntries; split <;> (try split) <;> rfl

@[simp] theorem progressSentCommit_active (p : Progress) (c : w64) :
    (progressSentCommit p c).active = p.active := rfl

@[simp] theorem progressBecomeSnapshot_active (p : Progress) (i : w64) :
    (progressBecomeSnapshot p i).active = p.active := rfl

@[simp] theorem progressBecomeProbe_active (p : Progress) :
    (progressBecomeProbe p).active = p.active := rfl

@[simp] theorem progressBecomeReplicate_active (p : Progress) :
    (progressBecomeReplicate p).active = p.active := rfl

@[simp] theorem progressMaybeUpdate_active (p : Progress) (n : w64) :
    (progressMaybeUpdate p n).active = p.active := by
  unfold progressMaybeUpdate; split <;> rfl

@[simp] theorem progressMaybeDecrTo_active (p : Progress) (a b : w64) :
    (progressMaybeDecrTo p a b).2.active = p.active := by
  unfold progressMaybeDecrTo; split <;> (try split) <;> rfl

section logstate
variable [GooseExts]

/-! ## Physical transitions of the log

`logLast ls` is `lastIndex()` of a log at `ls`, as a `w64`; the `raftLog` specs return
it as an `Int` equation, and `ownRaftLog`'s `Hnowrap` says the `W64` does not wrap. -/

def logLast (ls : LogState) : w64 :=
  W64 (uint.Z ls.prev.index' + ls.sents.length + ls.uents.length)

/-- `ownRaftLog`'s `Hnowrap` (2026-10-16, stage R8a): `lastIndex() + 1` does not wrap. What the
progress lemmas below take; `ownRaftPhysC_prvals_ok` reads it out of the struct. -/
def LogNoWrap (ls : LogState) : Prop :=
  uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int) + 1 < 2^64

/-- `logLast` as an integer, once it does not wrap. -/
theorem LogNoWrap.logLast_Z {ls : LogState} (H : LogNoWrap ls) :
    uint.Z (logLast ls) = uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int) := by
  unfold LogNoWrap at H; unfold logLast; word

theorem LogNoWrap.logLast {ls : LogState} (H : LogNoWrap ls) : uint.Z (logLast ls) + 1 < 2^64 := by
  rw [H.logLast_Z]; exact H

/-- `lastIndex()`'s result (an `Int` equation, as the `raftLog` specs state it) is `logLast`. -/
theorem logLast_eq_of_Z (ls : LogState) (i : w64)
    (H : uint.Z i = uint.Z ls.prev.index' + (ls.sents.length : Int) + (ls.uents.length : Int)) :
    i = logLast ls := by
  unfold logLast; apply uint_Z_inj.1; rw [← H]; word

/-- `logLast` of a log with the same index range (the same base and lengths): what a log
accessor's give-back asks of a leader (`ownRaftPhys_log_at`) when the last index is unchanged. -/
theorem logLast_le_of_fields {ls ls' : LogState} (hp : ls'.prev.index' = ls.prev.index')
    (hs : ls'.sents.length = ls.sents.length) (hu : ls'.uents.length = ls.uents.length) :
    uint.Z (logLast ls) ≤ uint.Z (logLast ls') := by
  unfold logLast; rw [hp, hs, hu]; exact Int.le_refl _

/-! ### The leader's progress bound (2026-10-16, stage R8a, D11) -/

/-- A leader's view of a peer (`Progress`) against its log (2026-10-16, stage R8a, D11): `Next` at
least `1` and at most one past the last index, `Match` and a pending snapshot's index at most the
last index; (2026-11-10, trace-check Q8 stage 1 slice 17) and outside `StateSnapshot`, `Match <
Next` (`tracker/progress.go`'s "Invariant: 0 <= Match < Next"), so a `MsgApp` (sent from `Next - 1`,
never in `StateSnapshot`) is at or above `Match`. Not in `StateSnapshot`: `BecomeSnapshot(i)` sets
`Next = i + 1` whatever `Match` is, and a `Storage` snapshot may be older than `Match`; leaving the
state (`BecomeProbe`: `Next = max(Match, PendingSnapshot) + 1`) restores it. -/
def PrOk (ls : LogState) (p : Progress) : Prop :=
  1 ≤ uint.Z p.next ∧ uint.Z p.next ≤ uint.Z (logLast ls) + 1 ∧
  uint.Z p.matched ≤ uint.Z (logLast ls) ∧ uint.Z p.pendingSnapshot ≤ uint.Z (logLast ls) ∧
  (p.state ≠ .snapshot → uint.Z p.matched < uint.Z p.next)

/-- (2026-10-19, D21 M3) What a leader in the no-snapshot mode (`NGhost.ns`) keeps of a peer
beyond `PrOk`: `Next ≥ 2`, a replicating peer's `Match ≥ 1` (so `BecomeProbe` from
`StateReplicate` keeps `Next ≥ 2`), and no peer waiting for a snapshot. -/
def PrLo (p : Progress) : Prop :=
  2 ≤ uint.Z p.next ∧ (p.state = .replicate → 1 ≤ uint.Z p.matched) ∧ p.state ≠ .snapshot

/-- `PrOk`, and in the no-snapshot mode `PrLo` (2026-10-19, D21 M3): what `PrvalsOk` asks of each
tracked peer of a leader. -/
def PrOkN (ns : Bool) (ls : LogState) (p : Progress) : Prop :=
  PrOk ls p ∧ (ns = true → PrLo p)

/-- `PrOk` is monotone in the log's last index: a leader's log only grows. -/
theorem PrOk.mono {ls ls' : LogState} {p : Progress} (H : PrOk ls p)
    (Hle : uint.Z (logLast ls) ≤ uint.Z (logLast ls')) : PrOk ls' p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  exact ⟨h1, by omega, by omega, by omega, h5⟩

/-- `PrOk` of a value with the same `Next`, `Match` and state and no larger pending snapshot. -/
theorem PrOk.fields {ls : LogState} {p p' : Progress} (H : PrOk ls p)
    (hn : p'.next = p.next) (hm : p'.matched = p.matched) (hst : p'.state = p.state)
    (hs : uint.Z p'.pendingSnapshot ≤ uint.Z p.pendingSnapshot) : PrOk ls p' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  unfold PrOk; rw [hn, hm, hst]
  exact ⟨h1, h2, h3, by omega, h5⟩

/-- `PrOk` of a value with the same `Next`, `Match` and state and no pending snapshot. -/
theorem PrOk.fields0 {ls : LogState} {p p' : Progress} (H : PrOk ls p)
    (hn : p'.next = p.next) (hm : p'.matched = p.matched) (hst : p'.state = p.state)
    (hs : p'.pendingSnapshot = W64 0) : PrOk ls p' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  unfold PrOk; rw [hn, hm, hs, hst]; have := uint_Z_nonneg p.pendingSnapshot
  exact ⟨h1, h2, h3, by word, h5⟩

/-- (2026-11-10, slice 17) A `Progress` outside `StateSnapshot` under `PrOk`: `Match ≤ Next - 1`,
the index a `MsgApp` is sent from. -/
theorem PrOk.match_le_prev {ls : LogState} {p : Progress} (H : PrOk ls p) (hst : p.state ≠ .snapshot) :
    uint.Z p.matched ≤ uint.Z (p.next - W64 1) := by
  obtain ⟨h1, -, -, -, h5⟩ := H
  have := h5 hst
  word

/-- The field writes of `stepLeader` that touch none of the three bounded fields. -/
theorem PrOk.setPaused {ls : LogState} {p : Progress} (H : PrOk ls p) (b : Bool) :
    PrOk ls { p with paused := b } :=
  H.fields rfl rfl rfl (Int.le_refl _)

theorem PrOk.setInfl {ls : LogState} {p : Progress} (H : PrOk ls p) (i : Inflights) :
    PrOk ls { p with infl := i } :=
  H.fields rfl rfl rfl (Int.le_refl _)

/-- `pr.PendingSnapshot = 0` (`MsgSnapStatus` rejected). -/
theorem PrOk.clearSnap {ls : LogState} {p : Progress} (H : PrOk ls p) :
    PrOk ls { p with pendingSnapshot := W64 0 } :=
  H.fields0 rfl rfl rfl rfl

set_option hygiene false in
/-- (2026-11-10, slice 17) A goal of a `Progress` method's `PrOk` lemma: arithmetic (`word`), or the
`Match < Next` conjunct, from the old value's (`h5`) at the same state. -/
local macro "prok_tac" : tactic => `(tactic| first
  | word
  | (intro hx; first
      | word
      | exact absurd rfl hx
      | (have h5' := h5 (by simpa using hx); word)
      | (have h5' := h5 (by simp_all); word)))

/-! One lemma per `Progress` method (`tracker/progress.go`), under `PrOk` of the old value and,
where `Match + 1` or `Next + k` must not wrap, `logLast + 1 < 2^64` (`ownRaftLog`'s `Hnowrap`,
`logLast_nowrap`). -/

theorem PrOk.becomeProbe {ls : LogState} {p : Progress} (Hnw : LogNoWrap ls)
    (H : PrOk ls p) : PrOk ls (progressBecomeProbe p) := by
  have Hnw := Hnw.logLast
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  unfold PrOk
  simp only [progressBecomeProbe, progressResetState, progressBecomeProbeNext, w64Max]
  split <;> (try split) <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac

theorem PrOk.becomeReplicate {ls : LogState} {p : Progress} (Hnw : LogNoWrap ls)
    (H : PrOk ls p) : PrOk ls (progressBecomeReplicate p) := by
  have Hnw := Hnw.logLast
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  unfold PrOk
  simp only [progressBecomeReplicate, progressResetState]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac

theorem PrOk.becomeSnapshot {ls : LogState} {p : Progress} {i : w64}
    (Hnw : LogNoWrap ls) (H : PrOk ls p) (Hi : uint.Z i ≤ uint.Z (logLast ls)) :
    PrOk ls (progressBecomeSnapshot p i) := by
  have Hnw := Hnw.logLast
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  unfold PrOk
  simp only [progressBecomeSnapshot, progressResetState]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac

/-- `SentEntries(entries, bytes)` of entries from `Next` on, within the log. -/
theorem PrOk.sentEntries {ls : LogState} {p : Progress} {entries bytes : w64}
    (Hnw : LogNoWrap ls) (H : PrOk ls p) (He : 0 ≤ sint.Z entries)
    (Hb : uint.Z p.next + sint.Z entries ≤ uint.Z (logLast ls) + 1) :
    PrOk ls (progressSentEntries p entries bytes) := by
  have Hnw := Hnw.logLast
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have He' : uint.Z entries = sint.Z entries := by word
  unfold PrOk progressSentEntries
  split <;> (try split) <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac

theorem PrOk.sentCommit {ls : LogState} {p : Progress} (H : PrOk ls p) (c : w64) :
    PrOk ls (progressSentCommit p c) :=
  H.fields rfl rfl rfl (Int.le_refl _)

/-- `MaybeUpdate(n)` of an index within the log. -/
theorem PrOk.maybeUpdate {ls : LogState} {p : Progress} {n : w64} (Hnw : LogNoWrap ls)
    (H : PrOk ls p) (Hn : uint.Z n ≤ uint.Z (logLast ls)) :
    PrOk ls (progressMaybeUpdate p n) := by
  have Hnw := Hnw.logLast
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  unfold PrOk progressMaybeUpdate
  simp only [w64Max]
  split <;> (try split) <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac

/-- `MaybeDecrTo(rejected, matchHint)`: both arms (in the probe arm `rejected = Next - 1`, within
the log by `PrOk` itself). -/
theorem PrOk.maybeDecrTo {ls : LogState} {p : Progress} {rejected matchHint : w64}
    (Hnw : LogNoWrap ls) (H : PrOk ls p) :
    PrOk ls (progressMaybeDecrTo p rejected matchHint).2 := by
  have Hnw := Hnw.logLast
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  unfold PrOk progressMaybeDecrTo
  simp only [w64Max, w64Min]
  split
  · split <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac
  · split
    · rename_i Hr
      have Hr' : uint.Z rejected = uint.Z p.next - 1 := by
        rw [← Hr]; word
      split <;> split <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> prok_tac

/-! `PrOkN`, one lemma per `Progress` method (2026-10-19, D21 M3): `PrOk`'s, and `PrLo`'s under the
premise the method needs in the no-snapshot mode. -/

theorem PrOkN.of_off {ls : LogState} {p : Progress} (H : PrOk ls p) : PrOkN false ls p :=
  ⟨H, fun h => by cases h⟩

theorem PrOkN.mono {ns : Bool} {ls ls' : LogState} {p : Progress} (H : PrOkN ns ls p)
    (Hle : uint.Z (logLast ls) ≤ uint.Z (logLast ls')) : PrOkN ns ls' p :=
  ⟨H.1.mono Hle, H.2⟩

/-- The same `Next`, `Match` and state, no larger pending snapshot. -/
theorem PrOkN.fields {ns : Bool} {ls : LogState} {p p' : Progress} (H : PrOkN ns ls p)
    (hn : p'.next = p.next) (hm : p'.matched = p.matched) (hst : p'.state = p.state)
    (hs : uint.Z p'.pendingSnapshot ≤ uint.Z p.pendingSnapshot) : PrOkN ns ls p' :=
  ⟨H.1.fields hn hm hst hs, fun h => by
    obtain ⟨h1, h2, h3⟩ := H.2 h
    exact ⟨by rw [hn]; exact h1, (fun h' => by rw [hm]; exact h2 (hst ▸ h')), by rw [hst]; exact h3⟩⟩

theorem PrOkN.setPaused {ns : Bool} {ls : LogState} {p : Progress} (H : PrOkN ns ls p) (b : Bool) :
    PrOkN ns ls { p with paused := b } :=
  H.fields rfl rfl rfl (Int.le_refl _)

theorem PrOkN.setInfl {ns : Bool} {ls : LogState} {p : Progress} (H : PrOkN ns ls p)
    (i : Inflights) : PrOkN ns ls { p with infl := i } :=
  H.fields rfl rfl rfl (Int.le_refl _)

theorem PrOkN.clearSnap {ns : Bool} {ls : LogState} {p : Progress} (H : PrOkN ns ls p) :
    PrOkN ns ls { p with pendingSnapshot := W64 0 } :=
  ⟨H.1.clearSnap, fun h => by
    obtain ⟨h1, h2, h3⟩ := H.2 h
    exact ⟨h1, h2, h3⟩⟩

theorem PrOkN.sentCommit {ns : Bool} {ls : LogState} {p : Progress} (H : PrOkN ns ls p) (c : w64) :
    PrOkN ns ls (progressSentCommit p c) :=
  H.fields rfl rfl rfl (Int.le_refl _)

/-- `BecomeProbe()`: in the no-snapshot mode, from `StateReplicate` (`MsgUnreachable`, a
rejection while replicating), where `Match ≥ 1`. -/
theorem PrOkN.becomeProbe {ns : Bool} {ls : LogState} {p : Progress} (Hnw : LogNoWrap ls)
    (H : PrOkN ns ls p) (Hrep : ns = true → p.state = .replicate) :
    PrOkN ns ls (progressBecomeProbe p) := by
  refine ⟨H.1.becomeProbe Hnw, fun h => ?_⟩
  have Hnw' := Hnw.logLast
  obtain ⟨-, -, h3, -, -⟩ := H.1
  obtain ⟨-, h2, -⟩ := H.2 h
  have hr := Hrep h
  have hm := h2 hr
  unfold PrLo
  simp only [progressBecomeProbe, progressResetState, progressBecomeProbeNext, hr]
  refine ⟨?_, (fun h => by cases h), (fun h => by cases h)⟩
  simp only [reduceCtorEq, ↓reduceIte]
  word

/-- `BecomeReplicate()`: in the no-snapshot mode, of a peer with `Match ≥ 1`. -/
theorem PrOkN.becomeReplicate {ns : Bool} {ls : LogState} {p : Progress} (Hnw : LogNoWrap ls)
    (H : PrOkN ns ls p) (Hm : ns = true → 1 ≤ uint.Z p.matched) :
    PrOkN ns ls (progressBecomeReplicate p) := by
  refine ⟨H.1.becomeReplicate Hnw, fun h => ?_⟩
  have Hnw' := Hnw.logLast
  obtain ⟨-, -, h3, -, -⟩ := H.1
  have hm := Hm h
  unfold PrLo
  simp only [progressBecomeReplicate, progressResetState]
  refine ⟨by word, (fun _ => hm), (fun h => by cases h)⟩

/-- `BecomeSnapshot(i)`: only outside the no-snapshot mode. -/
theorem PrOkN.becomeSnapshot {ls : LogState} {p : Progress} {i : w64}
    (Hnw : LogNoWrap ls) (H : PrOkN false ls p) (Hi : uint.Z i ≤ uint.Z (logLast ls)) :
    PrOkN false ls (progressBecomeSnapshot p i) :=
  PrOkN.of_off (H.1.becomeSnapshot Hnw Hi)

/-- `SentEntries(entries, bytes)` of entries from `Next` on, within the log. -/
theorem PrOkN.sentEntries {ns : Bool} {ls : LogState} {p : Progress} {entries bytes : w64}
    (Hnw : LogNoWrap ls) (H : PrOkN ns ls p) (He : 0 ≤ sint.Z entries)
    (Hb : uint.Z p.next + sint.Z entries ≤ uint.Z (logLast ls) + 1) :
    PrOkN ns ls (progressSentEntries p entries bytes) := by
  refine ⟨H.1.sentEntries Hnw He Hb, fun h => ?_⟩
  have Hnw' := Hnw.logLast
  obtain ⟨h1, h2, h3⟩ := H.2 h
  have He' : uint.Z entries = sint.Z entries := by word
  unfold PrLo progressSentEntries
  split <;> (try split) <;> (try exact ⟨h1, h2, h3⟩)
  all_goals rename_i hst
  all_goals simp only [hst] at h2 h3 ⊢
  all_goals first
    | exact absurd rfl h3
    | exact ⟨by word, h2, h3⟩

/-- `MaybeUpdate(n)` of an index within the log. -/
theorem PrOkN.maybeUpdate {ns : Bool} {ls : LogState} {p : Progress} {n : w64}
    (Hnw : LogNoWrap ls) (H : PrOkN ns ls p) (Hn : uint.Z n ≤ uint.Z (logLast ls)) :
    PrOkN ns ls (progressMaybeUpdate p n) := by
  refine ⟨H.1.maybeUpdate Hnw Hn, fun h => ?_⟩
  have Hnw' := Hnw.logLast
  obtain ⟨h1, h2, h3⟩ := H.2 h
  unfold PrLo progressMaybeUpdate
  simp only [w64Max]
  split
  · refine ⟨?_, fun h' => ?_, h3⟩
    · split <;> word
    · rename_i hlt; have := uint_Z_nonneg p.matched; word
  · exact ⟨h1, h2, h3⟩

/-- `MaybeDecrTo(rejected, matchHint)`: in the no-snapshot mode, a rejection past index `1` with a
hint of at least `1` and at most the rejected index (`isMessage`'s clause of a rejecting
`MsgAppResp`, and the leader's `findConflictByTerm` above index `0`). -/
theorem PrOkN.maybeDecrTo {ns : Bool} {ls : LogState} {p : Progress} {rejected matchHint : w64}
    (Hnw : LogNoWrap ls) (H : PrOkN ns ls p)
    (Hr : ns = true → 2 ≤ uint.Z rejected ∧ 1 ≤ uint.Z matchHint ∧
      uint.Z matchHint ≤ uint.Z rejected) :
    PrOkN ns ls (progressMaybeDecrTo p rejected matchHint).2 := by
  refine ⟨H.1.maybeDecrTo Hnw, fun h => ?_⟩
  have Hnw' := Hnw.logLast
  obtain ⟨o1, o2, o3, o4, -⟩ := H.1
  obtain ⟨h1, h2, h3⟩ := H.2 h
  obtain ⟨r1, r2, r3⟩ := Hr h
  unfold PrLo progressMaybeDecrTo
  simp only [w64Max, w64Min]
  split
  · rename_i hrep
    have hm := h2 hrep
    split
    · exact ⟨h1, h2, h3⟩
    · refine ⟨by word, (fun _ => hm), by rw [hrep]; exact fun h => by cases h⟩
  · split
    · rename_i hrep hr
      have Hr' : uint.Z rejected = uint.Z p.next - 1 := by rw [← hr]; word
      refine ⟨?_, h2, h3⟩
      split <;> split <;> word
    · exact ⟨h1, h2, h3⟩

/-- `unstable.offset`, which `ownRaftLog` pins to the end of the stable part
(`Hoffset`). -/
def logOffset (ls : LogState) : Int :=
  uint.Z ls.prev.index' + (ls.sents.length : Int) + 1

/-- `nextUnstableEnts()`: the unstable entries not yet handed out by a `Ready`
(`u.entries[offsetInProgress-offset:]`). -/
def nextUnstable (ls : LogState) : List EntryM :=
  ls.uents.drop (uint.Z ls.inprogress - logOffset ls).toNat
-- (Both moved here from `InvReadylog.lean` on 2026-10-10: `ownRaftPhys` states
-- `NGhost.unst` on `nextUnstable`.)

/-- `raftLog.append` at the end of the log: the batch joins the unstable suffix
(`Spec/raftLog__append.lean`). -/
def logAppend (ls : LogState) (ents : List EntryM) : LogState :=
  { ls with uents := ls.uents ++ ents }

/-- A snapshot's id, `(Metadata.Term, Metadata.Index)` -- what `raft.restore` builds as
`id := entryID{term, index}`. -/
def snapId (sv : SnapshotM) : entryID :=
  entryID.mk sv.Metadata'.Term' sv.Metadata'.Index'

/-- (2026-10-28, stage U4a) The log's terms after its boundary up to `applying`. -/
def logTermsTo (ls : LogState) : List w64 :=
  ((ls.sents ++ ls.uents).take (uint.nat ls.applying - uint.nat ls.prev.index')).map (·.Term')

/-- (2026-10-28, stage U4a) What a restore records of the storage's terms (`LogState.stb`/`sdt`):
as before if a snapshot was pending, else the log's boundary and its terms up to `applying`. -/
def restoreSdt (ls : LogState) : w64 × List w64 :=
  if ls.snap.isSome then (ls.stb, ls.sdt) else (ls.prev.index', logTermsTo ls)

/-- (2026-10-28, stage U4a) The fields `NetFrame`/`LocalFrame` keep of what the storage holds:
`stored`, the record of the storage's terms (`stb`, `sdt`), and (U8 v2 step 4) the certification
bound (`dtk`). -/
def logStoreRec (ls : LogState) : List EntryM × w64 × List w64 × Nat × List SnapTrip :=
  (ls.stored, ls.stb, ls.sdt, ls.dtk, ls.ksn)

theorem logStoreRec_stored {ls ls' : LogState} (h : logStoreRec ls' = logStoreRec ls) :
    ls'.stored = ls.stored := congrArg Prod.fst h

/-- (U8 v2 step 4) ... and the certification bound (`LogState.dtk`): only `ownRaftLog_certify`
moves it. -/
theorem logStoreRec_dtk {ls ls' : LogState} (h : logStoreRec ls' = logStoreRec ls) :
    ls'.dtk = ls.dtk := congrArg (fun p => p.2.2.2.1) h

/-- Ordinary network and local steps preserve the list of restored snapshots. -/
theorem logStoreRec_ksn {ls ls' : LogState} (h : logStoreRec ls' = logStoreRec ls) :
    ls'.ksn = ls.ksn := congrArg (fun p => p.2.2.2.2) h

/-- `raftLog.restore(s)` (`Spec/raftLog__restore.lean`): the log is the snapshot -- its
id is the boundary, nothing after it, committed up to it, `applied` untouched, the
snapshot pending. `unstable.restore` sets `offsetInProgress` to the new offset;
`applying` and the unpersisted entries are untouched. (2026-10-15, stage S) The snapshot `k`
(its id, lists and `AutoLeave`) joins the ones the node may send (`ksn`). -/
def logRestore (ls : LogState) (k : SnapTrip) : LogState :=
  ⟨k.sid, [], [], k.sid.index', ls.applied, some k.sid, k.sid.index' + W64 1, ls.applying,
   ls.unpersisted, ls.stored, ls.apsize, ls.apmax, ls.storage, ls.ksn ++ [k], ls.fl, false,
   -- (D22 S-d1b) the storage stays lent, if it is; the storage no longer at the pending snapshot
   ls.lent, false, false, false,
   -- (D22 S-d4 item 3) what the storage holds: as before if a snapshot was pending, else `applying`
   if ls.snap.isSome ∧ uint.Z ls.applying ≤ uint.Z ls.sxt then ls.sxt else ls.applying,
   -- (2026-10-28, stage U4a) the storage's terms (`restoreSdt`)
   (restoreSdt ls).1, (restoreSdt ls).2, ls.sn, ls.sg, ls.dtk⟩

/-- A snapshot as the protocol knows it (2026-10-15, stage S): its id, the lists behind its
`ConfState` and its `AutoLeave`; (D22 S-r, 2026-10-21) and its data. -/
def snapTrip (sv : SnapshotM) (cl : CSLists) : SnapTrip :=
  ⟨snapId sv, cl, sv.Metadata'.ConfState'.AutoLeave', sv.Data'⟩

/-! `stamp`, `appendEntry`'s stamping loop, is in `Protocol/Model.lean` (since
2026-10-01: the model's `Step.win` and `Step.propose` stamp too). -/

end logstate

/-! ## The physical abstract state

`NState` is what `ownRaftPhys r id s` (`InvRaftPhys.lean`) is indexed by: the **most
abstract description of the raft struct and the heap hanging off it that still lets
every Go-level spec be stated on `ownRaftPhys` alone**. It is the first of three layers
(notes/decisions.md, "Three layers"):

    Go code and heap  --ownRaftPhys-->  NState
    NState            --NStateRel---->  PState  (Protocol/Model.lean)
    PState            --ownRaftGhost->  protocol properties

**The rule.** If a function cannot be specified with `ownRaftPhys`, refine `NState`
(and `ownRaftPhys` with it) until it can. Do *not* introduce a variant predicate -- a
second ownership predicate for the struct, or one with an extra parameter -- for one
caller's benefit. Until 2026-09-22 there were three (`own_raft_phys_at` with a free
`r.step`, `own_raft_bare` and `own_raft_notrk` with the tracker and/or the log cut
out), and every spec stated on one of them was a spec its callers had to convert into
and out of. The three fields below that are not protocol state replace them:

* `stepfn` is `r.step`. `becomeFollower` writes it *before* calling `reset`, and
  `newRaft` calls `becomeFollower` while it is still nil, so it cannot be a function
  of `role`.
* `progress` is the progress map, id to `*Progress`. Nothing on the election path
  inserts into or deletes from it, so it is stable across every call, and a proof that
  borrows one peer's `Progress` can hand it back before a call and borrow it again
  after, at the same key.
* `prvals` is each peer's `Progress`, as the record `Progress` (with its `Inflights`
  window): what `*pr` and `*pr.Inflights` hold for the `pr` that `progress` maps the
  peer to. (Until 2026-10-02 a pair of Goose values, `tracker.Progress ×
  tracker.Inflights`.) `ownTracker` is indexed by it (`InvTracker.lean`), so a spec
  says how it changes the `Progress`es, or quantifies the new values.
  `maybeSendAppend` needs it: it reads `pr` before `r.send` and calls `pr.SentEntries`
  after, which panics in `StateSnapshot` and, through `Inflights.Add`, on a full window
  -- so it must know, after a call made with the struct sealed, that `pr` still holds
  what it read. (Until 2026-09-29 that was done by a field `lent : option
  ProgressTracker.t`: the tracker's heap was *lent* out of `ownRaftPhys` to the caller,
  and every function that touched the tracker took `lent = None`; before 2026-09-21,
  the variant predicate `own_raft_bare`. A proposed replacement, a "pin" recording one
  `Progress` value, was rejected: `NState` holds only physical state.)
* `log` is `r.raftLog`, the log's location (it never changes).
* `logst` is the log's state (`LogState`).
* `prevote` is `r.preVote` (since 2026-10-04; until then a scope conjunct of
  `ownRaftPhys` pinned it to `false`). Written only by `newRaft`, from
  `Config.PreVote`.

`role` is the *physical* role, `r.state` (`PRole`, four values); `toPState` reads a
pre-candidate as a follower.

The first six fields have `PState`'s names, so that a spec's `s.term` reads the same
as it always did; `role` is the physical role. -/

/-- Ghost facts the raft struct keeps for `node.go` (2026-10-10), lower bounds that only a
`Ready` resets: `outlb` is at most the number of queued messages (`r.msgs` and
`r.msgsAfterAppend`; they only grow until `acceptReady` empties them), and `unst` says
that some unstable entry has not been handed out (`nextUnstable` is non-empty, or a
snapshot is pending). `node.go`'s `run` abandons a computed `Ready` and may later send
it after all, when `HasReady` reports nothing new: that is right only because whatever
the abandoned `Ready` held is still there (`ownRawNodeReady_abandon`, `RNState.outlb`).
`ownRaftPhys` states both (`Hgh_out`, `Hgh_unst`); every step but a storage
acknowledgement keeps them (`NetFrame`, `LocalFrame`). -/
structure NGhost [GooseExts] where
  outlb : Nat := 0
  unst : Bool := false
  /-- (2026-10-17, pre-vote at the `RawNode` layer) a term ceiling: every queued message is of a
  term at most the node's or this (`OutTermOk`). Only the `RawNode` raises it, before a step, to a
  term the budget covers (a received message's, or one past the node's before a `MsgHup`): a
  `MsgPreVote` is at the next term and a granted `MsgPreVoteResp` at the requester's. -/
  tc : w64 := W64 0
  /-- (2026-10-19, D21 M3) **The no-snapshot mode**: a node of a static cluster with a non-empty
  bootstrap log whose storage is never compacted past index `1` (`storCap`, `ownRaftPhys`'s
  `Hns`). A leader then keeps every peer's `Next ≥ 2` (`PrLo`), so `term(Next - 1)` and
  `entries(Next)` never fail and it sends no `MsgSnap` (D21 M0's (N)). Set once, when the node
  is built (`ownRaftPhys_set_ns`), never changed: every step and `Ready` keeps it. (U8 v2: always
  `false`, `ownRaftPhys`'s `NsCap`. raft-final phase 1: kept until its mechanical removal, with
  `LogNsOk`, `NsCap`, `PrOkN`'s and `LogNsKeep`'s flag, in phase 2's raft-level track; no statement
  depends on its value.) -/
  ns : Bool := false
  /-- (raft-final phase 1, 2026-10-29, U7: the design's §2.2) **The transfer requests stamped**:
  the destination and term `(To, Term)` of every stamped `MsgTransferLeader` the node queued
  (`XfOk`'s third clause), each with a witness that its destination leads at that term
  (`ghostRest`'s `xfW`). The only one raft queues is `stepFollower`'s forward to its leader, at
  the follower's term: `raft.Step`'s transfer arm records `(s.lead, s.term)` first, from the leader
  witness (`ownStepGhost_lead`), which `send`'s clause (c) then takes. Only grows; a step keeps it
  (`NetFrame`). (Until then the flags `xf`, leader transfer off, and `bt`, past term `0` for good,
  which the cluster's no-transfer mode set; both deleted with the mode, U9.) -/
  xw : GMap (w64 × w64) Unit := ∅
  /-- (antithesis parity B1, 2026-11-26, option (b)) **The timeout requests stamped**: the destination
  and term `(To, Term)` of every `MsgTimeoutNow` the node queued (`XQOk`'s last clause), each with a
  witness that its destination acknowledged an index past `0` at that term (`ghostRest`'s `xfW`, its
  `xtW` half). Only a leader queues one, to its transferee once that one's `Match` is the last index
  (`sendTimeoutNow`, `SendOk`'s transfer clause): `raft.Step` records `(transferee, term)` before the
  step, from the leader's `Match` witness (`matchedOk`) on a transfer request and from the
  acknowledgement's own (`isMessage`) on an append response (`"%Hxwframe"`). Only grows. -/
  xt : GMap (w64 × w64) Unit := ∅
  /-- (D22 S-d3a, 2026-10-21) **The storage lent**: a mirror of `LogState.lent` (`SnpOk`), which a
  step keeps (`NetFrame`'s `s'.gh = s.gh`), so that the `RawNode` knows across the steps between a
  snapshot's `Ready` and its `Advance` that the application holds the storage. Only the `RawNode`'s
  ghost steps move it: a snapshot `Ready` sets it (`acceptReady`), the absorption of the
  application's receipt clears it (`Advance`). -/
  slent : Bool := false
  /-- (D22 S-d3a) **The snapshot the last `Ready` handed out** (its trip), until the `Advance` that
  steps its acknowledgement: while it is the pending one it is in progress and lent or absorbed
  (`SnpOk`), and a snapshot in progress or absorbed has one recorded; it is a snapshot the node may
  send (`ksn`) at most the commit index. Set by `acceptReady`, cleared by `Advance`. -/
  snp : Option SnapTrip := none
  /-- (U8 v2, 2026-10-29) **The log's storage names** (`LogState.sn`), mirrored (`GhLogOk`), so that
  every step keeps them (`NetFrame`, `LocalFrame`, `SnapStep`: `s'.gh = s.gh`): the snapshots'
  certificates the node holds are of them (`qSrcs`, `ghostRest`'s `certLink`). Set when the node
  is built (`newRaft`), never changed. -/
  sn : StorNames := {}
  /-- (2026-11-09, trace-check S5, `notes/trace-validation-plan.md` Q8) **The cluster's trace
  directory** (`Cluster.trace`): `none` in an untraced cluster, whose nodes' trace logger is nil;
  `some γd` in a traced one, the simulation's ghost names (`traceDir`). Set when the node is built
  (`newRaft`), never changed, so every step keeps it (`NetFrame`, `LocalFrame`: `s'.gh = s.gh`). -/
  tr : Option GName := none
  /-- (2026-11-09, trace-check Q8 stage 1 slice 5, `notes/trace-validation-plan.md` Q11) **The messages
  `send` has just queued**, newest first: each a queued pointer with the state it holds, which
  `ownRaftPhys` keeps in one of its queues (`LqOk`, `InvRaftPhys.lean`), so that `send`'s trace hook,
  which runs after the message is queued, can borrow it back out of raft's state
  (`ownRaftPhysC_lq_lend`). Only `send` moves it: its queue accessor pushes the message, and `send`
  pops it before returning, so every other function keeps it and `send`'s postcondition is unchanged.
  `[]` outside `send` (the `RawNode` predicates record it, `%Hglq`), which the queue-draining closures
  need. A list, not an `Option`, so that `send` pops back to whatever its caller's state held. -/
  lq : List (Loc × MsgSt) := []
  /-- (2026-11-24, #33 S4) **A transfer request was stepped**: set by `raft.Step`'s
  `MsgTransferLeader` arm before the step (`ownRaftPhysC_set_xs`, `"%Hxwframe"`), never cleared.
  Until it is set the node has no transferee and every queued message is of a type the model
  describes (`XfOk`'s last clause): the only untyped messages raft queues, `MsgTimeoutNow` and a
  forwarded `MsgTransferLeader`, come from a transfer request's step or from a transferee
  (`sendTimeoutNow`'s premise, `SendOk`'s transfer clause). The Antithesis harness never steps one
  (`RnScope`), so a `Ready`'s messages are typed there. -/
  xs : Bool := false
  /-- (antithesis parity B1, 2026-11-27, transfer source) **The transfer requests forwarded**: the
  sender `From` of every `MsgTransferLeader` the node queued (`XfOk`'s last clause; `send`'s
  transfer clause). The only one raft queues is `stepFollower`'s forward, which keeps the request's
  `From`: `raft.Step`'s transfer arm records `m.From` first, with `xw`'s record (`"%Hxwframe"`).
  Pure (no witness); only grows. The Antithesis scope bounds it by the cluster's ids
  (`XScopeOk`'s last clause), which a `Ready` reads for a forward's sender (`XReadyOk`). -/
  xsrc : GMap w64 Unit := ∅
  /-- (2026-11-30, #66 tier 2, T2 stage 2: F2/F3) **The append responses recorded**: the sender and
  term `(From, Term)` of every `MsgAppResp` a leader stepped at its term that rejects or accepts a
  non-zero index, each with the sender's entered acknowledgement at that term (`ghostRest`'s `xfW`,
  its `akW` part: `ackFrag`, from the response's `isMessage`). `raft.Step` records it before the step
  (`raft.Step.spec`'s frames: at most `(m.From', s.term)` added), so that `stepLeader` may lower a
  peer's `Next` below the leader's own entries only for a recorded peer (F2). Only grows. -/
  ak : GMap (w64 × w64) Unit := ∅
  /-- (2026-12-12, snapk, ledger "snapk") **The responses heard**: the sender and term `(From, Term)` of every
  `MsgAppResp` and `MsgHeartbeatResp` from another node that a leader stepped at its term, each with what the sender
  entered at that term (`ghostRest`'s `hdW`: `heardW`, or an async-ok cluster). It mirrors raft's "heard from"
  bookkeeping behind `Progress.RecentActive`: the two responses are what set the flag at a leader (`raft.go:1429`,
  `:1626` at the pin `f3888e784`), so a peer whose `RecentActive` is set and that `initProgress` did not add is
  recorded here at the term (`PrActOk`). `raft.Step` records it before the step. Only grows. Unlike `ak` (F2), it
  also holds heartbeat responses and accepting responses of index `0`. -/
  hd : GMap (w64 × w64) Unit := ∅
  /-- (2026-12-12, snapk, ledger "snapk") **The peers added fresh**: every id that `initProgress` gave a `Progress`
  while the node led (a conf change applied at a leader, `switchToConfig`), each with the witness that the id was
  outside a committed configuration (`ghostRest`'s `frW`: `freshW`). It mirrors `Progress.RecentActive`'s other
  source: `initProgress` makes a new peer's `Progress` recently active (`confchange/confchange.go:269`), so such a
  peer may be sent a snapshot before it was heard from (`PrActOk`). `RawNode.ApplyConfChange` records it before the
  change. Only grows. -/
  fr : GMap w64 Unit := ∅

-- (D22 S-d3a) classical: `SnapTrip`'s `entryID` has no decidable equality
noncomputable instance [GooseExts] : DecidableEq NGhost := fun a b => Classical.propDecidable (a = b)


structure NState [GooseExts] where
  term : w64
  vote : w64
  lead : w64
  /-- `r.state`; see `PRole` -/
  role : PRole
  votes : GMap w64 Bool
  outbox : List Msg
  /-- `r.step` -/
  stepfn : GoFunc
  /-- Whether `r.tick` has been set (2026-10-09): every `becomeX` sets it to
  `r.tickElection` or `r.tickHeartbeat` (`ownRaftPhys`'s `Htick`); only `newRaft`'s
  struct, before its `becomeFollower`, has it `nil`. `NStateWf` says it is set. -/
  ticking : Bool
  /-- `r.trk.Progress`, as a map -/
  progress : GMap w64 Loc
  /-- `r.raftLog` -/
  log : Loc
  /-- the log's abstract state -/
  logst : LogState
  /-- `*pr` with its window, per peer -/
  prvals : GMap w64 Progress
  /-- `r.preVote` (2026-10-04) -/
  prevote : Bool
  /-- ghost lower bounds for `node.go` (2026-10-10), see `NGhost` -/
  gh : NGhost := {}
  /-- the read-index state (2026-10-12), see `RdState` -/
  rd : RdState := {}
  /-- `r.leadTransferee` (2026-10-13): the leader-transfer target, `0` for none. Only a
  leader's `MsgTransferLeader` sets it (to another node: `ownRaftPhys` keeps it `≠ id`);
  `reset` (every `becomeX` but `becomePreCandidate`) and `abortLeaderTransfer` clear it.
  Invisible to the protocol (`toPState`). -/
  lt : w64 := W64 0
  /-- `r.pendingConfIndex` (2026-10-13, reconfiguration stage D): the index of the last
  conf-change entry the leader appended (or, after `becomeLeader`, its last index, which may
  hide one), against which `stepLeader` refuses another conf change until it is applied.
  `reset` clears it, `becomeLeader` sets it, `stepLeader`'s proposal loop moves it.
  Invisible to the protocol (`toPState`). -/
  pci : w64 := W64 0
  /-- `r.isLearner` (2026-10-13, reconfiguration stage L; until then a scope conjunct pinned
  it to `false`): what `switchToConfig` last stored, `ok && pr.IsLearner` for the node's own
  `Progress`. Read only by `switchToConfig` itself, right after the store. Invisible to the
  protocol (`toPState`). -/
  isLearner : Bool := false
  /-- `r.stepDownOnRemoval` (2026-10-13, reconfiguration stage A2), recorded: a removed or
  demoted leader steps down in `switchToConfig` exactly when it is set. Never written after
  `newRaft` (`Config.StepDownOnRemoval`). Invisible to the protocol (`toPState`). -/
  sdr : Bool := false
  /-- `r.checkQuorum` (2026-10-17; until then a scope conjunct of `ownRaftPhys` pinned it to
  `false`), recorded: a leader past its election timeout steps `MsgCheckQuorum` and steps down
  when the voters it heard from are no quorum; a node that heard from a leader within the
  election timeout ignores a vote request of a higher term (`Step`'s lease check); a node
  answers a stale leader's `MsgApp`/`MsgHeartbeat` with an empty `MsgAppResp`. Never written
  after `newRaft` (`Config.CheckQuorum`). Invisible to the protocol (`toPState`). -/
  cq : Bool := false

/-- What `switchToConfig` stores in `r.isLearner` (2026-10-13): `ok && pr.IsLearner` for the
node's own `Progress` in the new progress map `prs` -- tracked, and outside the voters `cfg`
(`LearnerFlags`). -/
def learnerOf (cfg : GSet w64) (prs : GMap w64 Loc) (id : w64) : Bool :=
  decide (id ∈ domSet prs ∧ id ∉ cfg)

section step_func
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- Which of the three `stepX` functions `r.step` holds in each role. The `becomeX`
functions assign these, and `Step` dispatches a message it does not handle inline
through `r.step(m)`. (2026-11-30, T2 stage 2: moved before `PrvalsOk`, which reads it.) -/
def stepFuncOf : PRole → GoFunc
  | .follower => functions stepFollower []
  | .candidate | .preCandidate => functions stepCandidate []
  | .leader => functions stepLeader []

/-- (2026-11-30, #66 tier 2, T2 stage 2: F2) **A leader that steps as one leads itself**: at the role
`StateLeader` with `r.step = stepLeader`, `r.lead` is the node. A pure conjunct of `ownRaftPhys`
(`InvRaftPhys.lean`). It reads neither `prvals` nor the log, so a wand that rebuilds `ownRaftPhys`
at new `Progress` values (`switchToConfig`'s `Hback`) gives it back from the old state. With it
`PrvalsOk`'s exemption `v = s.lead` is the node itself outside `becomeFollower` (which stores
`r.step = stepFollower` before its `reset`, the window where the term moves under a leader). -/
def HldOk (id : w64) (s : NState) : Prop :=
  s.role = .leader → s.stepfn = stepFuncOf .leader → s.lead = id

/-- `HldOk` depends on `role`, `stepfn` and `lead` only. -/
theorem HldOk.of_fields {id : w64} {s s' : NState} (H : HldOk id s) (hr : s'.role = s.role)
    (hf : s'.stepfn = s.stepfn) (hl : s'.lead = s.lead) : HldOk id s' := by
  unfold HldOk at *; rw [hr, hf, hl]; exact H

theorem HldOk.not_leader {id : w64} {s : NState} (h : s.role ≠ .leader) : HldOk id s :=
  fun hl => absurd hl h

/-- (2026-12-12, snapk, ledger "snapk") **One peer's `RecentActive` accounted for**: at a leader stepping as
one, a peer `v` other than the node whose `Progress` has `active = a` set was heard from at the term
(`NGhost.hd`) or added fresh while the node led (`NGhost.fr`). -/
def ActOk (id : w64) (s : NState) (v : w64) (a : Bool) : Prop :=
  s.role = .leader → s.stepfn = stepFuncOf .leader → v ≠ id → a = true →
    (s.gh.hd !! (v, s.term)).isSome ∨ (s.gh.fr !! v).isSome

/-- (2026-12-12, snapk, ledger "snapk") **`RecentActive` accounted for**: every peer's `ActOk`. A pure
conjunct of `ownRaftPhys` (`InvRaftPhys.lean`, `"%Hact"`). With it `maybeSendSnapshot`'s gate (`raft.go:686`:
no `MsgSnap` to a peer not recently active) gives the snapshot's receiver a witness (`MsgF3Q`): heard
from at the term (`hdW`) or fresh (`frW`). `reset` clears every flag (vacuous until the role is stored),
`becomeLeader` sets the node's own (exempt), `MsgCheckQuorum` clears the others', and only a response
recorded in `hd` or a peer recorded in `fr` sets one at a leader. -/
def PrActOk (id : w64) (s : NState) : Prop :=
  ∀ v p, s.prvals !! v = some p → ActOk id s v p.active

/-- `ActOk` depends on `role`, `stepfn`, `term`, `hd` and `fr` only. -/
theorem ActOk.of_fields {id : w64} {s s' : NState} {v : w64} {a : Bool} (H : ActOk id s v a)
    (hr : s'.role = s.role) (hf : s'.stepfn = s.stepfn) (ht : s'.term = s.term)
    (hh : s'.gh.hd = s.gh.hd) (hfr : s'.gh.fr = s.gh.fr) : ActOk id s' v a := by
  unfold ActOk at *; rw [hr, hf, ht, hh, hfr]; exact H

/-- An inactive peer, or the node itself, needs nothing. -/
theorem ActOk.of_false {id : w64} {s : NState} {v : w64} : ActOk id s v false :=
  fun _ _ _ h => absurd h (by decide)

theorem ActOk.self {id : w64} {s : NState} {a : Bool} : ActOk id s id a :=
  fun _ _ h => absurd rfl h

/-- A peer heard from at the term (recorded in `hd`), at any flag. -/
theorem ActOk.of_rec {id : w64} {s : NState} {v : w64} {a : Bool}
    (h : v ≠ id → (s.gh.hd !! (v, s.term)).isSome) : ActOk id s v a :=
  fun _ _ hne _ => .inl (h hne)

/-- `PrActOk` depends on `role`, `stepfn`, `term`, `prvals`, `hd` and `fr` only. -/
theorem PrActOk.of_fields {id : w64} {s s' : NState} (H : PrActOk id s) (hr : s'.role = s.role)
    (hf : s'.stepfn = s.stepfn) (ht : s'.term = s.term) (hp : s'.prvals = s.prvals)
    (hh : s'.gh.hd = s.gh.hd := by first | rfl | assumption)
    (hfr : s'.gh.fr = s.gh.fr := by first | rfl | assumption) : PrActOk id s' := by
  intro v p hv; rw [hp] at hv; exact (H v p hv).of_fields hr hf ht hh hfr

theorem PrActOk.vacuous {id : w64} {s : NState}
    (h : s.role = .leader → s.stepfn = stepFuncOf .leader → False) : PrActOk id s :=
  fun _ _ _ hl hf => (h hl hf).elim

theorem PrActOk.not_leader {id : w64} {s : NState} (h : s.role ≠ .leader) : PrActOk id s :=
  PrActOk.vacuous fun hl _ => h hl

/-- New `Progress` values, each peer's flag set only where it was (`MsgCheckQuorum`, the tracker's
methods). -/
theorem PrActOk.act_le {id : w64} {s : NState} {pvs : GMap w64 Progress} (H : PrActOk id s)
    (h : ∀ v p', pvs !! v = some p' → p'.active = true →
      ∃ p, s.prvals !! v = some p ∧ p.active = true) :
    PrActOk id { s with prvals := pvs } := by
  intro v p' hv hl hf hne ha
  obtain ⟨p, hp, hpa⟩ := h v p' hv ha
  exact H v p hp hl hf hne hpa

/-- One peer's `Progress` written, its `ActOk` given. -/
theorem PrActOk.insert {id : w64} {s : NState} {k : w64} {p' : Progress} (H : PrActOk id s)
    (Hp : ActOk id s k p'.active) : PrActOk id { s with prvals := <[k := p']> s.prvals } := by
  intro v p hv
  by_cases hk : k = v
  · subst hk; rw [GMap.lookup_insert_eq] at hv; cases hv; exact Hp
  · rw [GMap.lookup_insert_ne _ _ hk] at hv; exact H v p hv

/-- The records grow: `ActOk` is kept. -/
theorem ActOk.mono {id : w64} {s s' : NState} {v : w64} {a : Bool} (H : ActOk id s v a)
    (hr : s'.role = s.role) (hf : s'.stepfn = s.stepfn) (ht : s'.term = s.term)
    (hh : ∀ k, (s.gh.hd !! k).isSome → (s'.gh.hd !! k).isSome)
    (hfr : ∀ k, (s.gh.fr !! k).isSome → (s'.gh.fr !! k).isSome) : ActOk id s' v a := by
  intro hl hfn hne ha
  rw [hr] at hl; rw [hf] at hfn
  rcases H hl hfn hne ha with h | h
  · left; rw [ht]; exact hh _ h
  · right; exact hfr _ h

theorem PrActOk.mono {id : w64} {s s' : NState} (H : PrActOk id s) (hp : s'.prvals = s.prvals)
    (hr : s'.role = s.role) (hf : s'.stepfn = s.stepfn) (ht : s'.term = s.term)
    (hh : ∀ k, (s.gh.hd !! k).isSome → (s'.gh.hd !! k).isSome)
    (hfr : ∀ k, (s.gh.fr !! k).isSome → (s'.gh.fr !! k).isSome) : PrActOk id s' := by
  intro v p hv; rw [hp] at hv; exact (H v p hv).mono hr hf ht hh hfr

end step_func

section step_func_ne
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
variable [go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-30, #66 tier 2, T2 stage 2) **`r.step` tells a leader's function from the others'**:
the context's `functions` resolve the three names to their generated bodies (`FuncUnfold`), which
differ. What `becomeFollower`'s `r.step = stepFollower` before `reset` says to `PrvalsOk`/`HldOk`. -/
theorem stepFuncOf_ne_leader {ro : PRole} (h : ro ≠ .leader) : stepFuncOf ro ≠ stepFuncOf .leader := by
  intro hf
  cases ro with
  | follower =>
    have e1 : #(functions stepFollower []) = stepFollower.impl := FuncUnfold.func_unfold
    have e2 : #(functions stepLeader []) = stepLeader.impl := FuncUnfold.func_unfold
    simp only [stepFuncOf] at hf
    rw [hf, e2] at e1
    simp [stepLeader.impl, stepFollower.impl] at e1
  | candidate | preCandidate =>
    have e1 : #(functions stepCandidate []) = stepCandidate.impl := FuncUnfold.func_unfold
    have e2 : #(functions stepLeader []) = stepLeader.impl := FuncUnfold.func_unfold
    simp only [stepFuncOf] at hf
    rw [hf, e2] at e1
    simp [stepLeader.impl, stepCandidate.impl] at e1
  | leader => exact h rfl

end step_func_ne

/-! ### The leader's progress bound on a state (2026-10-16, stage R8a, D11) -/

section prvals_ok
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- (2026-11-30, #66 tier 2, T2 stage 2: F2) **The log's terms from index `x` on are `T`** (the base
included): every index at or above `x` the log has a term at holds `T`. -/
def TermFromL (ls : LogState) (T : w64) (x : Int) : Prop :=
  ∀ (j t : w64), x ≤ uint.Z j → plogTermAt ls.prev (ls.sents ++ ls.uents) j = some t → t = T

theorem TermFromL.mono {ls : LogState} {T : w64} {x y : Int} (H : TermFromL ls T x) (h : x ≤ y) :
    TermFromL ls T y :=
  fun j t hj ht => H j t (by omega) ht

/-- Nothing past the last index. -/
theorem TermFromL.past {ls : LogState} {T : w64} {x : Int} (Hnw : LogNoWrap ls)
    (h : uint.Z (logLast ls) < x) : TermFromL ls T x := by
  intro j t hj ht
  exfalso
  have h2 := (plogTermAt_some_range _ _ _ _ ht).2
  have h3 := Hnw.logLast_Z
  unfold plogLastIndexZ at h2
  simp only [List.length_append] at h2
  push_cast at h2
  omega

/-- (F2) **A new log keeps the old one's terms, or has `T`**: what a leader's log change keeps of F2
(an append of entries of the term, stabilisation, a commit, compaction), with (2026-12-01, T2 (A):
the floor `cutFloor` not lower) the base not lower and no snapshot newly pending. -/
def TermsKept (T : w64) (ls ls' : LogState) : Prop :=
  (∀ (j t : w64), plogTermAt ls'.prev (ls'.sents ++ ls'.uents) j = some t →
    plogTermAt ls.prev (ls.sents ++ ls.uents) j = some t ∨ t = T) ∧
  uint.Z ls.prev.index' ≤ uint.Z ls'.prev.index' ∧ (ls'.snap.isSome → ls.snap.isSome) ∧
  -- the storage, whose compaction backs the floors (`ownRaftPhys`'s `prAkW`): constant
  ls'.storage = ls.storage

theorem snap_isSome_of {ls ls' : LogState} (h : ls'.snap = ls.snap ∨ ls'.snap = none) :
    ls'.snap.isSome → ls.snap.isSome := by
  intro hs
  rcases h with e | e
  · rw [e] at hs; exact hs
  · rw [e] at hs; cases hs

theorem TermsKept.of_eq {T : w64} {ls ls' : LogState} (hp : ls'.prev = ls.prev)
    (he : ls'.sents ++ ls'.uents = ls.sents ++ ls.uents)
    (hsn : ls'.snap = ls.snap ∨ ls'.snap = none := by first | exact .inl rfl | exact .inr rfl)
    (hst : ls'.storage = ls.storage := by rfl) :
    TermsKept T ls ls' := by
  refine ⟨?_, by rw [hp]; exact Int.le_refl _, snap_isSome_of hsn, hst⟩
  intro j t h; left; rw [hp, he] at h; exact h

/-- An append of entries of `T` (`appendEntry`'s stamped batch) keeps the old terms. -/
theorem TermsKept.app {T : w64} {ls ls' : LogState} (es : List EntryM) (hp : ls'.prev = ls.prev)
    (he : ls'.sents ++ ls'.uents = ls.sents ++ ls.uents ++ es) (hT : ∀ e ∈ es, e.Term' = T)
    (hsn : ls'.snap = ls.snap ∨ ls'.snap = none := by first | exact .inl rfl | exact .inr rfl)
    (hst : ls'.storage = ls.storage := by rfl) :
    TermsKept T ls ls' := by
  refine ⟨?_, by rw [hp]; exact Int.le_refl _, snap_isSome_of hsn, hst⟩
  intro j t h
  rw [hp, he] at h
  unfold plogTermAt at h ⊢
  by_cases h1 : uint.Z j < uint.Z ls.prev.index'
  · simp only [h1, ↓reduceIte] at h; cases h
  by_cases h2 : uint.Z j = uint.Z ls.prev.index'
  · simp only [h1, h2, ↓reduceIte] at h ⊢; left; exact h
  simp only [h1, h2, ↓reduceIte] at h ⊢
  rw [List.getElem?_append] at h
  split at h
  · left; exact h
  · right
    revert h
    cases hx : es[(uint.Z j - uint.Z ls.prev.index' - 1).toNat - (ls.sents ++ ls.uents).length]? with
    | none => intro h; cases h
    | some e => intro h; simp at h; rw [← h]; exact hT e (List.mem_of_getElem? hx)

theorem TermFromL.kept {ls ls' : LogState} {T : w64} {x : Int} (H : TermFromL ls T x)
    (hk : TermsKept T ls ls') : TermFromL ls' T x := by
  intro j t hj ht
  rcases hk.1 j t ht with h | h
  · exact H j t hj h
  · exact h

/-- (2026-12-01, #66 T2 (A)) **A peer's floor**: what a leader knows is not sent from its own log's
older entries -- its storage-backed compaction point `c` (`storPast`, held per peer in `ownRaftPhys`'s
`prAkW`), at least the log's base; with a snapshot pending, the base (the log answers from there on
by itself). A read the storage answers at or above `firstIndex` is above `c`, so a send's
`entries(Next)` puts the floor at most `Next`. -/
def cutFloor (c : Int) (ls : LogState) : Int :=
  if ls.snap.isSome then uint.Z ls.prev.index' else max c (uint.Z ls.prev.index')

theorem cutFloor_mono {c c' : Int} {ls : LogState} (h : c ≤ c') : cutFloor c ls ≤ cutFloor c' ls := by
  unfold cutFloor; split <;> omega

theorem cutFloor_kept {T : w64} {c : Int} {ls ls' : LogState} (hk : TermsKept T ls ls') :
    cutFloor c ls ≤ cutFloor c ls' := by
  have h1 := hk.2.1; have h2 := hk.2.2.1
  unfold cutFloor
  by_cases hs' : ls'.snap.isSome
  · rw [if_pos (h2 hs'), if_pos hs']; exact h1
  · rw [if_neg hs']; split <;> omega

theorem prev_le_cutFloor (c : Int) (ls : LogState) : uint.Z ls.prev.index' ≤ cutFloor c ls := by
  unfold cutFloor; split <;> omega

/-- (F2) **A leader's view of an unrecorded peer**, at floor `c`: the entries from `Next` on (above the
floor) are of the node's term; in `StateSnapshot` all from the floor (`BecomeProbe` may put `Next`
anywhere); in `StateReplicate` from `Match + 1` (where `BecomeProbe` puts `Next`). What lets
`maybeSendAppend` send only entries of its term to an unrecorded peer (F3): a send needs
`term(Next - 1)` to succeed, which puts the floor at most `Next`. -/
def PrAkC (c : Int) (s : NState) (p : Progress) : Prop :=
  TermFromL s.logst s.term (max (uint.Z p.next) (cutFloor c s.logst)) ∧
  (p.state = .snapshot → TermFromL s.logst s.term (cutFloor c s.logst)) ∧
  (p.state = .replicate → TermFromL s.logst s.term (max (uint.Z p.matched + 1) (cutFloor c s.logst)))

/-- (F2) **A leader's view of peer `v` keeps `Next` above the leader's own entries**, at floor `c`,
unless `v`'s append response at the term is recorded (`NGhost.ak`, with its entered acknowledgement).
(2026-12-01, T2 (A): the floor replaces option (B)'s commit index.) -/
def PrAk (c : Int) (s : NState) (v : w64) (p : Progress) : Prop :=
  (s.gh.ak !! (v, s.term)).isSome ∨ PrAkC c s p

/-- (F2) A `Progress` write keeping `Next` (or raising it), `Match` and the state keeps `PrAk`. -/
theorem PrAk.next_ge {c : Int} {s : NState} {v : w64} {p p' : Progress} (H : PrAk c s v p)
    (hn : uint.Z p.next ≤ uint.Z p'.next) (hm : p'.matched = p.matched) (hst : p'.state = p.state) :
    PrAk c s v p' := by
  rcases H with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · refine .inr ⟨h1.mono (by omega), fun hs => ?_, fun hs => ?_⟩
    · exact h2 (by rw [← hst]; exact hs)
    · rw [hm]; exact h3 (by rw [← hst]; exact hs)

theorem PrAk.fields {c : Int} {s : NState} {v : w64} {p p' : Progress} (H : PrAk c s v p)
    (hn : p'.next = p.next) (hm : p'.matched = p.matched) (hst : p'.state = p.state) : PrAk c s v p' :=
  H.next_ge (by rw [hn]; exact Int.le_refl _) hm hst

/-- (F2) A higher floor: `PrAk` is weaker. -/
theorem PrAk.floor_mono {c c' : Int} {s : NState} {v : w64} {p : Progress} (H : PrAk c s v p)
    (h : c ≤ c') : PrAk c' s v p := by
  have hf := cutFloor_mono (ls := s.logst) h
  rcases H with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨h1.mono (by omega), fun hs => (h2 hs).mono hf, fun hs => (h3 hs).mono (by omega)⟩

/-- (F2) A state with the same log, term and record. -/
theorem PrAk.congr {c : Int} {s s' : NState} {v : w64} {p : Progress} (H : PrAk c s v p)
    (hl : s'.logst = s.logst) (ht : s'.term = s.term) (ha : s'.gh.ak = s.gh.ak) : PrAk c s' v p := by
  unfold PrAk PrAkC at H ⊢; rw [hl, ht, ha]; exact H

/-- (F2) The log changed at a leader: its terms kept or the leader's, the floor not lower. -/
theorem PrAk.kept {c : Int} {s : NState} {v : w64} {p : Progress} {ls' : LogState} (H : PrAk c s v p)
    (hk : TermsKept s.term s.logst ls') : PrAk c { s with logst := ls' } v p := by
  have hf := cutFloor_kept (c := c) hk
  rcases H with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨(h1.mono (by simp only; omega)).kept hk, fun hs => ((h2 hs).mono hf).kept hk,
      fun hs => ((h3 hs).mono (by simp only; omega)).kept hk⟩

/-- (F2) A recorded pair added (`NGhost.ak` only grows). -/
theorem PrAk.ak_grow {c : Int} {s s' : NState} {v : w64} {p : Progress} (H : PrAk c s v p)
    (hl : s'.logst = s.logst) (ht : s'.term = s.term)
    (hA : ∀ k, (s.gh.ak !! k).isSome → (s'.gh.ak !! k).isSome) : PrAk c s' v p := by
  rcases H with h | h
  · left; rw [ht]; exact hA _ h
  · right; unfold PrAkC at h ⊢; rw [hl, ht]; exact h

/-- (F2) `SentEntries` of entries within the log (`Next` only grows). -/
theorem PrAk.sentEntries {c : Int} {s : NState} {v : w64} {p : Progress} {entries bytes : w64}
    (H : PrAk c s v p) (Hnw : LogNoWrap s.logst) (He : 0 ≤ sint.Z entries)
    (Hb : uint.Z p.next + sint.Z entries ≤ uint.Z (logLast s.logst) + 1) :
    PrAk c s v (progressSentEntries p entries bytes) := by
  have Hnw' := Hnw.logLast
  have He' : uint.Z entries = sint.Z entries := by word
  unfold progressSentEntries
  cases hst : p.state with
  | replicate =>
    simp only
    split
    · exact H.next_ge (by simp only; word) rfl (by rw [hst])
    · exact H.fields rfl rfl (by rw [hst])
  | probe =>
    simp only
    split
    · exact H.fields rfl rfl (by rw [hst])
    · exact H
  | snapshot => exact H

/-- (F2) `BecomeSnapshot(i)`, with `Next` at most the floor (`maybeSendSnapshot`'s premise: `term(Next-1)`
failed below the base, or the storage is compacted past `Next - 1`, which raises the floor there). -/
theorem PrAk.becomeSnapshot {c : Int} {s : NState} {v : w64} {p : Progress} (H : PrAk c s v p)
    (i : w64) (hx : uint.Z p.next ≤ cutFloor c s.logst) :
    PrAk c s v (progressBecomeSnapshot p i) := by
  rcases H with h | ⟨h1, -, -⟩
  · exact .inl h
  · have h0 : TermFromL s.logst s.term (cutFloor c s.logst) := h1.mono (by omega)
    refine .inr ⟨h0.mono (by omega), fun _ => h0, fun hs => ?_⟩
    simp [progressBecomeSnapshot, progressResetState] at hs

/-- (F2) `BecomeProbe()` from `StateReplicate` (`Next = Match + 1`) or `StateSnapshot` (anywhere: the
snapshot clause holds from the floor whatever `Next`). -/
theorem PrAk.becomeProbe {c : Int} {s : NState} {v : w64} {p : Progress} (H : PrAk c s v p)
    (Hok : PrOk s.logst p) (Hnw : LogNoWrap s.logst) (hst : p.state ≠ .probe) :
    PrAk c s v (progressBecomeProbe p) := by
  rcases H with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · refine .inr ⟨?_, fun hs => by simp [progressBecomeProbe, progressResetState] at hs,
      fun hs => by simp [progressBecomeProbe, progressResetState] at hs⟩
    cases hs : p.state with
    | snapshot => exact (h2 hs).mono (by omega)
    | replicate =>
      have := Hok.2.2.1; have := Hnw.logLast
      simp only [progressBecomeProbe, progressBecomeProbeNext, hs, reduceCtorEq, ↓reduceIte]
      rw [show uint.Z (p.matched + W64 1) = uint.Z p.matched + 1 by word]
      exact h3 hs
    | probe => exact absurd hs hst

/-- (F2) `BecomeReplicate()` at `Next = Match + 1` (the probe shortcut of `raft37-goose-lean-a2`). -/
theorem PrAk.becomeReplicate_eq {c : Int} {s : NState} {v : w64} {p : Progress} (H : PrAk c s v p)
    (hn : p.next = p.matched + W64 1) : PrAk c s v (progressBecomeReplicate p) := by
  rcases H with h | ⟨h1, -, -⟩
  · exact .inl h
  · refine .inr ⟨?_, fun hs => by simp [progressBecomeReplicate, progressResetState] at hs, fun _ => ?_⟩
    · simp only [progressBecomeReplicate]; rw [← hn]; exact h1
    · simp only [progressBecomeReplicate, progressResetState]
      exact h1.mono (by rw [hn]; word)

/-- (F2) A peer in `StateSnapshot` that is not recorded has the leader's term everywhere from the
floor: any value keeps `PrAk` (`BecomeProbe` then `BecomeReplicate` at an acknowledgement past the
first index). -/
theorem PrAk.of_snapshot {c : Int} {s : NState} {v : w64} {p : Progress} (H : PrAk c s v p)
    (hs : p.state = .snapshot) (p' : Progress) : PrAk c s v p' := by
  rcases H with h | ⟨-, h2, -⟩
  · exact .inl h
  · have h0 := h2 hs
    exact .inr ⟨h0.mono (by omega), fun _ => h0, fun _ => h0.mono (by omega)⟩

/-- (F2) **What a send uses**: at an unrecorded peer whose floor is at most `Next`, the log's terms
from `Next` on are the node's. -/
theorem PrAkC.termFrom {c : Int} {s : NState} {p : Progress} (H : PrAkC c s p)
    (h : cutFloor c s.logst ≤ uint.Z p.next) : TermFromL s.logst s.term (uint.Z p.next) :=
  H.1.mono (by omega)

/-- (2026-12-01, #66 T2 phase 4b: F3) **The entries sent are of the term**: a prefix of a well-formed
log's entries from `i` on (`raftLog.entries(i)`), where the log's terms from `i` on are `T`, has every
entry of `T`. -/
theorem TermFromL.prefix_terms {ls : LogState} {T i : w64} {es : List EntryM}
    (Hwf : PlogWf ls.prev (ls.sents ++ ls.uents)) (H : TermFromL ls T (uint.Z i))
    (Hpre : es <+: plogFrom ls.prev (ls.sents ++ ls.uents) i) : ∀ e ∈ es, e.Term' = T := by
  intro e he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  obtain ⟨t, ht⟩ := Hpre
  have h1 : (plogFrom ls.prev (ls.sents ++ ls.uents) i)[k]? = some e := by
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk
  unfold plogFrom at h1
  rw [List.getElem?_drop] at h1
  have hidx := Hwf _ _ h1
  have hn := Int.self_le_toNat (uint.Z i - uint.Z ls.prev.index' - 1)
  push_cast at hidx
  apply H e.Index' e.Term' (by omega)
  unfold plogTermAt
  rw [if_neg (by omega), if_neg (by omega)]
  rw [show (uint.Z e.Index' - uint.Z ls.prev.index' - 1).toNat =
    (uint.Z i - uint.Z ls.prev.index' - 1).toNat + k by omega, h1]
  rfl

/-- Every tracked peer of a leader is within its log (vacuous for a non-leader: a follower's log
may shrink, and `reset` re-initializes the progress on winning). A pure conjunct of `ownRaftPhys`
(`InvRaftPhys.lean`). (2026-12-01, T2 (A): F2 is `ownRaftPhys`'s `prAkW`, with its storage-backed
floors, no longer a conjunct of this.) -/
def PrvalsOk (s : NState) : Prop :=
  s.role = .leader → ∀ v p, s.prvals !! v = some p → PrOkN s.gh.ns s.logst p

/-- `PrvalsOk` depends on `role`, `prvals`, `logst` and the mode only. -/
theorem PrvalsOk.of_fields {s s' : NState} (H : PrvalsOk s) (hr : s'.role = s.role)
    (hp : s'.prvals = s.prvals) (hl : s'.logst = s.logst) (hg : s'.gh.ns = s.gh.ns := by rfl) :
    PrvalsOk s' := by
  intro h1; rw [hr] at h1; rw [hp, hl, hg]; exact H h1

theorem PrvalsOk.not_leader {s : NState} (h : s.role ≠ .leader) : PrvalsOk s :=
  fun hl => absurd hl h

/-- One peer's `Progress` written. -/
theorem PrvalsOk.insert {s : NState} {pvs : GMap w64 Progress}
    (H : PrvalsOk { s with prvals := pvs }) {k : w64} {p' : Progress}
    (Hp : s.role = .leader → PrOkN s.gh.ns s.logst p') :
    PrvalsOk { s with prvals := <[k := p']> pvs } := by
  intro Hl v p Hv
  simp only at Hl Hv ⊢
  by_cases hk : k = v
  · subst hk; rw [GMap.lookup_insert_eq] at Hv; cases Hv; exact Hp Hl
  · rw [GMap.lookup_insert_ne _ _ hk] at Hv; exact H Hl v p Hv

/-- The log changed, its last index not lower at a leader. -/
theorem PrvalsOk.mono_log {s : NState} {ls' : LogState} (H : PrvalsOk s)
    (Hle : s.role = .leader → uint.Z (logLast s.logst) ≤ uint.Z (logLast ls')) :
    PrvalsOk { s with logst := ls' } :=
  fun Hl v p Hv => (H Hl v p Hv).mono (Hle Hl)

/-- The bound of one tracked peer. -/
theorem PrvalsOk.lookup {s : NState} (H : PrvalsOk s) (Hl : s.role = .leader) {v : w64}
    {p : Progress} (Hv : s.prvals !! v = some p) : PrOkN s.gh.ns s.logst p :=
  H Hl v p Hv

/-- (D21 M3) A leader in the no-snapshot mode tracking any peer has a last index of at least `1`:
the peer's `Next` is at least `2` and at most one past it. -/
theorem PrvalsOk.logLast_pos {s : NState} (H : PrvalsOk s) (Hl : s.role = .leader)
    (hns : s.gh.ns = true) {v : w64} {p : Progress} (Hv : s.prvals !! v = some p) :
    1 ≤ uint.Z (logLast s.logst) := by
  obtain ⟨⟨h1, h2, -, -, -⟩, h⟩ := H Hl v p Hv
  obtain ⟨h3, -, -⟩ := h hns
  omega

end prvals_ok

section prvals_ok2
variable [GooseExts]

/-- What `reset`'s `Visit` closure writes into the peer `v`'s `Progress`, with `li` the log's last
index (`raft.go`'s `reset`: `*pr = Progress{Match: 0, Next: lastIndex+1, ...}; if id == r.id {
pr.Match = lastIndex }`): `Next = lastIndex + 1`, `Match = 0` (`lastIndex` for the node itself),
no pending snapshot, `StateProbe` (the zero `Progress`'s state). -/
def ResetPr (id li v : w64) (p : Progress) : Prop :=
  p.next = li + W64 1 ∧ p.matched = (if v = id then li else W64 0) ∧
  p.pendingSnapshot = W64 0 ∧ p.state = .probe ∧
  -- (2026-12-12, snapk) `RecentActive` cleared (the literal, raft.go:828-837)
  p.active = false

/-- `PrOk` of a value `reset`'s closure writes: `Next = lastIndex + 1`, `Match` `0` or `lastIndex`,
no pending snapshot. -/
theorem PrOk.of_reset_vals {ls : LogState} {p : Progress} (Hnw : LogNoWrap ls)
    (hn : p.next = logLast ls + W64 1) (hm : p.matched = W64 0 ∨ p.matched = logLast ls)
    (hs : p.pendingSnapshot = W64 0) : PrOk ls p := by
  have Hnw := Hnw.logLast
  unfold PrOk; rw [hn, hs]
  rcases hm with hm | hm <;> rw [hm] <;> refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> word

/-- `PrOkN` of a probing value `reset`'s closure writes: in the no-snapshot mode, at a last index of
at least `1`. -/
theorem PrOkN.of_reset_vals {ns : Bool} {ls : LogState} {p : Progress} (Hnw : LogNoWrap ls)
    (hn : p.next = logLast ls + W64 1) (hm : p.matched = W64 0 ∨ p.matched = logLast ls)
    (hs : p.pendingSnapshot = W64 0) (hst : p.state = .probe)
    (Hli : ns = true → 1 ≤ uint.Z (logLast ls)) : PrOkN ns ls p := by
  refine ⟨PrOk.of_reset_vals Hnw hn hm hs, fun h => ?_⟩
  have Hnw' := Hnw.logLast
  have hl := Hli h
  unfold PrLo
  rw [hn, hst]
  exact ⟨by word, (fun h => by cases h), (fun h => by cases h)⟩

theorem ResetPr.prOk {id v : w64} {ls : LogState} {p : Progress}
    (Hnw : LogNoWrap ls) (H : ResetPr id (logLast ls) v p) : PrOk ls p := by
  obtain ⟨h1, h2, h3, -⟩ := H
  refine PrOk.of_reset_vals Hnw h1 ?_ h3
  rw [h2]; split
  · exact .inr rfl
  · exact .inl rfl

/-- `PrOkN` of a value `reset`'s closure writes: in the no-snapshot mode, at a log whose last
index is at least `1` (a node's log holds the non-empty bootstrap log). -/
theorem ResetPr.prOkN {ns : Bool} {id v : w64} {ls : LogState} {p : Progress}
    (Hnw : LogNoWrap ls) (H : ResetPr id (logLast ls) v p)
    (Hli : ns = true → 1 ≤ uint.Z (logLast ls)) : PrOkN ns ls p := by
  refine ⟨H.prOk Hnw, fun h => ?_⟩
  have Hnw' := Hnw.logLast
  have hl := Hli h
  obtain ⟨h1, -, -, h4, -⟩ := H
  unfold PrLo
  rw [h1, h4]
  exact ⟨by word, (fun h => by cases h), (fun h => by cases h)⟩

/-- What a `Changer`'s new progress map holds, given the old one (`InvApplyConfC.lean`,
`ownResult_transfer`): each `Progress` is a copy of the old one at that id (`Match`, `Next` and the
pending snapshot kept) or fresh (`initProgress`: `Match = 0`, `Next = max(LastIndex, 1)`, no
pending snapshot), `li` the `Changer`'s `LastIndex`. -/
def PrKeptAt (old : GMap w64 Progress) (li k : w64) (p' : Progress) : Prop :=
  (∃ p, old !! k = some p ∧ p'.matched = p.matched ∧ p'.next = p.next ∧
    p'.pendingSnapshot = p.pendingSnapshot ∧ p'.state = p.state) ∨
  (p'.matched = W64 0 ∧ uint.Z p'.next = max (uint.Z li) 1 ∧ p'.pendingSnapshot = W64 0 ∧
    p'.state = .probe)

def PrKept (old pvs : GMap w64 Progress) (li : w64) : Prop :=
  ∀ k p', pvs !! k = some p' → PrKeptAt old li k p'

/-- `PrKeptAt` says what `MatchKept` says of `Match`. -/
theorem PrKeptAt.matchKept {old : GMap w64 Progress} {li k : w64} {p' : Progress}
    (H : PrKeptAt old li k p') :
    uint.Z p'.matched = 0 ∨ ∃ p, old !! k = some p ∧ p.matched = p'.matched := by
  rcases H with ⟨p, Hp, hm, -, -, -⟩ | ⟨hm, -, -, -⟩
  · exact .inr ⟨p, Hp, hm.symm⟩
  · left; rw [hm]; rfl

/-- `PrKept` at the log's last index keeps `PrOk`. -/
theorem PrKept.prOk {old pvs : GMap w64 Progress} {ls : LogState}
    (H : PrKept old pvs (logLast ls)) (Hold : ∀ v p, old !! v = some p → PrOk ls p)
    (v : w64) (p : Progress) (Hv : pvs !! v = some p) : PrOk ls p := by
  rcases H v p Hv with ⟨p0, Hp0, hm, hn, hs, hst⟩ | ⟨hm, hn, hs, -⟩
  · exact (Hold v p0 Hp0).fields hn hm hst (by rw [hs]; exact Int.le_refl _)
  · unfold PrOk; rw [hm, hn, hs]
    have := uint_Z_nonneg (logLast ls)
    refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩ <;> word

/-- `PrKept` keeps `PrOkN` (2026-10-19, D21 M3): a kept peer's is the old one; a fresh one is
probing at `max(lastIndex, 1)`, past `1` in the no-snapshot mode once the last index is (a
leader's log holds the bootstrap log and its own entry). -/
theorem PrKept.prOkN {ns : Bool} {old pvs : GMap w64 Progress} {ls : LogState}
    (H : PrKept old pvs (logLast ls)) (Hold : ∀ v p, old !! v = some p → PrOkN ns ls p)
    (Hli : ns = true → 2 ≤ uint.Z (logLast ls))
    (v : w64) (p : Progress) (Hv : pvs !! v = some p) : PrOkN ns ls p := by
  refine ⟨H.prOk (fun v p h => (Hold v p h).1) v p Hv, fun h => ?_⟩
  rcases H v p Hv with ⟨p0, Hp0, hm, hn, hs, hst⟩ | ⟨hm, hn, hs, hst⟩
  · obtain ⟨h1, h2, h3⟩ := (Hold v p0 Hp0).2 h
    refine ⟨by rw [hn]; exact h1, (fun h' => by rw [hm]; exact h2 (hst ▸ h')), by rw [hst]; exact h3⟩
  · have hl := Hli h
    unfold PrLo; rw [hst]
    refine ⟨by omega, (fun h => by cases h), (fun h => by cases h)⟩

end prvals_ok2

section prvals_ok3
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- (2026-11-30, T2 stage 2: F2) `reset`'s `Progress` (`Next = lastIndex + 1`, `StateProbe`) has
nothing from `Next` on: `PrAk` holds at any floor. -/
theorem ResetPr.prAk {c : Int} {s : NState} {id v : w64} {p : Progress}
    (H : ResetPr id (logLast s.logst) v p) (Hnw : LogNoWrap s.logst) : PrAk c s v p := by
  obtain ⟨hn, -, -, hst, -⟩ := H
  have h1 := Hnw.logLast
  have h2 : uint.Z (logLast s.logst) < uint.Z p.next := by rw [hn]; word
  refine .inr ⟨TermFromL.past Hnw (by omega), ?_, ?_⟩
  · intro hs; rw [hst] at hs; cases hs
  · intro hs; rw [hst] at hs; cases hs

/-- (2026-11-30, T2 stage 2: F2) **The leader's last entry is of its term**: the log's term at its last
index (`applyConfChange.spec`'s premise, from the campaign's ghost state, `campOwn`). -/
def LastTermOk (ls : LogState) (T : w64) : Prop :=
  ∀ t, plogTermAt ls.prev (ls.sents ++ ls.uents) (logLast ls) = some t → t = T

/-- (F2) `LastTermOk` from the last entry's term (`plogLast`), of a well-formed log. -/
theorem LastTermOk.of_plogLast {ls : LogState} {T : w64} (Hwf : PlogWf ls.prev (ls.sents ++ ls.uents))
    (H : (plogLast ls.prev (ls.sents ++ ls.uents)).term' = T) : LastTermOk ls T := by
  intro t ht
  have hi := plogLast_index _ _ Hwf
  have he : logLast ls = (plogLast ls.prev (ls.sents ++ ls.uents)).index' := by
    unfold plogLastIndexZ at hi; rw [List.length_append] at hi; unfold logLast; push_cast at hi
    word
  rw [he, plogTermAt_last _ _ Hwf] at ht
  cases ht; exact H

/-- (F2) With the last entry of `T`, the log's terms from its last index on are `T`. -/
theorem TermFromL.of_last {ls : LogState} {T : w64} {x : Int} (Hnw : LogNoWrap ls)
    (H : LastTermOk ls T) (hx : uint.Z (logLast ls) ≤ x) : TermFromL ls T x := by
  intro j t hj ht
  by_cases he : uint.Z j = uint.Z (logLast ls)
  · have : j = logLast ls := by word
    subst this; exact H t ht
  · exact TermFromL.past Hnw (x := uint.Z j) (by omega) j t (Int.le_refl _) ht

/-- (F2) `PrKept` at the log's last index keeps `PrAk`, at any floor: a kept peer's fields are its old
ones, a new one (`initProgress`: `Next = max(lastIndex, 1)`, `StateProbe`) sends from the last entry
on, which is of the leader's term. -/
theorem PrKept.prAk {c : Int} {s : NState} {pvs : GMap w64 Progress}
    (H : PrKept s.prvals pvs (logLast s.logst)) (Hnw : LogNoWrap s.logst)
    (Hlast : LastTermOk s.logst s.term) {v : w64} {p : Progress} (Hv : pvs !! v = some p)
    (Hold : ∀ p0, s.prvals !! v = some p0 → PrAk c s v p0) : PrAk c s v p := by
  rcases H v p Hv with ⟨p0, Hp0, hm, hn, -, hst⟩ | ⟨-, hn, -, hst⟩
  · exact (Hold p0 Hp0).fields hn hm hst
  · refine .inr ⟨TermFromL.of_last Hnw Hlast (by omega), fun hs => ?_, fun hs => ?_⟩ <;>
      (rw [hst] at hs; cases hs)

end prvals_ok3

section phys_state
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The two functions `r.tick` holds once set: the method values `r.tickElection` (a
non-leader's) and `r.tickHeartbeat` (a leader's). Which one is not tied to the role:
both are safe to run in any role (2026-10-09). -/
def TickFnOk (r : Loc) (f : GoFunc) : Prop :=
  f = methods (go.GoType.PointerType raft.ty) go!"tickElection" #r ∨
  f = methods (go.GoType.PointerType raft.ty) go!"tickHeartbeat" #r

/-! ### Transitions of the physical state

Each mirrors a Go function exactly, `r.step` included, and leaves the fields the
function does not write alone. -/

def sendMsgs (s : NState) (ms : List Msg) : NState :=
  { s with outbox := s.outbox ++ ms }

/-- `reset(term)`: clears `Vote` only when the term actually changes, always clears
`lead` and the tally. -/
def resetTo0 (s : NState) (term : w64) : NState :=
  { s with term := term, vote := if term = s.term then s.vote else W64 0, lead := W64 0,
           votes := ∅, lt := W64 0 }

/-- (2026-10-12) and the fresh `readOnly` object `reset` installs last; (2026-10-13) and
`pendingConfIndex` cleared. -/
def resetTo (s : NState) (term : w64) : NState :=
  { resetTo0 s term with rd := { s.rd with ro := ⟨[], ∅, W64 0⟩ }, pci := W64 0 }

def becomeFollower (s : NState) (term lead : w64) : NState :=
  { resetTo s term with lead := lead, role := .follower, stepfn := stepFuncOf .follower,
                        ticking := true }

def becomeCandidate (id : w64) (s : NState) : NState :=
  { resetTo s (s.term + W64 1) with vote := id, role := .candidate,
                                    stepfn := stepFuncOf .candidate, ticking := true }

/-- `becomePreCandidate` (raft.go:912): `r.step`, the tally (`ResetVotes`), `lead :=
None` and the state. **Term and vote unchanged**, and no `reset`: the `Progress` values
are left alone. -/
def becomePrecandidate (s : NState) : NState :=
  { s with role := .preCandidate, lead := W64 0, votes := ∅,
           stepfn := stepFuncOf .preCandidate, ticking := true }

/-- `campaignPreElection`'s request to `dst` (`MsgPreVote` at the next term, with the
last entry id), as `send` queues it. -/
def prevoteReq (id dst term : w64) (last : entryID) : Msg :=
  Msg.mk .preVote id dst term false last.index' last.term' (W64 0) (W64 0) []

/-- What `campaign(t)` leaves, with `pre` whether `t` is `campaignPreElection`: the role
transition, then the self-addressed response and one request per peer in `peers`,
each carrying the log's last entry id. An election is `becomeCandidate` and `MsgVote`s
at the new term; a pre-election is `becomePrecandidate` and `MsgPreVote`s at `Term + 1`
(the term itself does not move). The requests of an election carry the `Context` `cl`
(2026-10-13): `transferCtx t`, the marker for a leader transfer's campaign. -/
def campaignState (id : w64) (s : NState) (pre : Bool) (peers : List w64)
    (cl : List w8 := []) : NState :=
  if pre then
    sendMsgs (becomePrecandidate s)
      ([Msg.plain .preVoteResp id id (s.term + W64 1) false] ++
       peers.map fun dst => prevoteReq id dst (s.term + W64 1)
                 (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)))
  else
    sendMsgs (becomeCandidate id s)
      ([Msg.plain .voteResp id id (becomeCandidate id s).term false] ++
       peers.map fun dst => pvoteReq id dst (becomeCandidate id s).term
                 (plogLast s.logst.prev (s.logst.sents ++ s.logst.uents)) cl)

/-- `becomeLeader` up to its `appendEntry`: what `reset`, the `lead` and `state` writes
and `r.step` leave. -/
def becomeLeaderPre (id : w64) (s : NState) : NState :=
  { resetTo s s.term with lead := id, role := .leader, stepfn := stepFuncOf .leader,
                          ticking := true }

/-- The empty entry a new leader appends (`pb.Entry{Data: nil}`, the zero `Entry`),
stamped at the leader's term and the log's next index. -/
def leaderEntry (s : NState) : EntryM :=
  stamp s.term (logLast s.logst) 0 (zero_val EntryM)

/-- `appendEntry`'s self-acknowledgement, at a state whose log already holds the
appended batch: a `MsgAppResp` to itself at the last index (`r.send(pb.Message{To:
r.id, Type: pb.MsgAppResp, Index: li})`, with `li` what `raftLog.append` returned).
Visible in the abstract outbox since 2026-10-01. -/
def selfAck (id : w64) (s : NState) : Msg :=
  Msg.mk .appResp id id s.term false (logLast s.logst) (W64 0) (W64 0) (W64 0) []

/-- `becomeLeader` up to `appendEntry`'s `send`: `becomeLeaderPre`, `pendingConfIndex` at
the last index (2026-10-13), then the empty entry appended. -/
def becomeLeaderLog (id : w64) (s : NState) : NState :=
  { becomeLeaderPre id s with pci := logLast s.logst,
                              logst := logAppend s.logst [leaderEntry s] }

/-- `becomeLeader`: the empty entry appended and self-acknowledged. -/
def becomeLeader (id : w64) (s : NState) : NState :=
  sendMsgs (becomeLeaderLog id s) [selfAck id (becomeLeaderLog id s)]

/-! ### The connection to the protocol state -/

/-- Each peer's `Progress.Match`. -/
def prvalsMatch (pvs : GMap w64 Progress) : GMap w64 w64 :=
  Progress.matched <$> pvs

/-- Writing one peer's `Progress` without moving its `Match`. -/
theorem prvalsMatch_insert_same (pvs : GMap w64 Progress) (i : w64) (p p' : Progress)
    (Hi : pvs !! i = some p) (Hm : p'.matched = p.matched) :
    prvalsMatch (<[i := p']> pvs) = prvalsMatch pvs := by
  apply GMap.map_eq; intro k
  simp only [prvalsMatch, GMap.fmap_eq, GMap.lookup_fmap]
  by_cases hk : i = k
  · subst hk; rw [GMap.lookup_insert_eq, Hi]; simp [Hm]
  · rw [GMap.lookup_insert_ne _ _ hk]

/-- What `reset` leaves in `Match` (`raft.go:779-808`): `0` for every peer in the
progress map, then `lastIndex()` for the node itself. -/
def resetMatched (id li : w64) (pvs : GMap w64 Progress) : GMap w64 w64 :=
  GMap.imap (fun k _ => some (if k = id then li else W64 0)) pvs

/-- `reset`'s `Match` values are what `Step.win` asks of a new leader, when the node is
in the progress map. -/
theorem resetMatched_leader_ok (id : w64) (s : NState) (Hid : id ∈ domSet s.prvals)
    (ps : PState) (Hb : ps.base = s.logst.prev) (Hl : ps.log = s.logst.sents ++ s.logst.uents) :
    LeaderMatchOk id ps (resetMatched id (logLast s.logst) s.prvals) := by
  constructor
  · have Hid' : (s.prvals !! id).isSome := by
      simpa [domSet, GMap.mem_iff] using Hid
    obtain ⟨p, Hp⟩ := Option.isSome_iff_exists.1 Hid'
    rw [resetMatched, GMap.lookup_imap, Hp]
    simp only [Option.bind_some, ↓reduceIte, Option.some.injEq]
    simp only [plastIndex, plogLastIndexZ, logLast, Hb, Hl, List.length_append]
    congr 1; push_cast; omega
  · intro v x Hne
    rw [resetMatched, GMap.lookup_imap]
    cases s.prvals !! v with
    | none => simp
    | some _ => simp [Hne]; exact fun h => h.symm

/-- `matched` is `Match` for a leader and `∅` otherwise (`PState`): a non-leader's
`Progress` values are whatever its last `reset` left, and no rule reads them. This is
what lets every non-leader spec leave the `Progress` values unconstrained.

A pre-candidate (2026-10-04) is a follower with no leader and an empty tally: the
pre-vote tally in `trk.Votes` is invisible to the protocol
(notes/raft-replication-model.md, "Phase 3 ... Pre-vote"). Its physical `lead` is `0`
too (`becomePreCandidate` sets it, and nothing writes it while the role lasts), but
that is not recorded, so the reading does not depend on it. `prevote` is invisible. -/
def toPState (s : NState) : PState where
  term := s.term
  vote := s.vote
  lead := if s.role = .preCandidate then W64 0 else s.lead
  role := proleRole s.role
  votes := if s.role = .preCandidate then ∅ else s.votes
  outbox := s.outbox
  base := s.logst.prev
  log := s.logst.sents ++ s.logst.uents
  commit := s.logst.committed
  matched := if s.role = .leader then prvalsMatch s.prvals else ∅
  -- (2026-10-12) a non-leader's read-only object is the fresh one `reset` installed
  rd := if s.role = .leader then s.rd else rdNL s.rd

/-- A physical state that can take a protocol step: `r.step` agrees with the role, and
`r.tick` is set (2026-10-09).
Every `becomeX` establishes it. -/
def NStateWf (s : NState) : Prop := s.stepfn = stepFuncOf s.role ∧ s.ticking = true

/-- `s` refines the protocol state `ps`. -/
def NStateRel (s : NState) (ps : PState) : Prop := toPState s = ps ∧ NStateWf s

/-- What `maybeSendAppend` and its callers may send, at the state `s` they were called
in: `ReplOk` (`Protocol/Model.lean`) of the protocol reading of `s`. Replaced
`AppSends` on 2026-10-01. (2026-10-14, reconfiguration stage B7) and an `MsgApp` carries the
sender's commit index exactly (`AppCommitEq`: `sendAppend`'s `Commit: r.raftLog.committed`),
which the dynamic model's `StepR.sendApps`/`win` require (stage B3's finding: I1 fails for an
`MsgApp` with an older commit index). -/
def ReplSends (id : w64) (s : NState) (ms : List Msg) : Prop :=
  ∀ m ∈ ms, ReplOk id (toPState s) m ∧ AppCommitEq (toPState s) m ∧
    -- (D19p, 2026-10-18; every message since 2026-11-25, #33 S4) it goes to a peer of the
    -- progress map (`maybeSendAppend`'s `to`, `maybeSendSnapshot`'s `pr`)
    m.dst ∈ domSet s.progress ∧
    -- (2026-10-19, D21 M3) and never in the no-snapshot mode (`NGhost.ns`): there `Next ≥ 2`
    -- and the storage is never compacted past `1`, so `maybeSendAppend` never falls back to one
    (m.ty = .snap → s.gh.ns = false)

/-- The `ReplOk` half of `ReplSends`: what `StepC.sendApps` takes. -/
theorem ReplSends.replOk {id : w64} {s : NState} {ms : List Msg} (H : ReplSends id s ms) :
    ∀ m ∈ ms, ReplOk id (toPState s) m :=
  fun m hm => (H m hm).1

/-- The `AppCommitEq` part of `ReplSends`. -/
theorem ReplSends.commitEq {id : w64} {s : NState} {ms : List Msg} (H : ReplSends id s ms) :
    ∀ m ∈ ms, AppCommitEq (toPState s) m :=
  fun m hm => (H m hm).2.1

/-- (D19p) The snapshot part of `ReplSends`, at a configuration `c` tracking the progress map. -/
theorem ReplSends.snapTo {id : w64} {s : NState} {ms : List Msg} (H : ReplSends id s ms)
    {c : CfgM} (Hc : domSet s.progress ⊆ c.voters ∪ c.learners) :
    ∀ m ∈ ms, m.ty = .snap → m.dst ∈ c.voters ∪ c.learners :=
  fun m hm _ => (GMap.elem_of_subseteq _ _).1 Hc _ (H m hm).2.2.1

/-! Each physical transition is its protocol counterpart on `toPState`. Stated so that
proofs rewrite rather than unfold. -/

theorem toPState_sendMsgs (s : NState) (ms : List Msg) :
    toPState (sendMsgs s ms) = psendMsgs (toPState s) ms := rfl

/-- The protocol reading's read state, with the read-only object reset (2026-10-12). -/
theorem rdNL_toPState (s : NState) : rdNL (toPState s).rd = rdNL s.rd := by
  by_cases h : s.role = .leader <;> simp [toPState, h, rdNL]

theorem toPState_becomeFollower (s : NState) (term lead : w64) :
    toPState (becomeFollower s term lead) = pbecomeFollower (toPState s) term lead := by
  have h := rdNL_toPState s
  unfold toPState becomeFollower resetTo resetTo0 pbecomeFollower at *
  simp only at *
  rw [h]; rfl

/-- `reset`'s conditional clear of the vote is overwritten by `vote := id`. -/
theorem toPState_becomeCandidate (id : w64) (s : NState) :
    toPState (becomeCandidate id s) = pbecomeCandidate id (toPState s) := by
  have h := rdNL_toPState s
  unfold toPState becomeCandidate resetTo resetTo0 pbecomeCandidate at *
  simp only at *
  rw [h]; rfl

/-- `lastIndex()` as the two layers write it. -/
theorem plastIndex_toPState (s : NState) : plastIndex (toPState s) = logLast s.logst := by
  simp only [plastIndex, plogLastIndexZ, logLast, toPState, List.length_append]
  congr 1; push_cast; omega

theorem leaderEntry_toPState (s : NState) : leaderEntry s = pleaderEntry (toPState s) := by
  rw [leaderEntry, pleaderEntry, plastIndex_toPState]; rfl

/-- `becomeLeader`, with the `Progress` values `reset` left: the protocol's win, up to
its broadcast. -/
theorem toPState_becomeLeader (id : w64) (s : NState) (pvs : GMap w64 Progress) :
    toPState { becomeLeader id s with prvals := pvs } =
      psendMsgs (pwinState id (toPState s) (prvalsMatch pvs))
        [pselfAck id (pwinState id (toPState s) (prvalsMatch pvs))] := by
  have Hw : toPState { becomeLeaderLog id s with prvals := pvs } =
      pwinState id (toPState s) (prvalsMatch pvs) := by
    simp only [becomeLeaderLog, becomeLeaderPre, resetTo, resetTo0, toPState, pwinState, pappend,
      pbecomeLeader, logAppend, leaderEntry_toPState, List.append_assoc, ite_true, rdNL_ite]
    rfl
  rw [← Hw]
  simp only [becomeLeader, pselfAck, sendMsgs, psendMsgs]
  have Hl := plastIndex_toPState { becomeLeaderLog id s with prvals := pvs }
  rw [Hl]
  rfl

theorem toPState_votes (s : NState) (v : GMap w64 Bool) (Hr : s.role ≠ .preCandidate) :
    toPState { s with votes := v } = { toPState s with votes := v } := by
  simp [toPState, Hr]

/-- A pre-candidate's tally is invisible. -/
theorem toPState_votes_pre (s : NState) (v : GMap w64 Bool) (Hr : s.role = .preCandidate) :
    toPState { s with votes := v } = toPState s := by
  simp [toPState, Hr]

/-- `becomePreCandidate` is, protocol-wise, a step down to a follower with no leader at
the same term: the vote is kept, the tally cleared. -/
theorem toPState_becomePrecandidate (s : NState) :
    toPState (becomePrecandidate s) = pbecomeFollower (toPState s) s.term (W64 0) := by
  by_cases h : s.role = .leader <;>
    simp [toPState, becomePrecandidate, pbecomeFollower, proleRole, h, rdNL]

/-- The protocol's reading of the role, the leader and a follower's tally. -/
theorem toPState_role (s : NState) : (toPState s).role = proleRole s.role := rfl

theorem toPState_lead_0 (s : NState) (Hl : s.lead = W64 0) : (toPState s).lead = W64 0 := by
  simp only [toPState]; split <;> simp_all

theorem toPState_lead_nonpre (s : NState) (Hr : s.role ≠ .preCandidate) :
    (toPState s).lead = s.lead := by
  simp [toPState, Hr]

theorem toPState_votes_nonpre (s : NState) (Hr : s.role ≠ .preCandidate) :
    (toPState s).votes = s.votes := by
  simp [toPState, Hr]

/-- `FollowerVotesOk` of the protocol reading, for the physical role. -/
theorem followerVotesOk_phys (s : NState) (Hfv : FollowerVotesOk (toPState s))
    (Hr : s.role = .follower) : s.votes = ∅ := by
  have Hrole : (toPState s).role = .follower := by simp [toPState, Hr, proleRole]
  have := Hfv Hrole
  simpa [toPState, Hr] using this

theorem nstateWf_becomeFollower (s : NState) (term lead : w64) :
    NStateWf (becomeFollower s term lead) := ⟨rfl, rfl⟩

theorem nstateWf_becomeLeader (id : w64) (s : NState) : NStateWf (becomeLeader id s) :=
  ⟨rfl, rfl⟩

/-- A state with new `Progress` values is as well-formed as before: `r.step` and the
role are untouched. -/
theorem nstateWf_prvals (s : NState) (pvs : GMap w64 Progress) (H : NStateWf s) :
    NStateWf { s with prvals := pvs } := H

/-- New `Progress` values are invisible to the protocol unless the node is leader and
`Match` moved. -/
theorem toPState_prvals (s : NState) (pvs : GMap w64 Progress)
    (H : s.role = .leader → prvalsMatch pvs = prvalsMatch s.prvals) :
    toPState { s with prvals := pvs } = toPState s := by
  by_cases Hr : s.role = .leader
  · simp [toPState, Hr, H Hr]
  · simp [toPState, Hr]

/-- The common case: a non-leader. -/
theorem toPState_prvals_nl (s : NState) (pvs : GMap w64 Progress) (Hr : s.role ≠ .leader) :
    toPState { s with prvals := pvs } = toPState s :=
  toPState_prvals s pvs (fun h => absurd h Hr)

theorem nstateWf_sendMsgs (s : NState) (ms : List Msg) (H : NStateWf s) :
    NStateWf (sendMsgs s ms) := H

/-- `ReplOk` reads only the term, the log and the commit index. -/
theorem replOk_proper (id : w64) (ps ps' : PState) (m : Msg)
    (Ht : ps'.term = ps.term) (Hb : ps'.base = ps.base) (Hl : ps'.log = ps.log)
    (Hc : ps'.commit = ps.commit) (H : ReplOk id ps m) : ReplOk id ps' m := by
  unfold ReplOk AppOk SnapOk at *
  rw [Ht, Hb, Hl, Hc]; exact H

/-- `replAC_proper` for `ReplSends`'s element (D19p: with the destination's peer), at a state with
the same progress map. -/
theorem replACS_proper (id : w64) (s s' : NState) (m : Msg)
    (Ht : (toPState s').term = (toPState s).term) (Hb : (toPState s').base = (toPState s).base)
    (Hl : (toPState s').log = (toPState s).log) (Hc : (toPState s').commit = (toPState s).commit)
    (Hp : s'.progress = s.progress)
    (H : ReplOk id (toPState s) m ∧ AppCommitEq (toPState s) m ∧
      m.dst ∈ domSet s.progress ∧ (m.ty = .snap → s.gh.ns = false))
    (Hg : s'.gh.ns = s.gh.ns) :
    ReplOk id (toPState s') m ∧ AppCommitEq (toPState s') m ∧
      m.dst ∈ domSet s'.progress ∧ (m.ty = .snap → s'.gh.ns = false) :=
  ⟨replOk_proper id _ _ m Ht Hb Hl Hc H.1, fun h => by rw [Hc]; exact H.2.1 h,
    by rw [Hp]; exact H.2.2.1, fun h => by rw [Hg]; exact H.2.2.2 h⟩

theorem replSends_prvals (id : w64) (s : NState) (pvs : GMap w64 Progress) (ms : List Msg) :
    ReplSends id { s with prvals := pvs } ms ↔ ReplSends id s ms := by
  unfold ReplSends
  constructor <;> intro H m Hm <;>
    exact ⟨replOk_proper _ _ _ _ rfl rfl rfl rfl (H m Hm).1, (H m Hm).2.1, (H m Hm).2.2⟩

theorem replSends_app (id : w64) (s : NState) (ms1 ms2 : List Msg)
    (H1 : ReplSends id s ms1) (H2 : ReplSends id s ms2) : ReplSends id s (ms1 ++ ms2) := by
  intro m Hm
  rcases List.mem_append.1 Hm with h | h
  · exact H1 m h
  · exact H2 m h

/-- Sending messages, or changing `Progress` values, does not change what `ReplOk`
reads. -/
theorem replSends_send_prvals (id : w64) (s : NState) (ms0 : List Msg)
    (pvs : GMap w64 Progress) (ms : List Msg) :
    ReplSends id { sendMsgs s ms0 with prvals := pvs } ms ↔ ReplSends id s ms := by
  unfold ReplSends
  constructor <;> intro H m Hm <;>
    exact ⟨replOk_proper _ _ _ _ rfl rfl rfl rfl (H m Hm).1, (H m Hm).2.1, (H m Hm).2.2⟩

end phys_state

end EtcdGrove
end Perennial

-- Projection lemmas, `@[simp, word_unfold]` (ProjSimps.lean).
proj_simps Perennial.EtcdGrove.inflightsAbs Perennial.EtcdGrove.inflightsReset Perennial.EtcdGrove.inflightsAdd Perennial.EtcdGrove.inflightsNew Perennial.EtcdGrove.progressResetState Perennial.EtcdGrove.progressBecomeProbe Perennial.EtcdGrove.progressBecomeReplicate Perennial.EtcdGrove.progressBecomeSnapshot Perennial.EtcdGrove.progressSentCommit Perennial.EtcdGrove.logAppend Perennial.EtcdGrove.logRestore Perennial.EtcdGrove.sendMsgs Perennial.EtcdGrove.resetTo Perennial.EtcdGrove.becomeFollower Perennial.EtcdGrove.becomeCandidate Perennial.EtcdGrove.becomePrecandidate Perennial.EtcdGrove.becomeLeaderPre Perennial.EtcdGrove.becomeLeaderLog

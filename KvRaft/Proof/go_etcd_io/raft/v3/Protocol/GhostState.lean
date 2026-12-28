-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/GhostState.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/protocol.v, lines 2494–3198 at feb5c73d4: messages, a node's
protocol state `ownRaftGhost`, the history invariants, the commit invariant, the
proposal registry, and the pure facts about the vote tally. (On top of
`Protocol/Ghost.lean`; the log ghost state across a step is `Protocol/StepGhost.lean`.)

Lean notes:
* Proofs are skeletons: every lemma's proof that is not done is `sorry`, on the line
  after a `-- PORT: proof` marker. Persistent/Timeless instances are proved.
* Names as in `Protocol/Ghost.lean`: `is_message` → `isMessage`, `own_log_ghost` →
  `ownLogGhost`, `own_raft_ghost` → `ownRaftGhost`, `raft_commit_inv` →
  `raftCommitInv`; Prop-valued `vote_hist_ok` → `VoteHistOk`, `terms_ok` → `TermsOk`,
  `log_ok` → `LogOk`, `role_ok` → `RoleOk`, ...; `msg_free` (a `bool`) is `MsgFree`
  (the name `Model.lean` uses). Rocq's `Notation term_rec`/`prop_rec` are the
  `abbrev`s `TermRec`/`PropRec`, left-nested as in Rocq (`((γt, b), l0)`,
  `((γq, γk), e0)`), so `.1.1`/`.1.2`/`.2` read as in Rocq. The vote-time log data
  `(T, d, F)` is `((T, d), F) : (w64 × Bool) × List EntryM` for the same reason.
* `DfracDiscarded` is `DFrac.discard`; the half `1/2` is `(1 : Qp).half`.
* Rocq's section has `invGS Σ` throughout; here `[InvGS GF]` is a section variable only
  from `raftCommitInv` on (the definitions before it do not use invariants, and an
  unused instance binder would be one more thing for their users to supply).
* `pbecome_follower_vote_ne`/`_same`, `vote_hist_ok_eq` are Rocq `Local`; they are
  public here (later modules use them).
* `vote_hist_fresh`, `ev_pair`, `elem_of_granted*` keep their Rocq (snake_case) names
  (they do not start with a definition's name).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.Ghost
public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.RaftState
public import Perennial.Ghost.GhostVar
public import Iris.BI.Lib.Atomic
public import Iris.Instances.Lib.FUpd
public import Perennial.Std.Namespaces
public import Perennial.GooseLang.CrashToken

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI GMap go_etcd_io.raft.v3

section ghost
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF]
variable {md : Bool}

/-! ### Read-index (2026-10-12; see `Protocol/ReadIndex.lean`) -/

/-- The read context `c` was deposited when the global committed log was `Lc` (2026-10-14,
stage R: `read_deposit`; until then `Lc` was a committed log the client knew when it created
the context). The registry element also names the read's result predicate (`isRead`). -/
def readReq (γ : RaftNames) (c : List w8) (Lc : List EntryM) : IProp GF :=
  iprop(∃ γq : GName, c ↪[γ.reReads]□ ((γq, Lc) : GName × List EntryM) ∗ isCommitted γ Lc)

instance readReq_persistent (γ : RaftNames) (c : List w8) (Lc : List EntryM) :
    Persistent (readReq (GF := GF) γ c Lc) := by
  unfold readReq; infer_instance

/-- What a `ReadState{Index: i, RequestCtx: c}` promises: the log `c` was created with is no
longer than `i`. -/
def readOk (γ : RaftNames) (c : List w8) (i : w64) : IProp GF :=
  iprop(∃ Lc, readReq γ c Lc ∗ ⌜(Lc.length : Int) ≤ uint.Z i⌝)

instance readOk_persistent (γ : RaftNames) (c : List w8) (i : w64) :
    Persistent (readOk (GF := GF) γ c i) := by
  unfold readOk; infer_instance

/-- A leader's record of a request: its context and read index, and whether it was doomed
at arrival (the term and quorum of the acknowledgements that doomed it). -/
abbrev RqRec := (List w8 × w64) × Option (w64 × GSet w64)

/-- A record doomed by a commit fact of a term `t'` above `T` at a nonzero index (the doom
fact, `cqAt`, with its configuration data; since 2026-10-14, reconfiguration stage B4). The
record's set `U` holds the doom fact's quorum and (since stage B5, dynamic mode) the quorums of
the doom fact's witnesses of terms above `T` (the paper's section 8, case `j_r ≤ j_m - 2`), every
member of which acknowledged at a term above `T`: a node at term `T` is in none of them
(`ownRaftGhost_not_doomed`). The doom fact's witnesses are restated with that inclusion (the
arrival chose them, `doomed_intro`). -/
def doomed (γ : RaftNames) (T t' : w64) (U : GSet w64) : IProp GF :=
  iprop(∃ n G a c q, ⌜uint.Z T < uint.Z t' ∧ 0 < uint.Z n ∧ ∀ x, x ∈ q → x ∈ U⌝ ∗
    cqAt γ t' n G a c q ∗
    (∀ (u : w64), ∀ (_ : u ∈ U), ∃ (t'' i'' : w64),
      ⌜uint.Z T < uint.Z t'' ∧ 0 < uint.Z i''⌝ ∗ isAcked γ u t'' i'') ∗
    dynOn γ iprop(∀ (k : Nat), ∀ (_ : IsConfPos G k ∧ k < (uint.Z a).toNat), ∀ (_ : γ.reBoot.length ≤ k),
      ∃ (tw nw : w64) (Gw : List EntryM) (aw : w64) (cw : CfgM) (qw : GSet w64),
        ⌜WitOk G k tw nw Gw aw (uint.Z t' + 1) ∧ (uint.Z T < uint.Z tw → ∀ x, x ∈ qw → x ∈ U)⌝ ∗
        cqAt γ tw nw Gw aw cw qw))

instance doomed_persistent (γ : RaftNames) (T t' : w64) (q : GSet w64) :
    Persistent (doomed (GF := GF) γ T t' q) := by
  unfold doomed
  refine exists_persistent _ (h := fun n => ?_)
  refine exists_persistent _ (h := fun G => ?_)
  refine exists_persistent _ (h := fun a => ?_)
  refine exists_persistent _ (h := fun c => ?_)
  refine exists_persistent _ (h := fun q1 => ?_)
  refine @sep_persistent _ _ _ _ inferInstance ?_
  refine @sep_persistent _ _ _ _ inferInstance ?_
  refine @sep_persistent _ _ _ _ ?_ ?_
  · refine forall_persistent _ (h := fun u => ?_)
    refine forall_persistent _ (h := fun hu => ?_)
    infer_instance
  · exact dynOn_persistent _ _

def rqRecOk (γ : RaftNames) (T : w64) (r : RqRec) : IProp GF :=
  match r.2 with
  | none => readOk γ r.1.1 r.1.2
  | some p => doomed γ T p.1 p.2

instance rqRecOk_persistent (γ : RaftNames) (T : w64) (r : RqRec) :
    Persistent (rqRecOk (GF := GF) γ T r) := by
  unfold rqRecOk; split <;> infer_instance

/-- The registry of the read requests the leader `L` of `T` recorded, at least `recs`. -/
def rqLb (γ : RaftNames) (L T : w64) (recs : List RqRec) : IProp GF :=
  iprop(∃ γl γq, ⌜γ.reRdq !! L = some γl⌝ ∗ T ↪[γl]□ γq ∗ monoListLbOwn γq recs)

instance rqLb_persistent (γ : RaftNames) (L T : w64) (recs : List RqRec) :
    Persistent (rqLb (GF := GF) γ L T recs) := by
  unfold rqLb; infer_instance
/-- A follower `v`'s acknowledgement of the first `q` of the leader's records: none of them
is doomed by a quorum containing `v`. -/
def HbAckOk (v : w64) (q : Nat) (recs : List RqRec) : Prop :=
  q ≤ recs.length ∧ ∀ r ∈ recs.take q, ∀ t' qq, r.2 = some (t', qq) → v ∉ qq

/-! ### Campaign records' dynamic facts (2026-10-14, reconfiguration stage B5)

What the dynamic proof needs of a campaign `(F, k)` of `c` in `T`, beyond `isCampK` (which sits
below the commit facts and cannot name them): I1 of the campaign log at `k` (`RInv`'s, at the
campaign), its records, and the candidate's `commitIn` of `k` at a term below `T` -- the
commit fact that justifies `k` and the witnesses of the conf entries below `k` (the paper's
repair 3). A vote request carries it (`isMessage`), and so does every vote cast for the
candidate (`voteJust`): the winners' are found through their votes. -/
def campDyn (γ : RaftNames) (c T : w64) (F : List EntryM) : IProp GF :=
  iprop(∃ (k tm : w64), ⌜uint.Z tm < uint.Z T ∧ ConfI1 F (uint.Z k).toNat ∧ PlogWf base0 F⌝ ∗
    isCampK γ c T F k ∗ logRecs γ base0 F ∗ commitIn γ F k tm)

instance campDyn_persistent (γ : RaftNames) (c T : w64) (F : List EntryM) :
    Persistent (campDyn (GF := GF) γ c T F) := by
  unfold campDyn; infer_instance
instance campDyn_timeless (γ : RaftNames) (c T : w64) (F : List EntryM) :
    Timeless (campDyn (GF := GF) γ c T F) := by
  unfold campDyn; infer_instance

/-- What the rules that read the configuration need of the node's reconfiguration state
(2026-10-14, stage B5), at the configuration `c` of the step: static, `c` is the ghost state's;
dynamic, the full log's prefix `fpR` (with records, so the ghost state's), I1 of the full log at the
commit index at a candidate or a leader (2026-11-29, #64: until then at every role; a follower
restarted at a lost commit index may hold two conf entries above it, and the campaign takes I1 from
its guard instead, `campI1`), a configuration index `a ≤ commit` whose prefix's configuration is `c` (`CfgAt`), at
a leader at most one conf entry at or past `a` (I3), at a candidate `a` is the commit index (I2).
(2026-10-31, durability R5: no longer a candidate's campaign record, which may be pending; `win`
takes it from its quorum's votes.) The dynamic refinement
(`RefinementDyn.lean`) supplies it from `RInv`. -/
def dynEnv (γ : RaftNames) (id : w64) (c : CfgM) (s : PState) : IProp GF :=
  iprop(⌜CfgStatic γ c⌝ ∨ (⌜γ.reDyn ≠ none⌝ ∗ ∃ (fpR : List EntryM) (a : w64) (M : DecMap),
    ⌜FullOk s.base fpR ∧ (s.role ≠ .follower → ConfI1 (fpR ++ s.log) (uint.Z s.commit).toNat) ∧
      uint.Z a ≤ uint.Z s.commit ∧ CfgAt γ M ((fpR ++ s.log).take (uint.Z a).toNat) c ∧
      (s.role = .leader → confCount ((fpR ++ s.log).drop (uint.Z a).toNat) ≤ 1) ∧
      (s.role = .candidate → a = s.commit)⌝ ∗
    logRecs γ base0 fpR ∗ decLb γ M))


instance dynEnv_persistent (γ : RaftNames) (id : w64) (c : CfgM) (s : PState) :
    Persistent (dynEnv (GF := GF) γ id c s) := by
  unfold dynEnv; infer_instance

theorem dynEnv_static (γ : RaftNames) (id : w64) (c : CfgM) (s : PState) (HC : CfgStatic γ c) :
    ⊢ dynEnv (GF := GF) γ id c s := by
  unfold dynEnv; ileft; ipureintro; exact HC

/-- (2026-11-29, #64) **I1 at a campaign**, which `dynEnv` no longer gives a follower: statically
nothing; dynamically, I1 of the full log at the commit index, over the full prefix with records. The
dynamic refinement supplies it from the campaign guard (`StepR.campaign`: at most one conf entry past
`applied`, the upstream stale-configuration fix's), where a follower restarted at a lost commit
index has no I1 of its own. -/
def campI1 (γ : RaftNames) (s : PState) : IProp GF :=
  iprop(⌜γ.reDyn = none⌝ ∨ ∃ (fpR : List EntryM),
    ⌜FullOk s.base fpR ∧ ConfI1 (fpR ++ s.log) (uint.Z s.commit).toNat⌝ ∗ logRecs γ base0 fpR)

instance campI1_persistent (γ : RaftNames) (s : PState) : Persistent (campI1 (GF := GF) γ s) := by
  unfold campI1; infer_instance

theorem campI1_static (γ : RaftNames) (s : PState) (h : γ.reDyn = none) :
    ⊢ campI1 (GF := GF) γ s := by
  unfold campI1; ileft; ipureintro; exact h

/-! ### Messages -/

/-- (2026-11-30, #66 tier 2, T2) **An acknowledgement of node `v` minted** (entered): its fragment in
`v`'s acknowledgement map, `(t, i)` included even at `i = 0` (where `isAcked` is trivial). What a
rejection carries (F1: a rejecting `MsgAppResp` at term `t` is sent once its batch, which mints the
trivial acknowledgement `(t, 0)`, is entered) and what a leader that sends a truncating message of
its term to `v` knows (F3). -/
def ackFrag (γ : RaftNames) (v t i : w64) : IProp GF :=
  iprop(∃ γa, ⌜γ.reAcks !! v = some γa⌝ ∗ (t, i) ↪[γa]□ ())

instance ackFrag_persistent (γ : RaftNames) (v t i : w64) :
    Persistent (ackFrag (GF := GF) γ v t i) := by
  unfold ackFrag; infer_instance

instance ackFrag_timeless (γ : RaftNames) (v t i : w64) :
    Timeless (ackFrag (GF := GF) γ v t i) := by
  unfold ackFrag; infer_instance

/-- (2026-11-30, #66 tier 2, T2) **F3, the message fact**: an append request is all of its term, a
snapshot message's snapshot is of its term (since 2026-12-01: at least its term, which a client's
snapshot in place of raft's keeps, `isMessage_snap_recontent`), or the receiver has an acknowledgement
of the term entered.
`True` for every other message. (2026-12-01, T2 phase 4b) Carried on the network beside `isMessage`
(`isRaftMsg`'s last conjunct, from the sender's outbox clause `MsgF3Q` and its `akW`), and taken by the
receive (`recvMsg`) to the volatile witness (`durWit_accept`, `durWit_restore`). (Moved here from the
volatile witness's section: it needs no crash names.) -/
def msgF3 (γ : RaftNames) (m : Msg) : IProp GF :=
  match m.ty with
  | .app => iprop(⌜∀ e ∈ m.entries, e.Term' = m.term⌝ ∨ ∃ i, ackFrag γ m.dst m.term i)
  | .snap => iprop(⌜uint.Z m.term ≤ uint.Z m.logterm⌝ ∨ ∃ i, ackFrag γ m.dst m.term i)
  | _ => iprop(True)

instance msgF3_persistent (γ : RaftNames) (m : Msg) : Persistent (msgF3 (GF := GF) γ m) := by
  unfold msgF3; split <;> infer_instance

/-- (2026-12-01, T2 phase 4b) F3 of a message neither an append request nor a snapshot. -/
theorem msgF3_of_ne (γ : RaftNames) (m : Msg) (h : m.ty ≠ .app ∧ m.ty ≠ .snap) :
    ⊢ msgF3 (GF := GF) γ m := by
  unfold msgF3
  split
  · rename_i h'; exact absurd h' h.1
  · rename_i h'; exact absurd h' h.2
  · itrivial

/-- (2026-11-30, #66 tier 2, T2 stage 2) An acknowledgement of a non-zero index holds its fragment. -/
theorem isAcked_ackFrag (γ : RaftNames) (v t i : w64) (hi : uint.Z i ≠ 0) :
    isAcked (GF := GF) γ v t i ⊢ ackFrag γ v t i := by
  unfold isAcked ackFrag
  iintro (%h | ⟨H, -⟩)
  · exact absurd h hi
  · iexact H


/-- (restart S7.3, 2026-11-14; `notes/restart-s7-p2a.md`) **A snapshot's destination is tracked**:
statically nothing (the tracked bound is `isMessage`'s own clause); dynamically a voter or learner
of the configuration `c` of a committed log `L` under recorded decisions (`CfgAt`): the sender's
tracker's configuration when it sent it (`maybeSendSnapshot` sends only to a peer of its progress
map, whose ids are the configuration's). Raft v3 (`565c2bd`) sets the tracker only through
`switchToConfig`, called from `newRaft` (`raft.go:479`, `Storage.InitialState`'s `ConfState`),
`appliedSnap` (`raft.go:787`, an applied snapshot's certified configuration) and `applyConfChange`
(`raft.go:1971`, the committed conf entries the application applies, `ApplyConfChange`'s `DynCCPre`);
`restore` does not touch it. -/
def snapDstOk (γ : RaftNames) (d : w64) : IProp GF :=
  iprop(⌜γ.reDyn = none⌝ ∨ ∃ (L : List EntryM) (M : DecMap) (c : CfgM),
    isCommitted γ L ∗ decLb γ M ∗ ⌜CfgAt γ M L c ∧ d ∈ c.voters ∪ c.learners⌝)

instance snapDstOk_persistent (γ : RaftNames) (d : w64) :
    Persistent (snapDstOk (GF := GF) γ d) := by
  unfold snapDstOk; infer_instance

/-- (restart S7.3) **A configuration of a committed log** (dynamically; statically nothing): what a
sender knows of its tracker's configuration `c` (`cfgCommitted_of_env`), from which a snapshot to a
voter or learner of `c` has `snapDstOk`. -/
def cfgCommitted (γ : RaftNames) (c : CfgM) : IProp GF :=
  iprop(⌜γ.reDyn = none⌝ ∨ ∃ (L : List EntryM) (M : DecMap),
    isCommitted γ L ∗ decLb γ M ∗ ⌜CfgAt γ M L c⌝)

instance cfgCommitted_persistent (γ : RaftNames) (c : CfgM) :
    Persistent (cfgCommitted (GF := GF) γ c) := by
  unfold cfgCommitted; infer_instance

theorem snapDstOk_of_cfg (γ : RaftNames) (c : CfgM) (d : w64) (h : d ∈ c.voters ∪ c.learners) :
    cfgCommitted (GF := GF) γ c ⊢ snapDstOk γ d := by
  unfold cfgCommitted snapDstOk
  iintro (%H | ⟨%L, %M, #HL, #HM, %HC⟩)
  · ileft; ipureintro; exact H
  · iright; iexists L, M, c
    iframe HL HM
    ipureintro; exact ⟨HC, h⟩

def isMessage (γ : RaftNames) (m : Msg) : IProp GF :=
  match m.ty with
  | .vote =>
      -- the candidate's campaign record, whose last entry the request reports
      -- (2026-10-03)
      iprop(∃ Fc, isCamp γ m.src m.term Fc ∗
        ⌜plogLast base0 Fc = entryID.mk m.logterm m.index⌝ ∗
        -- (2026-10-14, stage B5) the campaign's dynamic facts
        dynOn γ (campDyn γ m.src m.term Fc))
  | .voteResp =>
      if m.reject then iprop(True)
      else isVote γ m.src m.term m.dst
  | .app =>
      iprop(⌜AppPayloadOk m⌝ ∗
      isLeader γ m.src m.term ∗
      -- the leader's log `l` has `(logterm, index)` and the entries after; its full
      -- log agrees with a committed log at `Commit`
      (∃ bL l fp, leadPrefix γ m.src m.term bL l ∗
         ⌜plogTermAt bL l m.index = some m.logterm ∧
           m.entries <+: plogFrom bL l (m.index + W64 1)⌝ ∗
         lpfull γ m.src m.term bL l fp ∗
         commitIn γ (fp ++ l) m.commit m.term ∗
         -- the leader's committed prefix up to `Commit` (2026-10-05)
         isCommitted γ ((fp ++ l).take (uint.Z m.commit).toNat) ∗
         -- (2026-10-14, stage B5) I1 of the leader's log at `Commit` (`RInv`'s, with
         -- `AppCommitEq`): what the receiver's I1 needs (`AppKnow`)
         dynOn γ iprop(⌜ConfI1 (fp ++ l) (uint.Z m.commit).toNat⌝)) ∗
      ⌜m.src ≠ W64 0⌝)
  | .appResp =>
      -- an acceptance: the acknowledgement, and (2026-10-16, stage R8a, D11) its index within
      -- the term's leader's log, for the leader's `MaybeUpdate` (`ownRaftGhost_ackIn_le`).
      -- (2026-10-19, D21 M3) A rejection, in the no-snapshot mode (2026-12-28; until then in every
      -- cluster with a bootstrap log, false of a joiner's): of an index past the bootstrap log, with a hint in `[1, index]` (`ownLogGhost_reject_ok`), for the leader's
      -- `MaybeDecrTo` to keep `Next ≥ 2` in the no-snapshot mode
      -- (2026-11-30, #66 tier 2, T2: F1) and the trivial acknowledgement `(term, 0)`, entered
      -- (`ackFrag`): the rejecting node's restart term is at least the rejection's
      if m.reject then iprop(⌜γ.reNoSnap = true → (γ.reBoot.length : Int) < uint.Z m.index ∧
        1 ≤ uint.Z m.rejecthint ∧ uint.Z m.rejecthint ≤ uint.Z m.index⌝ ∗
        ackFrag γ m.src m.term (W64 0))
      else iprop(isAcked γ m.src m.term m.index ∗ ackIn γ m.term m.index)
  | .heartbeat =>
      iprop(isLeader γ m.src m.term ∗
      (∃ Fl, leadFull γ m.term Fl ∗ commitIn γ Fl m.commit m.term ∗
         isCommitted γ (Fl.take (uint.Z m.commit).toNat)) ∗
      -- `Commit ≤ pr.Match`, which the receiver acknowledged
      (∃ i, ⌜uint.Z m.commit ≤ uint.Z i⌝ ∗ isAcked γ m.dst m.term i) ∗
      ⌜m.src ≠ W64 0⌝ ∗
      -- (2026-10-12) a read-index position: the leader's registry up to it
      (⌜m.ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
         ⌜m.ctx = u64Le q ∧ uint.nat q ≤ recs.length⌝ ∗ rqLb γ m.src m.term recs ∗
         [∗list] r ∈ recs, rqRecOk γ m.term r))
  | .snap =>
      -- the leader's, of a committed prefix ending in a real entry
      iprop(isLeader γ m.src m.term ∗
      isSnapMeta γ m.logterm m.index ∗
      -- the leader's log has the snapshot's last entry
      (∃ bL l fp, leadPrefix γ m.src m.term bL l ∗
         ⌜plogTermAt bL l m.index = some m.logterm⌝ ∗
         lpfull γ m.src m.term bL l fp ∗
         commitIn γ (fp ++ l) m.index m.term ∗
         -- the committed prefix the snapshot covers (2026-10-05)
         isCommitted γ ((fp ++ l).take (uint.Z m.index).toNat)) ∗
      ⌜m.src ≠ W64 0⌝ ∗
      -- (D19p, 2026-10-18) to another node, both ids within the tracked bound (`reTracked`):
      -- a leader sends a snapshot only to a peer its tracker holds (`maybeSendSnapshot`)
      ⌜m.dst ≠ m.src ∧ ∀ T, γ.reTracked = some T → m.src ∈ T ∧ m.dst ∈ T⌝ ∗
      -- (restart S7.3, 2026-11-14) in the dynamic mode, to a voter or learner of a committed
      -- log's configuration (`snapDstOk`)
      snapDstOk γ m.dst)
  | .propose =>
      -- a proposal (2026-10-10): a local one (term `0`), a non-empty batch short enough
      -- for `appendEntry`, each entry with its data (`entData`: a normal entry's proposed,
      -- its update deposited before it left the proposing node; since 2026-10-13 also
      -- conf-change entries, whose bytes decode -- until then normal entries only);
      -- (2026-11-12, trace-check's G3 (a)) at a traced cluster no conf entry (`TrNoConf`: a traced
      -- node proposes no conf change, nor leaves a joint configuration automatically), which the
      -- leader that appends it records (`ev2Rec`)
      iprop(⌜m.term = W64 0 ∧ m.entries ≠ [] ∧
          (m.entries.length : Int) < 2 ^ 61 ∧ ∀ e ∈ m.entries, TrNoConf γ e⌝ ∗
        [∗list] e ∈ m.entries, propData γ e)
  -- (2026-10-12) read-index: a heartbeat response's position, acknowledged; a request's
  -- context, created; a response's read index, at least its context's log
  | .heartbeatResp =>
      iprop(⌜m.ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
        ⌜m.ctx = u64Le q ∧ HbAckOk m.src (uint.nat q) recs⌝ ∗ rqLb γ m.dst m.term recs)
  | .readIndex =>
      iprop(∃ e c Lc, ⌜m.entries = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc)
  | .readIndexResp =>
      iprop(∃ e c, ⌜m.entries = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readOk γ c m.index)
  | _ => iprop(True)

instance isMessage_persistent (γ : RaftNames) (m : Msg) :
    Persistent (isMessage (GF := GF) γ m) := by
  unfold isMessage; split <;> (try split) <;> infer_instance

/-- (2026-12-01, #66 T2 phase 4b) **A received message's facts**: legitimately sent (`isMessage`) and
F3 (`msgF3`, which the sender's `Ready` gives, `isRaftMsg`). What the refinement takes of each message
a step consumes (`ownRaftGhost_stepC`, `ownRaftGhostR_stepR`). -/
def recvMsg (γ : RaftNames) (m : Msg) : IProp GF :=
  iprop(isMessage γ m ∗ msgF3 γ m)

instance recvMsg_persistent (γ : RaftNames) (m : Msg) :
    Persistent (recvMsg (GF := GF) γ m) := by
  unfold recvMsg; infer_instance

/-- (T2 phase 4b) A message neither an append request nor a snapshot: `isMessage` is all. -/
theorem recvMsg_of_ne (γ : RaftNames) (m : Msg) (h : m.ty ≠ .app ∧ m.ty ≠ .snap) :
    isMessage (GF := GF) γ m ⊢ recvMsg γ m := by
  iintro #H
  unfold recvMsg
  iframe H
  iapply msgF3_of_ne γ m h

/-- (T2 phase 4b) The received messages' `isMessage`s. -/
theorem recvMsgs_isMessage (γ : RaftNames) (l : List Msg) :
    ([∗list] m ∈ l, recvMsg (GF := GF) γ m) ⊢ [∗list] m ∈ l, isMessage γ m :=
  BigSepL.bigSepL_mono (fun _ => by unfold recvMsg; exact sep_elim_left)

/-- (T2 phase 4b) The received message of a one-message rule, with its F3. -/
theorem recvMsg_one (γ : RaftNames) (m : Msg) :
    ⊢ ([∗list] x ∈ [m], recvMsg (GF := GF) γ x) -∗ recvMsg γ m := by
  iintro H
  iapply (BigSepL.bigSepL_singleton (Φ := fun _ x => recvMsg (GF := GF) γ x)).1 $$ H

/-! ### Certified messages (D22 S-b′3, 2026-10-20)

A `snap` message's snapshot carries the application's configuration certificate
(`raftSnapCert`, `Ghost.lean`) **on the network**: `isMessageC γ m` is `isMessage γ m` and, for a
`snap`, the certificate of its snapshot (`msgCert`). The protocol's own outbox (`ownRaftGhost`)
keeps `isMessage` -- a step derivation (`StepC`'s `trans`, `drain`) cannot be given a certificate
for every message it sends on the way -- and the certificate is attached where a message leaves
raft (`isRaftMsg`, a `Ready`'s messages: the storage's registry, `storCertOk`), and read where a
`MsgSnap` enters it (`raft.Step`).

(2026-11-10, trace-check Q8 stage 1 slice 10) **In a traced cluster, a message's numbers** (`MsgTrOk`:
of a traced type, `Msg.NumsBelow traceNumBound`, what a receive line's `TraceEv.Ok` reads of the
message, amendment A1's carrier): a conjunct of `isMessageC`, attached where the message leaves raft
like the certificate, for the same reason (a step derivation cannot be given the numbers of every
message it sends on the way, nor can the protocol, which bounds no term: a node's term is bounded by
its `RawNode`'s budget, `InvNodeChan.lean`); the node's outbox carries them meanwhile (`OutTr`,
`ghostRest`, `StepGhostMode.lean`), which a traced `raft.Step` keeps from its send lines. `True`
untraced (`RaftNames.reTrace = none`). -/

/-- (Q8 stage 1 slice 10) **A message's numbers, in a traced cluster** (see above). -/
def MsgTrOk (γ : RaftNames) (m : Msg) : Prop :=
  γ.reTrace.isSome → m.TrOk

/-- Nothing to carry in an untraced cluster. -/
theorem MsgTrOk.of_none {γ : RaftNames} (h : γ.reTrace = none) (m : Msg) : MsgTrOk γ m := by
  intro h'; rw [h] at h'; cases h'

/-- Nothing to carry for an untraced type. -/
theorem MsgTrOk.of_untraced (γ : RaftNames) {m : Msg} (h : m.ty.traced = false) : MsgTrOk γ m :=
  fun _ => Msg.trOk_of_untraced h

/-- The certificate a message carries: none but a `snap`'s. -/
def msgCert (γ : RaftNames) (m : Msg) : IProp GF :=
  iprop(⌜m.ty ≠ .snap⌝ ∨ raftSnapCert γ (msgSnapTrip m))

instance msgCert_persistent (γ : RaftNames) (m : Msg) : Persistent (msgCert (GF := GF) γ m) := by
  unfold msgCert; infer_instance

instance msgCert_timeless (γ : RaftNames) (m : Msg) : Timeless (msgCert (GF := GF) γ m) := by
  unfold msgCert; infer_instance

/-- A certified message: the protocol's facts and, for a `snap`, its certificate; (Q8 stage 1 slice
10) in a traced cluster, its numbers (`MsgTrOk`). -/
def isMessageC (γ : RaftNames) (m : Msg) : IProp GF :=
  iprop(isMessage γ m ∗ msgCert γ m ∗ ⌜MsgTrOk γ m⌝)

instance isMessageC_persistent (γ : RaftNames) (m : Msg) :
    Persistent (isMessageC (GF := GF) γ m) := by
  unfold isMessageC; infer_instance

theorem isMessageC_isMessage (γ : RaftNames) (m : Msg) :
    isMessageC (GF := GF) γ m ⊢ isMessage γ m := by
  unfold isMessageC; iintro ⟨#H, -⟩; iexact H

/-- (Q8 stage 1 slice 10) A certified message's numbers, in a traced cluster. -/
theorem isMessageC_trOk (γ : RaftNames) (m : Msg) :
    isMessageC (GF := GF) γ m ⊢ ⌜MsgTrOk γ m⌝ := by
  unfold isMessageC; iintro ⟨-, -, %H⟩; ipureintro; exact H

theorem msgCert_of_ne (γ : RaftNames) (m : Msg) (h : m.ty ≠ .snap) :
    ⊢ msgCert (GF := GF) γ m := by
  unfold msgCert; ileft; ipureintro; exact h

/-- A `snap`'s certificate. -/
theorem isMessageC_snap_cert (γ : RaftNames) (m : Msg) (h : m.ty = .snap) :
    isMessageC (GF := GF) γ m ⊢ raftSnapCert γ (msgSnapTrip m) := by
  unfold isMessageC msgCert
  iintro ⟨-, (%Hn | #Hc), -⟩
  · exact absurd h Hn
  · iexact Hc

/-- (Q8 stage 1 slice 10: with the message's numbers in a traced cluster, `MsgTrOk`.) -/
theorem isMessageC_intro (γ : RaftNames) (m : Msg) (Htr : MsgTrOk γ m) :
    ⊢ isMessage (GF := GF) γ m -∗ msgCert γ m -∗ isMessageC γ m := by
  unfold isMessageC; iintro #H #Hc; iframe H Hc; ipureintro; exact Htr

/-- An accepting `MsgAppResp` acknowledges an index within the leader's log (stage R8a, D11). -/
theorem isMessage_appResp_ackIn (γ : RaftNames) (m : Msg) :
    m.ty = .appResp → m.reject = false →
    ⊢ isMessage (GF := GF) γ m -∗ ackIn γ m.term m.index := by
  intro Hty Hrej
  unfold isMessage; rw [Hty]; simp only [Hrej, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨-, #H⟩; iexact H

/-- (2026-10-19, D21 M3) A rejecting `MsgAppResp`, in the no-snapshot mode,
rejects an index past it, with a hint in `[1, index]`. -/
theorem isMessage_appResp_rej_inv (γ : RaftNames) (m : Msg) :
    m.ty = .appResp → m.reject = true →
    ⊢ isMessage (GF := GF) γ m -∗
      ⌜γ.reNoSnap = true → (γ.reBoot.length : Int) < uint.Z m.index ∧ 1 ≤ uint.Z m.rejecthint ∧
        uint.Z m.rejecthint ≤ uint.Z m.index⌝ := by
  intro Hty Hrej
  unfold isMessage; rw [Hty]; simp only [Hrej, ↓reduceIte]
  iintro ⟨H, -⟩; iexact H

/-- (2026-11-30, #66 tier 2, T2: F1) A rejecting `MsgAppResp` carries its sender's trivial
acknowledgement of the message's term, entered. -/
theorem isMessage_appResp_rej_ack (γ : RaftNames) (m : Msg) :
    m.ty = .appResp → m.reject = true →
    ⊢ isMessage (GF := GF) γ m -∗ ackFrag γ m.src m.term (W64 0) := by
  intro Hty Hrej
  unfold isMessage; rw [Hty]; simp only [Hrej, ↓reduceIte]
  iintro ⟨-, H⟩; iexact H

/-- The message types that carry nothing. -/
def MsgFree (ty : MsgType) : Bool :=
  match ty with
  | .preVote | .preVoteResp => true
  | _ => false

theorem isMessage_free (γ : RaftNames) (m : Msg) :
    MsgFree m.ty = true → ⊢ isMessage (GF := GF) γ m := by
  intro Hty
  unfold isMessage
  cases h : m.ty <;> simp only [h, MsgFree] at Hty ⊢ <;>
    first | exact absurd Hty (by decide) | exact true_intro

/-- A *rejecting* `voteResp` is free too: it reports no vote. -/
theorem isMessage_reject (γ : RaftNames) (src dst term : w64) :
    ⊢ isMessage (GF := GF) γ (Msg.plain .voteResp src dst term true) := by
  unfold isMessage Msg.plain; exact true_intro

/-- A granting `voteResp` carries the vote it reports, and nothing else. -/
theorem isMessage_grant (γ : RaftNames) (src dst term : w64) :
    isVote (GF := GF) γ src term dst ⊢ isMessage γ (Msg.plain .voteResp src dst term false) := by
  unfold isMessage Msg.plain; exact .rfl

theorem isMessage_grant_inv (γ : RaftNames) (m : Msg) :
    m.ty = .voteResp →
    m.reject = false →
    ⊢ isMessage (GF := GF) γ m -∗ isVote γ m.src m.term m.dst := by
  intro Hty Hrej
  unfold isMessage; rw [Hty]; simp only [Hrej, Bool.false_eq_true, ↓reduceIte]
  iintro H; iexact H

/-! ### A node's protocol state -/

def VoteHistOk (voted : GMap w64 w64) (s : PState) : Prop :=
  (∀ t, (voted !! t).isSome → uint.Z t ≤ uint.Z s.term) ∧
  voted !! s.term = (if s.vote = W64 0 then none else some s.vote)

/-- `pbecomeFollower` keeps the vote only when the term does not move. -/
theorem pbecomeFollower_vote_ne (s : PState) (term lead : w64) :
    term ≠ s.term → (pbecomeFollower s term lead).vote = W64 0 := by
  intro Hne; simp [pbecomeFollower, Hne]

theorem pbecomeFollower_vote_same (s : PState) (lead : w64) :
    (pbecomeFollower s s.term lead).vote = s.vote := by
  simp [pbecomeFollower]

/-- A term the node has not reached yet is free to vote in. -/
theorem vote_hist_fresh (voted : GMap w64 w64) (s : PState) (t : w64) :
    VoteHistOk voted s →
    uint.Z s.term < uint.Z t →
    voted !! t = none := by
  intro H Hlt
  cases h : voted !! t with
  | none => rfl
  | some c =>
    have := H.1 t (by simp [h])
    omega

/-- `VoteHistOk` reads only `term` and `vote`. -/
theorem VoteHistOk_eq (voted : GMap w64 w64) (s1 s2 : PState) :
    VoteHistOk voted s1 →
    s2.term = s1.term →
    s2.vote = s1.vote →
    VoteHistOk voted s2 := by
  intro H Ht Hv; unfold VoteHistOk at *; rw [Ht, Hv]; exact H

def leaderWit (γ : RaftNames) (id : w64) (s : PState) : IProp GF :=
  match s.role with
  | .leader => isLeader γ id s.term
  | _ => iprop(True)

instance leaderWit_persistent (γ : RaftNames) (id : w64) (s : PState) :
    Persistent (leaderWit (GF := GF) γ id s) := by
  unfold leaderWit; split <;> infer_instance

/-- The terms a node has allocated a term log for: ones it has left behind, or the
current one if it is leader in it. -/
/- What a node's term map holds: `isTermLog`'s triple. -/
abbrev TermRec := (GName × entryID) × List EntryM

def TermsOk (terms : GMap w64 TermRec) (s : PState) : Prop :=
  ∀ t, (terms !! t).isSome →
    uint.Z t < uint.Z s.term ∨
    (t = s.term ∧ s.role ≠ .candidate)

/-- A leader owns the term log of its term, whose recorded base and initial log are the
leader's base and a prefix of its log, and holds a fragment of it for every entry it has
created since (`leadFrags`). -/
def leadLogOwn (_γ : RaftNames) (s : PState) (terms : GMap w64 TermRec) : IProp GF :=
  match s.role with
  | .leader =>
      iprop(∃ γt, ∃ (M : GMap w64 (EntryM × w64)), ∃ l0,
        ⌜terms !! s.term = some ((γt, s.base), l0)⌝ ∗
        ghostMapAuth γt 1 M ∗
        ([∗map] i ↦ e ∈ M, i ↪[γt]□ e) ∗
        -- nothing in the term log is past the leader's last index: what makes
        -- `Step.propose`'s new indices fresh
        ⌜∀ i, (M !! i).isSome → uint.Z i ≤ plogLastIndexZ s.base s.log⌝ ∗
        ⌜l0 <+: s.log⌝ ∗
        leadFrags γt l0 s.log)
  | _ => iprop(True)

/-- A leader's `Match` values are backed by acknowledgements. (2026-10-31, durability R3: but
its own, set at the win to its last index, which is a pending acknowledgement: there every term
of its full log `fp ++ log` is below its term, so `step_commit` never counts it. 2026-11-01,
stage II(a): the exempt index is within the log and every term at or below it is below the term
-- an index past the log's end made the arm vacuous, and `step_commit` needs the prefix.) -/
def matchedOk (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM) : IProp GF :=
  match s.role with
  | .leader => iprop([∗map] v ↦ i ∈ s.matched, isAcked γ v s.term i ∨
      ⌜v = id ∧ uint.Z i ≤ plogLastIndexZ base0 (fp ++ s.log) ∧
        ∀ j x, uint.Z j ≤ uint.Z i → plogTermAt base0 (fp ++ s.log) j = some x →
          uint.Z x < uint.Z s.term⌝)
  | _ => iprop(True)

instance matchedOk_persistent (γ : RaftNames) (id : w64) (s : PState) (fp : List EntryM) :
    Persistent (matchedOk (GF := GF) γ id s fp) := by
  unfold matchedOk; split <;> infer_instance
/-- The log's shape: well-formed (in range), and `base ≤ commit ≤ lastIndex()`. -/
def LogOk (s : PState) : Prop :=
  PlogWfR s.base s.log ∧
  uint.Z s.base.index' ≤ uint.Z s.commit ∧
  uint.Z s.commit ≤ plogLastIndexZ s.base s.log

/-- A node acknowledges only at its own term. -/
def AcksTerm (s : PState) (acks : GMap (w64 × w64) Unit) : Prop :=
  ∀ k, (acks !! k).isSome → uint.Z k.1 ≤ uint.Z s.term

/-- An acknowledgement of the current term above the commit index is justified by the
log (`ackAgree`). Only of a non-leader: a leader's log does not shrink, and it leaves its
term only for a higher one. -/
def ackOk (γ : RaftNames) (s : PState) (k : w64 × w64) : IProp GF :=
  iprop(∀ (_ : k.1 = s.term ∧ uint.Z s.commit < uint.Z k.2),
    ackAgree γ s.base s.log k.1 k.2)

instance ackOk_persistent (γ : RaftNames) (s : PState) (k : w64 × w64) :
    Persistent (ackOk (GF := GF) γ s k) := by
  unfold ackOk; infer_instance
def acksOk (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit) : IProp GF :=
  match s.role with
  | .leader => iprop(True)
  | _ => iprop([∗map] k ↦ _u ∈ acks, ackOk γ s k)

instance acksOk_persistent (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit) :
    Persistent (acksOk (GF := GF) γ s acks) := by
  unfold acksOk; split <;> infer_instance
/-! ### The history invariants (2026-10-03, bound reworked 2026-10-05)

`bnd s kl`: the terms whose leaders a node's histories (`hist`) may mention -- those
below its term, and its term itself once the node knows that term's leader,
`kl = some ldr` (or is it). `kl` is ghost (`ownRaftGhost` quantifies it): it is set
when a message of the leader of the term arrives or the node wins, kept within the term
-- also when the node forgets its leader (`Step.abandon`, pre-vote) -- and reset on a new
term. So `bnd` never decreases. `klOk` says that the known leader won, and, while the
node has not voted in the term, without its vote: a first vote cast after learning the
leader then records that it did not count in the election (`voteJust`). -/
def bnd (s : PState) (kl : Option w64) : Int :=
  match kl with
  | some _ => uint.Z s.term + 1
  | none => uint.Z s.term

def klOk (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) : IProp GF :=
  match kl with
  | none => iprop(⌜s.role ≠ .leader⌝)
  | some ldr => iprop((∃ q, isWin γ ldr s.term q ∗ ⌜s.vote = W64 0 → id ∉ q⌝) ∗
                ⌜s.role = .leader → ldr = id⌝)

instance klOk_persistent (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) :
    Persistent (klOk (GF := GF) γ id s kl) := by
  unfold klOk; split <;> infer_instance
/-- No term in a node's full log is above its own; a candidate has none of its own term
either. -/
def TermsLe (s : PState) (F : List EntryM) : Prop :=
  ∀ (j x : w64), plogTermAt base0 F j = some x →
    uint.Z x ≤ uint.Z s.term ∧
    (s.role = .candidate → uint.Z x < uint.Z s.term)

/-- A candidate's full log is its campaign record; a leader's extends it, by at least the
leader's entry, and ends in an entry of its term. (2026-10-31, durability stage I-1: a
candidate's record is in the node's virtual campaign map `camps`, possibly pending; a leader's
campaign is entered -- it won with votes whose justification holds its fragment -- and is the
fragment, as before. 2026-11-01, stage II(a): a candidate's record is at its commit index, which does
not move within its candidacy: what the dynamic win reads its configuration at.) -/
def campOwn (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (s : PState)
    (F : List EntryM) : IProp GF :=
  match s.role with
  | .candidate => iprop(⌜camps !! s.term = some (F, s.commit)⌝)
  | .leader => iprop(∃ F0, isCamp γ id s.term F0 ∗
       ⌜F0 <+: F ∧ plogLastIndexZ base0 F0 < plogLastIndexZ base0 F ∧
         (plogLast base0 F).term' = s.term⌝)
  | .follower => iprop(True)

instance campOwn_persistent (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64))
    (s : PState) (F : List EntryM) : Persistent (campOwn (GF := GF) γ id camps s F) := by
  unfold campOwn; split <;> infer_instance

/-- (2026-11-30, #66 tier 2, T1) **Node `id`'s win mark of `T`**: `T`'s key in its winning-quorum map
(`reWins`, which `id`'s win of `T` sets, `isWinCore`) holding the quorum `{0}`, which no win can have:
the id `0` has no vote history (`RaftNames.reVotes_zero`). Minted at the vacancy for a node whose
campaign of its durable term was never sent (#67's term-first order: the hard state written, the
campaign's batch not), so that it never wins that term (`winMark_leader`). -/
def winMark (γ : RaftNames) (id T : w64) : IProp GF :=
  iprop(∃ γw : GName, ⌜γ.reWins !! id = some γw⌝ ∗ T ↪[γw]□ ({[W64 0]} : GSet w64))

instance winMark_persistent (γ : RaftNames) (id T : w64) : Persistent (winMark (GF := GF) γ id T) := by
  unfold winMark; infer_instance

/-- A win mark excludes `id`'s win of `T`. -/
theorem winMark_leader (γ : RaftNames) (id T : w64) :
    ⊢ winMark (GF := GF) γ id T -∗ isLeader γ id T -∗ False := by
  iintro #Hm #Hl
  iunfold winMark at Hm
  icases Hm with ⟨%γw, %Hn, #Hm⟩
  iunfold isLeader at Hl
  icases Hl with ⟨%q, #Hw⟩
  icases isWin_core γ id T q $$ Hw with ⟨%c, #Hc⟩
  iunfold isWinCore at Hc
  icases Hc with ⟨%γw', %F0, %k, %M, %Hp, -, #Hq, #Hv, -⟩
  rw [Hn] at Hp
  obtain ⟨Hγ, -⟩ := Hp
  cases Hγ
  icases ghostMapElem_agree $$ Hm Hq with %Hqq
  subst Hqq
  ihave #Hv0 := BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v T id)
    ((GMap.elem_of_gset _ _).mp (GMap.elem_of_singleton_2 (W64 0))) $$ Hv
  iunfold isVote at Hv0
  icases Hv0 with ⟨%γv, %Hγv, -⟩
  rw [γ.reVotes_zero] at Hγv; cases Hγv

/-- (keepfix (c) law 3, 2026-12-10) **`id`'s campaign of `T` misses an entry committed before `T`**:
its campaign log `F0` (with records) lacks the term `t < T` that a commit quorum of `t` acknowledged at
`n` (`cq`). Leader completeness (`lc_core`) puts that entry in the campaign log of any leader of `T`,
so `id` never leads `T` (`noLead_leader`, `Protocol/LeaderCompleteness.lean`). What raft's boot law
(`raftBootFix.law`, case (B) without a term raise) leaves at the member's term: its log replaced by the
committed prefix, which its earlier campaign log of the term disagrees with. -/
def lcMiss (γ : RaftNames) (id T : w64) : IProp GF :=
  iprop(∃ (t n : w64) (G F0 : List EntryM), ⌜uint.Z t < uint.Z T ∧ plogTermAt base0 F0 n ≠ some t⌝ ∗
    cq γ t n G ∗ isCamp γ id T F0 ∗ logRecs γ base0 F0)

instance lcMiss_persistent (γ : RaftNames) (id T : w64) : Persistent (lcMiss (GF := GF) γ id T) := by
  unfold lcMiss; infer_instance

/-- (2026-11-30, #66 tier 2, T1) **Node `id` does not lead `T`, for good**: another node does
(`isLeader_unique`), or `T` is the bootstrap log's term, which no node leads
(`isLeader_boot_false`). What the campaign link and the campaign map's closure fall back to where
`id`'s record of `T` is not a prefix of its log, or not set: a node restarted at a term raised to its
log's last entry's, which it never campaigned in (`durPers_cutLag`); or `id`'s win mark of `T`
(`winMark`: a node whose campaign of its durable term was never sent); (keepfix (c) law 3, 2026-12-10)
or `id`'s campaign of `T` misses an entry committed before it (`lcMiss`: refuted by leader
completeness, so `noLead_leader` opens the vote table). -/
def noLead (γ : RaftNames) (id T : w64) : IProp GF :=
  iprop(((∃ L, isLeader γ L T ∗ ⌜L ≠ id⌝) ∨ lcMiss γ id T) ∨ ⌜γ.reBoot ≠ [] ∧ T = W64 1⌝ ∨
    winMark γ id T)

instance noLead_persistent (γ : RaftNames) (id T : w64) : Persistent (noLead (GF := GF) γ id T) := by
  unfold noLead; infer_instance

-- (keepfix (c) law 3, 2026-12-10) `noLead_leader` moved to `Protocol/LeaderCompleteness.lean`: its
-- `lcMiss` arm needs `lc_core` and the vote table.

/-- Another node leading `T`. -/
theorem noLead_other (γ : RaftNames) (id L T : w64) :
    L ≠ id → isLeader (GF := GF) γ L T ⊢ noLead γ id T := by
  intro Hne
  iintro #Hl
  unfold noLead
  ileft; ileft; iexists L; iframe Hl; ipureintro; exact Hne

/-- `id`'s campaign of `T` missing an earlier committed entry. -/
theorem noLead_lcMiss (γ : RaftNames) (id T : w64) :
    lcMiss (GF := GF) γ id T ⊢ noLead γ id T := by
  iintro #H
  unfold noLead
  ileft; iright; iexact H

/-- (2026-11-30, #66 tier 2, T1) **The campaign map's closure at a durable state**: its term's key
set (a record, or closed), the initial state's term `0` excepted; or the node does not lead the
term (`noLead`: a node restarted at a term raised to its log's last, which it never campaigned in). -/
def campSet (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (T : w64) : IProp GF :=
  iprop(⌜uint.Z T = 0 ∨ (camps !! T).isSome⌝ ∨ noLead γ id T)

instance campSet_persistent (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64))
    (T : w64) : Persistent (campSet (GF := GF) γ id camps T) := by
  unfold campSet; infer_instance

theorem campSet_intro (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (T : w64) :
    (uint.Z T = 0 ∨ (camps !! T).isSome) → ⊢ campSet (GF := GF) γ id camps T := by
  intro H
  unfold campSet
  ileft; ipureintro; exact H

/-- A closure at a set key, or at the same term, moves to maps with that key. -/
theorem campSet_mono (γ : RaftNames) (id : w64) (c1 c2 : GMap w64 (List EntryM × w64)) (T : w64) :
    ((c1 !! T).isSome → (c2 !! T).isSome) →
    campSet (GF := GF) γ id c1 T ⊢ campSet γ id c2 T := by
  intro H
  unfold campSet
  iintro (%h | #h)
  · ileft; ipureintro; rcases h with h | h
    · exact .inl h
    · exact .inr (H h)
  · iright; iexact h

/-- (2026-11-24, the leader-completeness law: `notes/etcd-dist-d6.md`, T4 round 4) **The campaign
link**: node `id`'s campaign record of term `T` in `camps`, if any, is a prefix of its full log
`F`, unless another node leads `T` (whose messages may have cut `F` since: a candidate that lost
`T`). A node's full log changes within its term only by its own leader appends (which extend it)
or by a message of the term's leader. -/
def campLink (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (T : w64)
    (F : List EntryM) : IProp GF :=
  iprop(⌜∀ F0 k, camps !! T = some (F0, k) → F0 <+: F⌝ ∨ noLead γ id T)

instance campLink_persistent (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64))
    (T : w64) (F : List EntryM) : Persistent (campLink (GF := GF) γ id camps T F) := by
  unfold campLink; infer_instance

/-- No record at `T`: the link holds of any log. -/
theorem campLink_none (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (T : w64)
    (F : List EntryM) : camps !! T = none → ⊢ campLink (GF := GF) γ id camps T F := by
  intro H
  unfold campLink
  ileft; ipureintro; intro F0 k Hk; rw [H] at Hk; cases Hk

/-- The link of a log holds of its extensions. -/
theorem campLink_prefix (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (T : w64)
    (F F' : List EntryM) : F <+: F' → campLink (GF := GF) γ id camps T F ⊢ campLink γ id camps T F' := by
  intro Hp
  unfold campLink
  iintro (%H | H)
  · ileft; ipureintro; intro F0 k Hk; exact (H F0 k Hk).trans Hp
  · iright; iexact H

/-- Another node leading `T`: the link holds of any log. -/
theorem campLink_leader (γ : RaftNames) (id L : w64) (camps : GMap w64 (List EntryM × w64)) (T : w64)
    (F : List EntryM) : L ≠ id → isLeader (GF := GF) γ L T ⊢ campLink γ id camps T F := by
  intro Hne
  unfold campLink
  iintro #Hl
  iright; iapply noLead_other γ id L T Hne $$ Hl

/-- A candidate's record is its full log. -/
theorem campLink_cand (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (s : PState)
    (F : List EntryM) : s.role = .candidate →
    campOwn (GF := GF) γ id camps s F ⊢ campLink γ id camps s.term F := by
  intro Hr
  unfold campOwn campLink
  rw [Hr]
  iintro %H
  ileft; ipureintro; intro F0 k Hk
  rw [H] at Hk; cases Hk; exact List.prefix_refl _

/-- (2026-11-24, the campaign map's closure) Closing a key keeps the link: the closing value's log
is empty. -/
theorem campLink_close (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (T : w64)
    (F : List EntryM) : campLink (GF := GF) γ id camps T F ⊢ campLink γ id (<[T := campNone]> camps) T F := by
  unfold campLink
  iintro (%H | #H)
  · ileft; ipureintro; intro F0 k Hk
    rw [GMap.lookup_insert_eq] at Hk
    unfold campNone at Hk
    simp only [Option.some.injEq, Prod.mk.injEq] at Hk
    rw [← Hk.1]; exact List.nil_prefix
  · iright; iexact H

/-- (2026-11-24) Closing the key of the node's term, which has no record, keeps `campOwn`: the node
is no candidate (a candidate has its term's record). -/
theorem campOwn_close (γ : RaftNames) (id : w64) (camps : GMap w64 (List EntryM × w64)) (s : PState)
    (F : List EntryM) : camps !! s.term = none →
    campOwn (GF := GF) γ id camps s F ⊢ campOwn γ id (<[s.term := campNone]> camps) s F := by
  intro Hn
  unfold campOwn
  cases hr : s.role with
  | candidate => iintro %H; rw [Hn] at H; cases H
  | leader => exact .rfl
  | follower => exact .rfl
/-- Node `v`'s `k`-th vote-time log: it voted in `T` with full log `F`, knowing the leader
of `T` iff `d` (so its histories then are bounded by `vbnd T d`). -/
def vbnd (T : w64) (d : Bool) : Int := uint.Z T + (if d then 1 else 0)

def isVlog (γ : RaftNames) (v : w64) (k : Nat) (T : w64) (d : Bool)
    (F : List EntryM) : IProp GF :=
  iprop(∃ γl, ⌜γ.reVlogs !! v = some γl⌝ ∗
    k ↪[γl]□ (((T, d), F) : (w64 × Bool) × List EntryM))

instance isVlog_persistent (γ : RaftNames) (v : w64) (k : Nat) (T : w64) (d : Bool)
    (F : List EntryM) : Persistent (isVlog (GF := GF) γ v k T d F) := by
  unfold isVlog; infer_instance
instance isVlog_timeless (γ : RaftNames) (v : w64) (k : Nat) (T : w64) (d : Bool)
    (F : List EntryM) : Timeless (isVlog (GF := GF) γ v k T d F) := by
  unfold isVlog; infer_instance

/-- A vote-time log has the history of every acknowledgement of an earlier term (all of
them were made before the vote: a node acknowledges only at its own term). -/
def vlogsOk (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit)
    (vlogs : GMap Nat ((w64 × Bool) × List EntryM)) : IProp GF :=
  iprop([∗map] x ∈ vlogs, ⌜uint.Z x.1.1 ≤ uint.Z s.term⌝ ∗
    [∗map] k ↦ _u ∈ acks, ∀ (_ : uint.Z k.1 < uint.Z x.1.1),
      hist γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2))

instance vlogsOk_persistent (γ : RaftNames) (s : PState) (acks : GMap (w64 × w64) Unit)
    (vlogs : GMap Nat ((w64 × Bool) × List EntryM)) :
    Persistent (vlogsOk (GF := GF) γ s acks vlogs) := by
  unfold vlogsOk; infer_instance

def histsOk (γ : RaftNames) (s : PState) (kl : Option w64) (F : List EntryM)
    (acks : GMap (w64 × w64) Unit) : IProp GF :=
  iprop([∗map] k ↦ _u ∈ acks, hist γ F k.1 k.2 (bnd s kl))

instance histsOk_persistent (γ : RaftNames) (s : PState) (kl : Option w64)
    (F : List EntryM) (acks : GMap (w64 × w64) Unit) :
    Persistent (histsOk (GF := GF) γ s kl F acks) := by
  unfold histsOk; infer_instance

/-- What a vote of `v` for `c` in `T` records: `v`'s full log `Fv` then (`isVlog`), with
records, and that `c`'s campaign log was at least as up to date (`Step.grantVote`'s
premise); and, if `v` then knew the leader of `T` (`d`), that `v` is not in that leader's
winning quorum (2026-10-05). -/
/- `v`'s vote in `T`, with `d` and full log `F`, is the last event of a prefix of its
history, and `F` has the history (`hist`) of every acknowledgement of an earlier term
before it (2026-10-05). With `ackEv` this replaces the voter's own ghost maps in Leader
Completeness (`ev_pair`): an acknowledgement of an earlier term than the vote's is
before it in the history, which is in term order. -/
def voteEv (γ : RaftNames) (v T : w64) (d : Bool) (F : List EntryM) : IProp GF :=
  iprop(∃ γe L0, ⌜γ.reEvs !! v = some γe⌝ ∗ monoListLbOwn γe (L0 ++ [Aev.vote T d F]) ∗
    -- (2026-11-24, the leader-completeness law) in term order
    ⌜EvSorted (L0 ++ [Aev.vote T d F])⌝ ∗
    ∀ (t i : w64), ∀ (_ : Aev.ack t i ∈ L0 ∧ uint.Z t < uint.Z T), hist γ F t i (vbnd T d))

instance voteEv_persistent (γ : RaftNames) (v T : w64) (d : Bool)
    (F : List EntryM) : Persistent (voteEv (GF := GF) γ v T d F) := by
  unfold voteEv; infer_instance

/-- (Lean addition: Rocq's instance search unfolds `vote_ev` for `vote_just_timeless`.) -/
instance voteEv_timeless (γ : RaftNames) (v T : w64) (d : Bool)
    (F : List EntryM) : Timeless (voteEv (GF := GF) γ v T d F) := by
  unfold voteEv; infer_instance

/-- The pure part of `ev_pair`: an acknowledgement of an earlier term than a vote, in a
sorted history comparable with the history up to the vote, is before the vote. -/
private theorem ev_pair_pure (L0 La : List Aev) (t i T : w64) (d : Bool) (F : List EntryM) :
    uint.Z t < uint.Z T → Aev.ack t i ∈ La → EvSorted La →
    (La <+: L0 ++ [Aev.vote T d F] ∨ L0 ++ [Aev.vote T d F] <+: La) →
    Aev.ack t i ∈ L0 := by
  intro HtT Hin Hsort Hp
  rcases Hp with Hp | ⟨R, rfl⟩
  · have := Hp.subset Hin
    simpa using this
  · rcases List.mem_append.mp Hin with Hin | Hin
    · simpa using Hin
    · exfalso
      obtain ⟨p, Hp⟩ := List.mem_iff_getElem?.mp Hin
      have := Hsort L0.length (L0.length + 1 + p) (Aev.vote T d F) (Aev.ack t i) (by omega)
        (by simp) (by
          rw [List.getElem?_append_right (by simp)]
          simpa [show L0.length + 1 + p - (L0.length + 1) = p by omega] using Hp)
      simp only [aevTerm] at this; omega

theorem ev_pair (γ : RaftNames) (v t i T : w64) (d : Bool) (F : List EntryM) :
    uint.Z t < uint.Z T →
    ⊢ ackEv (GF := GF) γ v t i -∗ voteEv γ v T d F -∗ hist γ F t i (vbnd T d) := by
  intro HtT
  unfold ackEv voteEv
  iintro ⟨%γe, %La, %HLa, #Ha, -⟩ ⟨%γe', %L0, %Hγe', #Hv, -, #Hh⟩
  obtain ⟨Hγe, Hin, Hsort⟩ := HLa
  rw [Hγe] at Hγe'; cases Hγe'
  icases mono_list_lb_valid _ _ _ $$ Ha Hv with %Hp
  iapply Hh
  exact ⟨ev_pair_pure L0 La t i T d F HtT Hin Hsort Hp, HtT⟩

def voteJust (γ : RaftNames) (v T c : w64) : IProp GF :=
  iprop(∃ k d Fv Fc, isVlog γ v k T d Fv ∗ isCamp γ c T Fc ∗ logRecs γ base0 Fv ∗
    ⌜PlogWf base0 Fv ∧ plogUpToDate base0 Fv (plogLast base0 Fc) = true⌝ ∗
    (if d then iprop(∃ ldr q, isWin γ ldr T q ∗ ⌜v ∉ q⌝) else iprop(True)) ∗
    voteEv γ v T d Fv ∗
    -- (2026-10-14, stage B5) the candidate's campaign's dynamic facts
    dynOn γ (campDyn γ c T Fc))

instance voteJust_persistent (γ : RaftNames) (v T c : w64) :
    Persistent (voteJust (GF := GF) γ v T c) := by
  have : ∀ d : Bool, Persistent (PROP := IProp GF)
      (if d then iprop(∃ ldr q, isWin γ ldr T q ∗ ⌜v ∉ q⌝) else iprop(True)) :=
    fun _ => inferInstance
  unfold voteJust; infer_instance
instance voteJust_timeless (γ : RaftNames) (v T c : w64) :
    Timeless (voteJust (GF := GF) γ v T c) := by
  have : ∀ d : Bool, Timeless (PROP := IProp GF)
      (if d then iprop(∃ ldr q, isWin γ ldr T q ∗ ⌜v ∉ q⌝) else iprop(True)) :=
    fun _ => inferInstance
  unfold voteJust; infer_instance

/-- A node's event history, authoritative: in term order, at or below its term, and every
acknowledgement in it is in its acknowledgement map. -/
def ownEvs (γ : RaftNames) (id T : w64) (acks : GMap (w64 × w64) Unit) : IProp GF :=
  iprop(∃ γe evs, ⌜γ.reEvs !! id = some γe⌝ ∗ monoListAuthOwn γe 1 evs ∗
    ⌜EvSorted evs ∧ (∀ e, e ∈ evs → uint.Z (aevTerm e) ≤ uint.Z T) ∧
      (∀ t i, Aev.ack t i ∈ evs → (acks !! (t, i)).isSome)⌝)

theorem ownEvs_mono (γ : RaftNames) (id T T' : w64) (acks acks' : GMap (w64 × w64) Unit) :
    uint.Z T ≤ uint.Z T' → (∀ k, (acks !! k).isSome → (acks' !! k).isSome) →
    ⊢ ownEvs (GF := GF) γ id T acks -∗ ownEvs γ id T' acks' := by
  intro HT Hsub
  unfold ownEvs
  iintro ⟨%γe, %evs, %Hγe, Ha, %Hs, %Ht, %Hk⟩
  iexists γe, evs
  isplitr; · ipureintro; exact Hγe
  isplitl [Ha]; · iexact Ha
  ipureintro
  refine ⟨Hs, fun e He => ?_, fun t i Hi => Hsub _ (Hk t i Hi)⟩
  have := Ht e He; omega

-- (2026-11-24) `ownEvs_ack`/`ownEvs_vote` deleted: unused since the durable maps' minting (`mint_one`).

/-! ### The commit invariant (2026-10-05)

`votesTbl γ`: half of every node's vote map, with the justification of each vote
(`voteJust`) -- the other half is the node's (`ownRaftGhost`). What Leader Completeness
needs of the voter in both quorums, without that voter's ghost state (`tbl_voter`): its
vote record. (Its acknowledgement's history comes from `ackEv`/`voteEv`.) This is why
the safety theorems no longer need the whole cluster.

`committedJust γ l`: what justifies the global committed log `l` -- empty, or the first
`n` entries of a full log `G` of the leader of a term `t`, whose entry at `n` is of `t`
and which a quorum acknowledged up to `n` (`cq`: `leadFull` -- the leader's `isWin`, its
`leadPrefix` and its full log -- and the quorum of `isAcked`).

`raftCommitInv γ`: the authority of the global committed log, with its justification,
and the vote table. -/

def votesTbl (γ : RaftNames) : IProp GF :=
  iprop([∗map] v ↦ γv ∈ γ.reVotes, ∃ voted : GMap w64 w64,
    ghostMapAuth γv (1 : Qp).half voted ∗ [∗map] T ↦ c ∈ voted, voteJust γ v T c)

instance votesTbl_timeless (γ : RaftNames) : Timeless (votesTbl (GF := GF) γ) := by
  unfold votesTbl; infer_instance

theorem votesTbl_just (γ : RaftNames) (v T c : w64) :
    ⊢ votesTbl (GF := GF) γ -∗ isVote γ v T c -∗ voteJust γ v T c := by
  unfold votesTbl isVote
  iintro Htbl ⟨%γv, %Hγv, #Hf⟩
  icases BigSepM.bigSepM_lookup (i := v) Hγv $$ Htbl with ⟨%voted, Ha, #Hj⟩
  icases ghost_map_lookup $$ Ha Hf with %Hl
  iapply BigSepM.bigSepM_lookup Hl $$ Hj

/-- `ghostMapAuth_agree`, keeping both authorities. -/
private theorem ghostMapAuth_agree_keep {K V : Type} [DecidableEq K] [Pos.Countable K]
    [Pos.Countable V] (γ : GName) (q1 q2 : Qp) (m1 m2 : GMap K V) :
    (ghostMapAuth γ q1 m1 ∗ ghostMapAuth γ q2 m2 : IProp GF) ⊢
      (ghostMapAuth γ q1 m1 ∗ ghostMapAuth γ q2 m2) ∗ ⌜m1 = m2⌝ :=
  persistent_entails_left (by iintro ⟨H1, H2⟩; iapply ghostMapAuth_agree $$ H1 H2)

theorem votesTbl_insert (γ : RaftNames) (id : w64) (γv : GName) (voted : GMap w64 w64)
    (T c : w64) :
    γ.reVotes !! id = some γv → voted !! T = none →
    ⊢ voteJust (GF := GF) γ id T c -∗ votesTbl γ -∗ ghostMapAuth γv (1 : Qp).half voted ==∗
      votesTbl γ ∗ ghostMapAuth γv (1 : Qp).half (<[T := c]> voted) ∗ T ↪[γv]□ c := by
  intro Hγv Hfree
  unfold votesTbl
  iintro #Hj Htbl Ha
  icases BigSepM.bigSepM_insert_acc (i := id) Hγv $$ Htbl with ⟨⟨%voted', Ha', #Hjs⟩, Hclose⟩
  icombine Ha Ha' as Hab
  icases ghostMapAuth_agree_keep _ _ _ _ _ $$ Hab with ⟨Hab, %Heq⟩
  subst Heq
  ihave Ha := (ghostMapAuth_halves (GF := GF) γv voted).2 $$ Hab
  imod ghost_map_insert_persist T c Hfree $$ Ha with ⟨Ha, #Hf⟩
  icases (ghostMapAuth_halves (GF := GF) γv (<[T := c]> voted)).1 $$ Ha with ⟨Ha, Ha'⟩
  imodintro
  isplitl [Hclose Ha']
  · ihave Hc := Hclose $$ %γv
    have Hid : Std.insert γ.reVotes id γv = γ.reVotes := GMap.insert_id _ _ _ Hγv
    rw [Hid]
    iapply Hc
    iexists (<[T := c]> voted)
    isplitl [Ha']; · iexact Ha'
    iapply (BigSepM.bigSepM_insert (Φ := fun T c => voteJust γ id T c) Hfree).2
    isplitl; · iexact Hj
    iexact Hjs
  isplitl [Ha]; · iexact Ha
  iexact Hf

def committedJust (γ : RaftNames) (l : List EntryM) : IProp GF :=
  -- (2026-10-16, stage R8b, D12) the bootstrap log, committed from the start (`[]` for a
  -- cluster starting empty)
  -- (2026-11-01, durability stage II(d), approved stage-I repair) with every boot entry of term `1`
  -- (allocation's `BootWf.terms`), which a node's first start (`raft_start_boot`) reads
  iprop(⌜l = γ.reBoot ∧ PlogWf base0 γ.reBoot ∧ ∀ e ∈ γ.reBoot, e.Term' = W64 1⌝ ∨
    ∃ t n G ldr, cq γ t n G ∗ ⌜l = G.take (uint.Z n).toNat⌝ ∗
    -- (2026-10-12, read-index) the leader of `t` whose commit extended the log to `n`,
    -- and its commit lower bound for `t`
    isLeader γ ldr t ∗ cmtLb γ ldr t n)

instance committedJust_timeless (γ : RaftNames) (l : List EntryM) :
    Timeless (committedJust (GF := GF) γ l) := by
  unfold committedJust; infer_instance

instance committedJust_persistent (γ : RaftNames) (l : List EntryM) :
    Persistent (committedJust (GF := GF) γ l) := by
  unfold committedJust; infer_instance

/-- The commit invariant's namespace (2026-10-27: the cluster's, `RaftNames.reNs`). -/
def raftN (γ : RaftNames) : Namespace := γ.reNs

/-! ### The client's log, the registries and the commit invariant (2026-10-14, stage R)

The client's view of the committed log is `rLog γ L`: the **full** committed log, entries at
their raft positions (entry `k` of `L` has index `k + 1`). `raftCommitInv` holds the other
half of the ghost variable `reRLog`, always at the global committed log; raft cannot move it
without the client.

What moves it is a deposited **atomic update**: for a tracked entry `e`, registered under the key
`k` (`entDataIs γ e (some k)`, `k = entKey e.Type' e.Data'`: every entry but a filler, conf changes
and the bootstrap entries included), the update of its proposal (`propAu1 γ k Q`, fired at most
once: a proposal is appended once, its ticket travelling with it); for a filler (`Filler`: a
leader's empty entry, a refused conf change's replacement, an empty proposal or `ConfChangeV2`:
`entDataIs γ e none`), the standing persistent `noopAu γ` the client gave at allocation. Both are fired by the
ghost commit (`commit_extend`), at the committed entry, with the log before it; their results are
persistent (`□ Q L`). The entry is raft's
choice: the updates bind it with `∀∀` and hand the client its data (`entDataIs`). A read's
update (`readAu γ Qr`) leaves the log as it is: it is fired at the deposit (`read_deposit`) and
then at every commit after it, at the new log, whatever the request's read index turns out to
be; the read index enters only in what the client may collect (`readWit`, `read_collect`).

The commit invariant has two halves (two invariants under `raftN`, which every update's outer
mask `⊤ ∖ ↑raftN` excludes): the log half (`raftLogInv`: the global committed log, its
justification, the vote and winners tables, the committed entries' data and a quarter of the
invariant's half of `reRLog`) and the registry half (`raftRegInv`: the other quarter, the
proposal and read registries with their updates, and `noopAu`). A ghost step of a node opens
the registry half once, with one later credit (`£ 1`), and keeps it open across the step's
derivation (`regsOwn`, at the mask `⊤ ∖ ↑raftRegN`): a derivation of the transitive closure may
commit several times, and each commit fires updates that live under the invariant's later.
The other ghost lemmas open the log half only. -/

/-- The log half of the commit invariant. -/
abbrev raftLogN (γ : RaftNames) : Namespace := raftN γ .@ "log"
/-- The registry half of the commit invariant. -/
abbrev raftRegN (γ : RaftNames) : Namespace := raftN γ .@ "reg"

/-- Opening the log half with the registry half open (`iinv`'s side condition, by `simp`). -/
@[simp] theorem raftLogN_sub {γ : RaftNames} : (↑(raftLogN γ) : CoPset) ⊆ ⊤ \ ↑(raftRegN γ) :=
  mask_ndot_ne' (raftN γ) "log" "reg" (by decide)

@[simp] theorem raftRegN_sub {γ : RaftNames} : (↑(raftRegN γ) : CoPset) ⊆ ⊤ \ ↑(raftLogN γ) :=
  mask_ndot_ne' (raftN γ) "reg" "log" (by decide)

/-- The updates' outer mask, inside both halves open. -/
theorem raftN_open_sub {γ : RaftNames} :
    (⊤ \ ↑(raftN γ) : CoPset) ⊆ (⊤ \ ↑(raftRegN γ)) \ ↑(raftLogN γ) :=
  mask_diff_ndot2 (raftN γ) "reg" "log"

theorem raftLogN_of {γ : RaftNames} {E : CoPset} (HE : ↑(raftN γ) ⊆ E) : (↑(raftLogN γ) : CoPset) ⊆ E :=
  fun p hp => HE p (nclose_subseteq (raftN γ) "log" p hp)

theorem raftRegN_of {γ : RaftNames} {E : CoPset} (HE : ↑(raftN γ) ⊆ E) : (↑(raftRegN γ) : CoPset) ⊆ E :=
  fun p hp => HE p (nclose_subseteq (raftN γ) "reg" p hp)

theorem raftLogN_of_diff {γ : RaftNames} {E : CoPset} (HE : ↑(raftN γ) ⊆ E) :
    (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(raftRegN γ) := by
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨HE p (nclose_subseteq (raftN γ) "log" p hp),
    fun h => ndot_ne_disjoint (raftN γ) (show "log" ≠ "reg" by decide) p ⟨hp, h⟩⟩

/-- The quarter of `reRLog` each half of the commit invariant holds. -/
abbrev rlq : Qp := (1 : Qp).half.half

theorem rlq_add : rlq + rlq = (1 : Qp).half := Qp.half_add_half _

/-- The client's half of the full committed log. -/
def rLog (γ : RaftNames) (L : List EntryM) : IProp GF :=
  ghostVar γ.reRLog (1 : Qp).half L

instance rLog_timeless (γ : RaftNames) (L : List EntryM) : Timeless (rLog (GF := GF) γ L) := by
  unfold rLog; infer_instance

/-- The data of a log's entries (persistent). -/
def entsData (γ : RaftNames) (l : List EntryM) : IProp GF :=
  iprop(∃ ods : List (Option (List w8)), [∗list] e;o ∈ l;ods, entDataIs γ e o)

instance entsData_persistent (γ : RaftNames) (l : List EntryM) :
    Persistent (entsData (GF := GF) γ l) := by
  unfold entsData; infer_instance
instance entsData_timeless (γ : RaftNames) (l : List EntryM) :
    Timeless (entsData (GF := GF) γ l) := by
  unfold entsData; infer_instance

/-- The token for depositing `d` the first time (an element of the client's map
`reFresh`). -/
def propFresh (γ : RaftNames) (d : List w8) : IProp GF :=
  d ↪[γ.reFresh] ()

instance propFresh_timeless (γ : RaftNames) (d : List w8) :
    Timeless (propFresh (GF := GF) γ d) := by
  unfold propFresh; infer_instance

/-- The token for depositing a read of the context `c` (an element of the client's map
`reRdFresh`). -/
def rdFresh (γ : RaftNames) (c : List w8) : IProp GF :=
  c ↪[γ.reRdFresh] ()

instance rdFresh_timeless (γ : RaftNames) (c : List w8) :
    Timeless (rdFresh (GF := GF) γ c) := by
  unfold rdFresh; infer_instance

/-- **`d` is registered with the result predicate `Q`** (2026-10-21; persistent): the client's
handle on `d`, from `prop_register`. Every proposal of `d` takes an update with this `Q`, and
every committed occurrence of `d` gives `□ Q` of the log before it (`prop_collect`). -/
def propIs (γ : RaftNames) (d : List w8) (Q : List EntryM → IProp GF) : IProp GF :=
  iprop(∃ p : PropRec, d ↪[γ.reProps]□ p ∗ savedPredOwn p.1 DFrac.discard Q)

instance propIs_persistent (γ : RaftNames) (d : List w8) (Q : List EntryM → IProp GF) :
    Persistent (propIs γ d Q) := by
  unfold propIs; infer_instance

theorem propIs_deposited (γ : RaftNames) (d : List w8) (Q : List EntryM → IProp GF) :
    ⊢ propIs (GF := GF) γ d Q -∗ deposited γ d := by
  unfold propIs deposited
  iintro ⟨%p, #H, -⟩
  iexists p; iexact H

/-- The client's handle on its deposited read: the update's result predicate. -/
def isRead (γ : RaftNames) (c : List w8) (Qr : List EntryM → IProp GF) : IProp GF :=
  iprop(∃ (γq : GName) (Lc : List EntryM),
    c ↪[γ.reReads]□ ((γq, Lc) : GName × List EntryM) ∗ savedPredOwn γq DFrac.discard Qr)

instance isRead_persistent (γ : RaftNames) (c : List w8) (Qr : List EntryM → IProp GF) :
    Persistent (isRead γ c Qr) := by
  unfold isRead; infer_instance

/-- The read witness: the handle and a read index `i` for the context. -/
def readWit (γ : RaftNames) (c : List w8) (Qr : List EntryM → IProp GF) (i : w64) :
    IProp GF :=
  iprop(isRead γ c Qr ∗ readOk γ c i)

instance readWit_persistent (γ : RaftNames) (c : List w8) (Qr : List EntryM → IProp GF)
    (i : w64) : Persistent (readWit γ c Qr i) := by
  unfold readWit; infer_instance

section inv
variable [InvGS GF]

/-- A read's update (see the section header): persistent, the log unchanged, a persistent
result. -/
def readAu (γ : RaftNames) (Qr : List EntryM → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (L : List EntryM), rLog γ L }> @ ⊤ \ ↑(raftN γ), ∅
              <{ rLog γ L, COMM □ Qr L }>)

instance readAu_persistent (γ : RaftNames) (Qr : List EntryM → IProp GF) :
    Persistent (readAu (GF := GF) γ Qr) := by
  unfold readAu; infer_instance

/-- **A proposal's update** (2026-10-19, D21 M6, D20 (b)), fired at most once: a proposal (its
ticket travelling with it, `propTk`) is appended at one index, so it occurs at most once in the
committed log, and raft fires its update at most once (`fire_one`). -/
def propAu1 (γ : RaftNames) (d : List w8) (Q : List EntryM → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (L : List EntryM), rLog γ L }> @ ⊤ \ ↑(raftN γ), ∅
              <{ ∀∀ (e : EntryM), rLog γ (L ++ [e]) ∗ entDataIs γ e (some d) ∗
                   ⌜uint.Z e.Index' = (L.length : Int) + 1 ∧
                     uint.Z e.Index' < (receiptBound GF : Int) + γ.reBoot.length⌝,
                 COMM □ Q L }>)

/-- (2026-10-29, stage U5) What raft tells the client of a filler `e` committed after `L`: in the
dynamic mode, with no empty `ConfChangeV2` in the bootstrap log, an empty `ConfChangeV2` sits at a
joint configuration of `L`, over some recorded decisions (`ev2Rec`, `logRecs_ev2`). -/
def ev2At (γ : RaftNames) (L : List EntryM) (e : EntryM) : IProp GF :=
  iprop(∀ (_ : γ.reDyn ≠ none ∧ (∀ x ∈ γ.reBoot, ¬ IsEmptyV2 x) ∧ IsEmptyV2 e),
    ∃ (M : DecMap) (c : CfgM), decLb γ M ∗ ⌜CfgAt γ M L c ∧ c.joint = true⌝)

instance ev2At_persistent (γ : RaftNames) (L : List EntryM) (e : EntryM) :
    Persistent (ev2At (GF := GF) γ L e) := by
  unfold ev2At; infer_instance

instance ev2At_timeless (γ : RaftNames) (L : List EntryM) (e : EntryM) :
    Timeless (ev2At (GF := GF) γ L e) := by
  unfold ev2At; infer_instance

/-- Nothing to tell of an entry that is no filler. -/
theorem ev2At_nonfiller (γ : RaftNames) (L : List EntryM) (e : EntryM)
    (h : ¬ Filler e.Type' e.Data') : ⊢ ev2At (GF := GF) γ L e := by
  unfold ev2At
  iintro %Hc
  exfalso
  exact h ⟨Hc.2.2.1, Or.inr Hc.2.2.2⟩

/-- The standing update for the fillers (see the section header; `entDataIs γ e none` is
`Filler`, since 2026-10-27): the client gives it at allocation (`ownRaftGhost_alloc_gen`); it lives
in `raftCommitInv`. (2026-10-29, stage U5: it is told `ev2At`.) -/
def noopAu (γ : RaftNames) : IProp GF :=
  iprop(□ AU <{ ∃∃ (L : List EntryM), rLog γ L }> @ ⊤ \ ↑(raftN γ), ∅
              <{ ∀∀ (e : EntryM), rLog γ (L ++ [e]) ∗ entDataIs γ e none ∗ ev2At γ L e ∗
                   ⌜uint.Z e.Index' = (L.length : Int) + 1 ∧
                     uint.Z e.Index' < (receiptBound GF : Int) + γ.reBoot.length⌝, COMM True }>)

instance noopAu_persistent (γ : RaftNames) : Persistent (noopAu (GF := GF) γ) := by
  unfold noopAu; infer_instance

/-- Firing a read's update: the invariant's half at `l` agrees with the client's, both
unchanged. -/
theorem readAu_fire (γ : RaftNames) (Qr : List EntryM → IProp GF) (l : List EntryM) :
    ⊢ readAu γ Qr -∗ ghostVar γ.reRLog (1 : Qp).half l ={⊤ \ ↑(raftN γ)}=∗
      ghostVar γ.reRLog (1 : Qp).half l ∗ □ Qr l := by
  iintro #Hau Hv
  unfold readAu
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%L', HcL, Hclose⟩
  unfold rLog
  ihave %Heq := ghostVar_agree γ.reRLog l (1 : Qp).half L' (1 : Qp).half $$ Hv HcL
  subst Heq
  icases Hclose with ⟨-, Hcomm⟩
  isimp only [tforall_nil, Std.Tele.app, ULift.down] at Hcomm
  imod Hcomm $$ HcL with HQ
  imodintro
  iframe Hv HQ

/-- Firing a proposal's update at an entry `e` holding its data, at the next index: the raft
half of the client's log, at `l`, moves to `l ++ [e]` with the client's half, and the result
at `l` comes out. -/
theorem propAu1_fire (γ : RaftNames) (d : List w8) (Q : List EntryM → IProp GF)
    (l : List EntryM) (e : EntryM) (Hidx : uint.Z e.Index' = (l.length : Int) + 1)
    (Hrb : uint.Z e.Index' < (receiptBound GF : Int) + γ.reBoot.length) :
    ⊢ propAu1 γ d Q -∗ entDataIs γ e (some d) -∗ ghostVar γ.reRLog (1 : Qp).half l ={⊤ \ ↑(raftN γ)}=∗
      ghostVar γ.reRLog (1 : Qp).half (l ++ [e]) ∗ □ Q l := by
  iintro Hau #He Hv
  unfold propAu1
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%L', HcL, Hclose⟩
  unfold rLog
  ihave %Heq := ghostVar_agree γ.reRLog l (1 : Qp).half L' (1 : Qp).half $$ Hv HcL
  subst Heq
  imod ghostVar_update_halves (l ++ [e]) γ.reRLog l l $$ Hv HcL with ⟨Hv, HcL⟩
  icases Hclose with ⟨-, Hcomm⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcomm
  imod Hcomm $$ %e [HcL] with HQ
  · iframe HcL He
    ipureintro; exact ⟨Hidx, Hrb⟩
  imodintro
  iframe Hv HQ

/-- Firing the standing update at an entry `e` of raft's own, at the next index. -/
theorem noopAu_fire (γ : RaftNames) (l : List EntryM) (e : EntryM)
    (Hidx : uint.Z e.Index' = (l.length : Int) + 1)
    (Hrb : uint.Z e.Index' < (receiptBound GF : Int) + γ.reBoot.length) :
    ⊢ noopAu γ -∗ entDataIs γ e none -∗ ev2At γ l e -∗
      ghostVar γ.reRLog (1 : Qp).half l ={⊤ \ ↑(raftN γ)}=∗
      ghostVar γ.reRLog (1 : Qp).half (l ++ [e]) := by
  iintro #Hau #He #Hev Hv
  unfold noopAu
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%L', HcL, Hclose⟩
  unfold rLog
  ihave %Heq := ghostVar_agree γ.reRLog l (1 : Qp).half L' (1 : Qp).half $$ Hv HcL
  subst Heq
  imod ghostVar_update_halves (l ++ [e]) γ.reRLog l l $$ Hv HcL with ⟨Hv, HcL⟩
  icases Hclose with ⟨-, Hcomm⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcomm
  imod Hcomm $$ %e [HcL] with -
  · iframe HcL He Hev
    ipureintro; exact ⟨Hidx, Hrb⟩
  imodintro
  iexact Hv

/-- A result of the predicate `γq` names, at the log `L` (persistent): what a fired update
returned. It carries its own copy of the saved predicate, so that results from different
proposals of one `d` meet in one slot without comparing predicates; the client compares with
its own `propIs` when it collects (`prop_collect`, under a later). -/
def qRes (γq : GName) (L : List EntryM) : IProp GF :=
  iprop(∃ Q : List EntryM → IProp GF, savedPredOwn γq DFrac.discard Q ∗ □ Q L)

instance qRes_persistent (γq : GName) (L : List EntryM) : Persistent (qRes (GF := GF) γq L) := by
  unfold qRes; infer_instance

/-- A deposit of `d` (2026-10-21), its ticket named `γt`, for the committed log `l`: not fired --
the update a `Propose` handed in, with the predicate it was registered under -- or fired, its
ticket spent at an index within `l`. (2026-10-29, S1) In a `dup` cluster the update is persistent
(`□?γ.dup`): firing leaves it in place (`fire_one`). -/
def depSlot (γ : RaftNames) (d : List w8) (γq γt : GName) (l : List EntryM) : IProp GF :=
  iprop((∃ Q : List EntryM → IProp GF, savedPredOwn γq DFrac.discard Q ∗ □?γ.dup propAu1 γ d Q) ∨
    (∃ i : w64, dghostVar γt DFrac.discard (some i) ∗ ⌜uint.Z i ≤ (l.length : Int)⌝))

/-- The results of `d`'s slot: at every committed occurrence of `d`, the result at the log
before it (persistent). -/
def propSlotRes (γ : RaftNames) (d : List w8) (p : PropRec) (l : List EntryM) : IProp GF :=
  iprop(□ (∀ (m : Nat) (e : EntryM), ⌜l[m]? = some e⌝ -∗ entDataIs γ e (some d) -∗
    qRes p.1 (l.take m)))

instance propSlotRes_persistent (γ : RaftNames) (d : List w8) (p : PropRec)
    (l : List EntryM) : Persistent (propSlotRes (GF := GF) γ d p l) := by
  unfold propSlotRes; infer_instance

/-- **A registered `d`'s slot** (2026-10-21), for the committed log `l`: its results, and its
deposits -- the ghost map `p.2` of the deposits' tickets, one per `Propose` of `d`. -/
def propSlot (γ : RaftNames) (d : List w8) (p : PropRec) (l : List EntryM) : IProp GF :=
  iprop(propSlotRes γ d p l ∗
    ∃ K : GMap Nat GName, ghostMapAuth p.2 1 K ∗ [∗map] _k ↦ γt ∈ K, depSlot γ d p.1 γt l)

theorem propSlot_res (γ : RaftNames) (d : List w8) (p : PropRec) (l : List EntryM) :
    propSlot (GF := GF) γ d p l ⊢ propSlot γ d p l ∗ propSlotRes γ d p l := by
  unfold propSlot
  iintro ⟨#Hres, Hk⟩
  iframe Hres Hk

/-- The proposal registry, for the committed log `l` (each slot with its data's fresh
token). -/
def propsOwn (γ : RaftNames) (l : List EntryM) (R : GMap (List w8) PropRec) : IProp GF :=
  iprop(ghostMapAuth γ.reProps 1 R ∗ [∗map] d ↦ p ∈ R, propSlot γ d p l ∗ propFresh γ d)

/-- A read slot, for the committed log `l`: the result predicate (tied to `r.1`), the update,
the deposit's log `r.2` (a prefix of `l`), and the results so far: `□ Qr` of every prefix of
`l` at least `r.2` long, i.e. of every log the update was fired at. -/
def readSlot (γ : RaftNames) (r : GName × List EntryM) (l : List EntryM) :
    IProp GF :=
  iprop(∃ Qr : List EntryM → IProp GF, savedPredOwn r.1 DFrac.discard Qr ∗ readAu γ Qr ∗
    ⌜r.2 <+: l⌝ ∗
    □ (∀ (n : Nat), ⌜r.2.length ≤ n ∧ n ≤ l.length⌝ -∗ □ Qr (l.take n)))

instance readSlot_persistent (γ : RaftNames) (r : GName × List EntryM)
    (l : List EntryM) : Persistent (readSlot (GF := GF) γ r l) := by
  unfold readSlot; infer_instance

/-- The read registry, for the committed log `l` (each slot with its context's fresh
token). -/
def readsReg (γ : RaftNames) (l : List EntryM)
    (RR : GMap (List w8) (GName × List EntryM)) : IProp GF :=
  iprop(ghostMapAuth γ.reReads 1 RR ∗ [∗map] c ↦ r ∈ RR, readSlot γ r l ∗ rdFresh γ c)

/-- The registries at the committed log `l`, with the standing update. -/
def regsAt (γ : RaftNames) (l : List EntryM) : IProp GF :=
  iprop(∃ (R : GMap (List w8) PropRec) (RR : GMap (List w8) (GName × List EntryM)),
    propsOwn γ l R ∗ readsReg γ l RR ∗ noopAu γ)

/-- The registry half's contents: its quarter of `reRLog` at the committed log, and the
registries there (held, un-latered, by a ghost step across its derivation). -/
def regsOwn (γ : RaftNames) : IProp GF :=
  iprop(∃ l, ghostVar γ.reRLog rlq l ∗ regsAt γ l)

/-- The winners table (2026-10-14, reconfiguration stage B4): the authority of `reTbl`, each
entry with its winner's record (and the entry's persistent element). -/
def winTbl (γ : RaftNames) : IProp GF :=
  iprop(∃ W : GMap w64 WinRec, ghostMapAuth γ.reTbl 1 W ∗
    [∗map] T ↦ r ∈ W, isWinCore γ r.1.1 T r.1.2 r.2 ∗ T ↪[γ.reTbl]□ r)

instance winTbl_timeless (γ : RaftNames) : Timeless (winTbl (GF := GF) γ) := by
  unfold winTbl; infer_instance

/-- The log half's remaining contents at the committed log `l`: its entries' data and the
half's quarter of `reRLog`. -/
def logRest (γ : RaftNames) (l : List EntryM) : IProp GF :=
  iprop(entsData γ l ∗ ghostVar γ.reRLog rlq l)

instance logRest_timeless (γ : RaftNames) (l : List EntryM) :
    Timeless (logRest (GF := GF) γ l) := by
  unfold logRest; infer_instance

def raftLogInvBody (γ : RaftNames) : IProp GF :=
  iprop(∃ l, ownCommitted γ l ∗ committedJust γ l ∗ votesTbl γ ∗ winTbl γ ∗ logRest γ l)

/-- The log half of the commit invariant. -/
def raftLogInv (γ : RaftNames) : IProp GF := inv (raftLogN γ) (raftLogInvBody γ)

/-- The registry half of the commit invariant. -/
def raftRegInv (γ : RaftNames) : IProp GF := inv (raftRegN γ) (regsOwn γ)

/-- The handed-out objects' namespace (raft-entsize §2). -/
abbrev raftOutN (γ : RaftNames) : Namespace := raftN γ .@ "out"

/-- **The handed-out objects' set** (raft-entsize §2, 2026-11-09): the authority of the monotone set
`RaftNames.out` of encoded (object, content) pairs, each element kept persistent, so that an element
already in the set is had again (`raftOutInv_insert`, raft's `OutSet.lean`). -/
def raftOutBody (γ : RaftNames) : IProp GF :=
  iprop(∃ S : GMap Pos Unit, ghostMapAuth γ.out 1 S ∗
    [∗map] p ↦ _u ∈ S, ghostMapElem γ.out p DFrac.discard ())

/-- The handed-out objects' invariant. -/
def raftOutInv (γ : RaftNames) : IProp GF := inv (raftOutN γ) (raftOutBody γ)

/-- The commit invariant (see the section header); (raft-entsize §2, 2026-11-09) with the
handed-out objects' set (`raftOutInv`). -/
def raftCommitInv (γ : RaftNames) : IProp GF := iprop(raftLogInv γ ∗ raftRegInv γ ∗ raftOutInv γ)

instance raftLogInv_persistent (γ : RaftNames) : Persistent (raftLogInv (GF := GF) γ) := by
  unfold raftLogInv; infer_instance
instance raftRegInv_persistent (γ : RaftNames) : Persistent (raftRegInv (GF := GF) γ) := by
  unfold raftRegInv; infer_instance
instance raftOutInv_persistent (γ : RaftNames) : Persistent (raftOutInv (GF := GF) γ) := by
  unfold raftOutInv; infer_instance
instance raftCommitInv_persistent (γ : RaftNames) :
    Persistent (raftCommitInv (GF := GF) γ) := by
  unfold raftCommitInv; infer_instance

theorem raftCommitInv_log (γ : RaftNames) : raftCommitInv (GF := GF) γ ⊢ raftLogInv γ := by
  unfold raftCommitInv; iintro ⟨#H, -⟩; iexact H

theorem raftCommitInv_reg (γ : RaftNames) : raftCommitInv (GF := GF) γ ⊢ raftRegInv γ := by
  unfold raftCommitInv; iintro ⟨-, #H, -⟩; iexact H

theorem raftCommitInv_out (γ : RaftNames) : raftCommitInv (GF := GF) γ ⊢ raftOutInv γ := by
  unfold raftCommitInv; iintro ⟨-, -, #H⟩; iexact H

/-- A node's committed prefix: the first `commit` entries of its full log `fp ++ log` (the
entries at indices `1 .. commit`). -/
def cprefix (fp : List EntryM) (s : PState) : List EntryM :=
  (fp ++ s.log).take (uint.Z s.commit).toNat

/-! ### The commit lower bounds of the terms a node led (2026-10-12, read-index)

`lcmOwn γ id s`: node `id`'s map `term ↦ γc` (`reLcm`), with its keys as `TermsOk`'s, and,
while it leads, the authority of its current term's lower bound, at most its commit index.
The leader's commit raises it (`lcmOwn_commit`), which gives the global log's
justification its `cmtLb`; a leader of `T` reads every `cmtLb` of its own `T` as at most
its commit index (`lcmOwn_bound`). -/

theorem uint_nat_eq (w : w64) : (uint.nat w : Int) = uint.Z w := by
  simp [uint.nat, uint.Z]

theorem uint_nat_le_of_Z_le {a b : w64} (h : uint.Z a ≤ uint.Z b) : uint.nat a ≤ uint.nat b := by
  simp only [uint.nat, uint.Z] at *; omega

def LcmOk (lcm : GMap w64 GName) (s : PState) : Prop :=
  ∀ t, (lcm !! t).isSome →
    uint.Z t < uint.Z s.term ∨
    (t = s.term ∧ s.role ≠ .candidate)

def lcmLead (s : PState) (lcm : GMap w64 GName) : IProp GF :=
  match s.role with
  | .leader => iprop(∃ γc c, ⌜lcm !! s.term = some γc⌝ ∗ monoNatAuthOwn γc 1 c ∗
      ⌜c ≤ uint.nat s.commit⌝)
  | _ => iprop(True)

theorem lcmLead_leader (s : PState) (lcm : GMap w64 GName) (h : s.role = .leader) :
    lcmLead (GF := GF) s lcm = iprop(∃ γc c, ⌜lcm !! s.term = some γc⌝ ∗
      monoNatAuthOwn γc 1 c ∗ ⌜c ≤ uint.nat s.commit⌝) := by
  unfold lcmLead; rw [h]

theorem lcmLead_nl (s : PState) (lcm : GMap w64 GName) (h : s.role ≠ .leader) :
    lcmLead (GF := GF) s lcm = iprop(True) := by
  unfold lcmLead; split
  · contradiction
  · rfl

/-- (2026-11-01, durability stage I-1, R6, as repaired in stage II(d)) **`t` is a term of a campaign
of `id`** (persistent): what every key of the four leader-side maps carries beside its fragment, in
the maps' fragment conjuncts next to their authorities (`ownLogGhost`'s terms and winning quorums,
`lcmOwn`, `rdOwn`, `raftIdSlot`): what makes the keys safe to mint at the win, and what a restarted
follower's `TermsOk`/`WinsOk`/`LcmOk` come from. (Until then a separate `ledgerCamps`, a wand over
every fragment, which no allocation could establish.) -/
def campKey (γ : RaftNames) (id t : w64) : IProp GF :=
  iprop(∃ F k, isCampK γ id t F k)

instance campKey_persistent (γ : RaftNames) (id t : w64) :
    Persistent (campKey (GF := GF) γ id t) := by
  unfold campKey; infer_instance


/-! ### The crash invariant (2026-11-21, `notes/raft-crash-law-design.md` (b1), (i))

A node of `id` armed from its vacant slot (`nodeVacant_arm`, `Protocol/Enter.lean`) keeps the six
timeless exclusive pieces a stop or a crash needs (the slot's half of its virtual maps `V`, its whole
generation `slotLive 1 g`, and the four leader-side authorities of terms, winning quorums, commit
bounds and read registries, each key with its fragment and campaign) in a per-arm invariant
`nodeCrashInv γ id x`, whose other disjunct is the generation's `crashed` with the arm's token: a
crash (`nodeCrash`) takes them out and gives the slot back. The node holds a half view of each
(`cview`): every update opens the invariant with `notCrashed` (`nodeCrashInv_acc`), and so does
every read of the slot against its entered maps (`slot_open`); the contents are the view's. -/

/-- The names of node `id`'s slot: its virtual maps, its queue, its generation. -/
abbrev SlotNames := GName × GName × GName

/-- The five per-id promise maps, as pure values. -/
structure DurMaps where
  voted : GMap w64 w64
  acks : GMap (w64 × w64) Unit
  camps : GMap w64 (List EntryM × w64)
  vlogs : GMap Nat ((w64 × Bool) × List EntryM)
  evs : List Aev

instance DurMaps_countable : Pos.Countable DurMaps :=
  .ofInjective (fun W => Pos.Countable.encode (W.voted, W.acks, W.camps, W.vlogs, W.evs))
    (by
      rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
      have h := Pos.encode_inj h
      simp_all)

/-- A share of the generation `g` of node `id` (R8): the running node's (`q = 1` in all), which
*enter* and the cut need and the stop consumes whole. -/
def slotLive (γ : RaftNames) (id : w64) (q : Qp) (g : Nat) : IProp GF :=
  iprop(∃ γs : SlotNames, ⌜γ.reSlot !! id = some γs⌝ ∗ ghostVar γs.2.2 q.half g)

/-- **The names of an arm of node `id`'s crash invariant**: the views of its six pieces and the
crash token; (2026-11-30, #66 tier 2, T2 step 2b) and the generation's last cut state `d` (not in
the invariant: half in the volatile half's `durWit`, half in the `RawNode` at `rs.dur`; whole in
`raftArmed` while no node runs). -/
structure CrashNames where
  v : GName
  g : GName
  t : GName
  w : GName
  l : GName
  q : GName
  tok : GName
  d : GName
deriving DecidableEq, Inhabited

/-- The names as a list (the invariant's namespace). -/
def CrashNames.toList (x : CrashNames) : List GName := [x.v, x.g, x.t, x.w, x.l, x.q, x.tok, x.d]

theorem CrashNames.toList_inj {x y : CrashNames} (h : x.toList = y.toList) : x = y := by
  rcases x with ⟨_, _, _, _, _, _, _, _⟩
  rcases y with ⟨_, _, _, _, _, _, _, _⟩
  simp only [CrashNames.toList, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Node `id`'s crash invariants' namespace (every arm's). -/
def crashNs (γ : RaftNames) (id : w64) : Namespace := (raftN γ .@ "crash") .@ id

/-- An arm's crash invariant's namespace. -/
def crashN (γ : RaftNames) (id : w64) (x : CrashNames) : Namespace := (crashNs γ id) .@ x.toList

theorem crashN_sub (γ : RaftNames) (id : w64) (x : CrashNames) :
    (↑(crashN γ id x) : CoPset) ⊆ ↑(crashNs γ id) :=
  nclose_subseteq _ _

theorem crashNs_raftN (γ : RaftNames) (id : w64) : (↑(crashNs γ id) : CoPset) ⊆ ↑(raftN γ) :=
  fun p hp => nclose_subseteq (raftN γ) "crash" p (nclose_subseteq (raftN γ .@ "crash") id p hp)

/-- The crash invariants are outside the commit invariant's registry half. -/
theorem crashNs_sub_reg {γ : RaftNames} {id : w64} : (↑(crashNs γ id) : CoPset) ⊆ ⊤ \ ↑(raftRegN γ) :=
  fun p hp => mask_ndot_ne' (raftN γ) "crash" "reg" (by decide) p (nclose_subseteq _ _ p hp)

/-- **A leader-side piece** at the view name `n`: the map `m` (the view's other half), its
authority (named by `names !! id`), each key with its fragment and campaign. -/
def leadPiece {A : Type} [Pos.Countable A] (γ : RaftNames) (id : w64) (n : GName)
    (names : GMap w64 GName) : IProp GF :=
  iprop(∃ (m : GMap w64 A) (γm : GName), ⌜names !! id = some γm⌝ ∗ ghostVar n (1 : Qp).half m ∗
    ghostMapAuth γm 1 m ∗ [∗map] t ↦ a ∈ m, t ↪[γm]□ a ∗ campKey γ id t)

instance leadPiece_timeless {A : Type} [Pos.Countable A] (γ : RaftNames) (id : w64) (n : GName)
    (names : GMap w64 GName) : Timeless (leadPiece (A := A) (GF := GF) γ id n names) := by
  unfold leadPiece campKey; infer_instance

/-- **The six pieces, with their views' other halves** (the crash invariant's live disjunct). -/
def crashLeft (γ : RaftNames) (id : w64) (x : CrashNames) : IProp GF :=
  iprop(∃ (γs : SlotNames) (V : DurMaps) (g : Nat), ⌜γ.reSlot !! id = some γs⌝ ∗
    ghostVar x.v (1 : Qp).half V ∗ ghostVar γs.1 (1 : Qp).half V ∗
    ghostVar x.g (1 : Qp).half g ∗ slotLive γ id 1 g ∗
    leadPiece (A := TermRec) γ id x.t γ.reTerms ∗ leadPiece (A := GSet w64) γ id x.w γ.reWins ∗
    leadPiece (A := GName) γ id x.l γ.reLcm ∗ leadPiece (A := GName) γ id x.q γ.reRdq)

instance crashLeft_timeless (γ : RaftNames) (id : w64) (x : CrashNames) :
    Timeless (crashLeft (GF := GF) γ id x) := by
  unfold crashLeft slotLive; infer_instance

section crash
variable [CrashGS GF]

/-- **An arm's crash invariant**: the six pieces while the generation runs; the generation's
`crashed` and the arm's token once it crashed and the pieces were taken out (`nodeCrash`). -/
def nodeCrashInv (γ : RaftNames) (id : w64) (x : CrashNames) : IProp GF :=
  inv (crashN γ id x) iprop(crashLeft γ id x ∨ (crashed ∗ dghostVar x.tok (DFrac.own 1) ()))

instance nodeCrashInv_persistent (γ : RaftNames) (id : w64) (x : CrashNames) :
    Persistent (nodeCrashInv (GF := GF) γ id x) := by
  unfold nodeCrashInv; infer_instance

/-- **A view** (a share `q` of the view named `sel x`) of a piece of an arm of node `id`. -/
def cview {A : Type} [Pos.Countable A] (γ : RaftNames) (id : w64) (sel : CrashNames → GName)
    (q : Qp) (a : A) : IProp GF :=
  iprop(∃ x : CrashNames, nodeCrashInv γ id x ∗ ghostVar (sel x) q a)

/-- **Opening an arm's crash invariant while the generation runs** (`notCrashed` refutes the crash
disjunct), around an update of the pieces. -/
theorem nodeCrashInv_acc (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (R : IProp GF) :
    ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ nodeCrashInv γ id x -∗
      (crashLeft γ id x ={E \ ↑(crashN γ id x)}=∗ crashLeft γ id x ∗ R) ={E}=∗ notCrashed ∗ R := by
  intro HE
  iintro Hnc #Hinv Hf
  unfold nodeCrashInv
  imod inv_acc (E := E) (fun p hp => HE p (crashN_sub γ id x p hp)) $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with (>Hb | ⟨>Hc, -⟩)
  · imod Hf $$ Hb with ⟨Hb, HR⟩
    imod Hclose $$ [Hb] with -
    · inext; ileft; iexact Hb
    imodintro
    iframe
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc

/-- **Two arms of one id are one** while the generation runs: both live disjuncts would hold the
full term-map authority. -/
theorem nodeCrashInv_agree (E : CoPset) (γ : RaftNames) (id : w64) (x y : CrashNames) :
    ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ nodeCrashInv γ id x -∗ nodeCrashInv γ id y ={E}=∗ notCrashed ∗ ⌜x = y⌝ := by
  intro HE
  iintro Hnc #Hx #Hy
  by_cases hxy : x = y
  · imodintro; iframe Hnc; ipureintro; exact hxy
  have hl : x.toList ≠ y.toList := fun h => hxy (CrashNames.toList_inj h)
  have hdis := ndot_ne_disjoint (crashNs γ id) hl
  have Hx' : (↑(crashN γ id x) : CoPset) ⊆ E := fun p hp => HE p (crashN_sub γ id x p hp)
  have Hy' : (↑(crashN γ id y) : CoPset) ⊆ E \ ↑(crashN γ id x) := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨HE p (crashN_sub γ id y p hp), fun h => hdis p ⟨h, hp⟩⟩
  unfold nodeCrashInv
  imod inv_acc (E := E) Hx' $$ Hx with ⟨Hix, -⟩
  imod inv_acc (E := E \ ↑(crashN γ id x)) Hy' $$ Hy with ⟨Hiy, -⟩
  icases Hix with (>Hlx | ⟨>Hc, -⟩)
  · icases Hiy with (>Hly | ⟨>Hc, -⟩)
    · iexfalso
      unfold crashLeft leadPiece
      icases Hlx with ⟨%γs, %V, %g, %Hs, -, -, -, -, ⟨%m, %γm, %Hm, -, Ha, -⟩, -, -, -⟩
      icases Hly with ⟨%γs', %V', %g', %Hs', -, -, -, -, ⟨%m', %γm', %Hm', -, Ha', -⟩, -, -, -⟩
      rw [Hm] at Hm'; cases Hm'
      icases ghostMapAuth_valid_2 _ _ _ _ _ $$ Ha Ha' with %H
      exact absurd H.1 (Qp_one_add_not_le _)
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc

/-- A lens on the crash invariant's live disjunct: one piece out, and back. -/
def CrashLens (γ : RaftNames) (id : w64) (P : CrashNames → IProp GF) : Prop :=
  ∀ x, crashLeft (GF := GF) γ id x ⊢ P x ∗ (P x -∗ crashLeft γ id x)

theorem crashLens_t (γ : RaftNames) (id : w64) :
    CrashLens (GF := GF) γ id (fun x => leadPiece (A := TermRec) γ id x.t γ.reTerms) := by
  intro x; unfold crashLeft
  iintro ⟨%γs, %V, %g, %Hs, H1, H2, H3, H4, Ht, Hw, Hl, Hq⟩
  iframe Ht
  iintro Ht
  iexists γs, V, g
  iframe
  ipureintro; exact Hs

theorem crashLens_w (γ : RaftNames) (id : w64) :
    CrashLens (GF := GF) γ id (fun x => leadPiece (A := GSet w64) γ id x.w γ.reWins) := by
  intro x; unfold crashLeft
  iintro ⟨%γs, %V, %g, %Hs, H1, H2, H3, H4, Ht, Hw, Hl, Hq⟩
  iframe Hw
  iintro Hw
  iexists γs, V, g
  iframe
  ipureintro; exact Hs

theorem crashLens_l (γ : RaftNames) (id : w64) :
    CrashLens (GF := GF) γ id (fun x => leadPiece (A := GName) γ id x.l γ.reLcm) := by
  intro x; unfold crashLeft
  iintro ⟨%γs, %V, %g, %Hs, H1, H2, H3, H4, Ht, Hw, Hl, Hq⟩
  iframe Hl
  iintro Hl
  iexists γs, V, g
  iframe
  ipureintro; exact Hs

theorem crashLens_q (γ : RaftNames) (id : w64) :
    CrashLens (GF := GF) γ id (fun x => leadPiece (A := GName) γ id x.q γ.reRdq) := by
  intro x; unfold crashLeft
  iintro ⟨%γs, %V, %g, %Hs, H1, H2, H3, H4, Ht, Hw, Hl, Hq⟩
  iframe Hq
  iintro Hq
  iexists γs, V, g
  iframe
  ipureintro; exact Hs

/-- The slot's half of the virtual maps `V`, with its view's other half. -/
def crashV (γ : RaftNames) (id : w64) (x : CrashNames) : IProp GF :=
  iprop(∃ (γs : SlotNames) (V : DurMaps), ⌜γ.reSlot !! id = some γs⌝ ∗
    ghostVar x.v (1 : Qp).half V ∗ ghostVar γs.1 (1 : Qp).half V)

theorem crashLens_v (γ : RaftNames) (id : w64) : CrashLens (GF := GF) γ id (crashV γ id) := by
  intro x; unfold crashLeft crashV
  iintro ⟨%γs, %V, %g, %Hs, H1, H2, H3, H4, Ht, Hw, Hl, Hq⟩
  isplitl [H1 H2]
  · iexists γs, V; iframe; ipureintro; exact Hs
  iintro ⟨%γs', %V', %Hs', H1, H2⟩
  rw [Hs] at Hs'; cases Hs'
  iexists γs, V', g
  iframe
  ipureintro; exact Hs

/-- The generation, with its view's other half. -/
def crashG (γ : RaftNames) (id : w64) (x : CrashNames) : IProp GF :=
  iprop(∃ g : Nat, ghostVar x.g (1 : Qp).half g ∗ slotLive γ id 1 g)

theorem crashLens_g (γ : RaftNames) (id : w64) : CrashLens (GF := GF) γ id (crashG γ id) := by
  intro x; unfold crashLeft crashG
  iintro ⟨%γs, %V, %g, %Hs, H1, H2, H3, H4, Ht, Hw, Hl, Hq⟩
  isplitl [H3 H4]
  · iexists g; iframe
  iintro ⟨%g', H3, H4⟩
  iexists γs, V, g'
  iframe
  ipureintro; exact Hs

/-- **Inserting a key into a leader-side map held in the crash invariant** (the win's inserts), at
its view: the authority and the view move together, the new key's fragment out. -/
theorem cview_insert {A : Type} [Pos.Countable A] (E : CoPset) (γ : RaftNames) (id : w64)
    (sel : CrashNames → GName) (names : GMap w64 GName)
    (hlens : CrashLens (GF := GF) γ id (fun x => leadPiece (A := A) γ id (sel x) names))
    (m : GMap w64 A) (γm : GName) (t : w64) (a : A) :
    ↑(crashNs γ id) ⊆ E → names !! id = some γm → m !! t = none →
    ⊢ notCrashed -∗ cview γ id sel (1 : Qp).half m -∗ campKey γ id t ={E}=∗
      notCrashed ∗ cview γ id sel (1 : Qp).half (<[t := a]> m) ∗ t ↪[γm]□ a := by
  intro HE Hγm Hfree
  unfold cview
  iintro Hnc ⟨%x, #Hinv, Hv⟩ #Hck
  iapply nodeCrashInv_acc E γ id x _ HE $$ Hnc Hinv
  iintro Hl
  icases hlens x $$ Hl with ⟨Hp, Hback⟩
  unfold leadPiece
  icases Hp with ⟨%m0, %γm0, %Hn, Hv0, Ha, #Hf⟩
  rw [Hγm] at Hn; cases Hn
  icases ghostVar_agree _ _ _ _ _ $$ Hv Hv0 with %Hm
  subst Hm
  imod ghost_map_insert_persist t a Hfree $$ Ha with ⟨Ha, #Hnew⟩
  imod ghostVar_update_halves (<[t := a]> m) (sel x) _ _ $$ Hv Hv0 with ⟨Hv, Hv0⟩
  imodintro
  isplitr [Hv]
  · iapply Hback
    iexists (<[t := a]> m), γm
    iframe Hv0 Ha
    isplitr; · ipureintro; exact Hγm
    iapply (BigSepM.bigSepM_insert (Φ := fun k a => iprop(k ↪[γm]□ a ∗ campKey γ id k)) Hfree).2
    iframe Hnew Hck Hf
  iframe Hnew
  iexists x
  iframe Hinv Hv

/-- **Using a leader-side map's authority, read only** (a trace line's freshness check, the traced
win's): the authority lent to `f` and given back, at the view's contents. -/
theorem cview_auth_use {A : Type} [Pos.Countable A] (E : CoPset) (γ : RaftNames) (id : w64)
    (sel : CrashNames → GName) (names : GMap w64 GName)
    (hlens : CrashLens (GF := GF) γ id (fun x => leadPiece (A := A) γ id (sel x) names))
    (m : GMap w64 A) (γm : GName) (P Q : IProp GF) :
    ↑(crashNs γ id) ⊆ E → names !! id = some γm →
    ⊢ notCrashed -∗ cview γ id sel (1 : Qp).half m -∗ P -∗
      (ghostMapAuth γm 1 m -∗ P -∗ ghostMapAuth γm 1 m ∗ Q) ={E}=∗
      notCrashed ∗ cview γ id sel (1 : Qp).half m ∗ Q := by
  intro HE Hγm
  unfold cview
  iintro Hnc ⟨%x, #Hinv, Hv⟩ HP Hf
  imod nodeCrashInv_acc E γ id x iprop(ghostVar (sel x) (1 : Qp).half m ∗ Q) HE
    $$ Hnc Hinv [Hv HP Hf] with ⟨Hnc, Hv, HQ⟩
  · iintro Hl
    icases hlens x $$ Hl with ⟨Hp, Hback⟩
    unfold leadPiece
    icases Hp with ⟨%m0, %γm0, %Hn, Hv0, Ha, #Hfr⟩
    rw [Hγm] at Hn; cases Hn
    icases ghostVar_agree _ _ _ _ _ $$ Hv Hv0 with %Hm
    subst Hm
    icases Hf $$ Ha HP with ⟨Ha, HQ⟩
    imodintro
    iframe Hv HQ
    iapply Hback
    iexists m, γm
    iframe Hv0 Ha Hfr
    ipureintro; exact Hγm
  imodintro
  iframe Hnc HQ
  iexists x
  iframe Hinv Hv

/-- **A pure fact of a leader-side map's authority** (`cview_auth_use`, the fact read out). -/
theorem cview_auth_pure {A : Type} [Pos.Countable A] (E : CoPset) (γ : RaftNames) (id : w64)
    (sel : CrashNames → GName) (names : GMap w64 GName)
    (hlens : CrashLens (GF := GF) γ id (fun x => leadPiece (A := A) γ id (sel x) names))
    (m : GMap w64 A) (γm : GName) (P : IProp GF) (φ : Prop)
    (h : (ghostMapAuth γm 1 m ∗ P : IProp GF) ⊢ ⌜φ⌝) :
    ↑(crashNs γ id) ⊆ E → names !! id = some γm →
    ⊢ notCrashed -∗ cview γ id sel (1 : Qp).half m -∗ P ={E}=∗
      notCrashed ∗ cview γ id sel (1 : Qp).half m ∗ P ∗ ⌜φ⌝ := by
  intro HE Hγm
  iintro Hnc Hv HP
  iapply cview_auth_use E γ id sel names hlens m γm P iprop(P ∗ ⌜φ⌝) HE Hγm $$ Hnc Hv HP
  iintro Ha HP
  icases persistent_entails_right h $$ [Ha HP] with ⟨%Hφ, Ha, HP⟩
  · iframe Ha HP
  iframe Ha HP
  ipureintro; exact Hφ

def lcmOwn (γ : RaftNames) (id : w64) (s : PState) : IProp GF :=
  iprop(∃ γl, ∃ (lcm : GMap w64 GName), ⌜γ.reLcm !! id = some γl⌝ ∗
    cview γ id CrashNames.l (1 : Qp).half lcm ∗ ([∗map] t ↦ γc ∈ lcm, t ↪[γl]□ γc ∗ campKey γ id t) ∗
    ⌜LcmOk lcm s⌝ ∗ lcmLead s lcm)

/-- Across a step: a leader stays one only within its term, leaves a term only for a
higher one, and the commit index does not move back. -/
theorem lcmOwn_mono' (γ : RaftNames) (id : w64) (s s' : PState) :
    (s'.role = .leader → s.role = .leader ∧ s'.term = s.term) →
    uint.Z s.term ≤ uint.Z s'.term →
    uint.Z s.commit ≤ uint.Z s'.commit →
    (s'.role = .candidate → s.role = .candidate ∨ uint.Z s.term < uint.Z s'.term) →
    lcmOwn (GF := GF) γ id s ⊢ lcmOwn γ id s' := by
  intro Hlead Hle Hcm Hcand
  unfold lcmOwn
  iintro ⟨%γl, %lcm, %Hγl, Ha, #Hf, %Hok, Hl⟩
  iexists γl, lcm
  iframe Ha Hf
  isplitr; · ipureintro; exact Hγl
  isplitr
  · ipureintro
    intro t Ht
    rcases Hok t Ht with Hlt | ⟨rfl, Hr⟩
    · left; omega
    · by_cases Hlt : uint.Z s.term < uint.Z s'.term
      · left; exact Hlt
      · right
        refine ⟨uint_Z_inj.mp (by omega), fun hc => ?_⟩
        rcases Hcand hc with h | h
        · exact Hr h
        · exact Hlt h
  by_cases Hr' : s'.role = .leader
  · obtain ⟨Hr, Hte⟩ := Hlead Hr'
    rw [lcmLead_leader s lcm Hr, lcmLead_leader s' lcm Hr', Hte]
    icases Hl with ⟨%γc, %c, %Hc, Hac, %Hcle⟩
    iexists γc, c
    iframe Hac
    ipureintro
    refine ⟨Hc, ?_⟩
    have := uint_nat_le_of_Z_le Hcm
    omega
  · rw [lcmLead_nl s' lcm Hr']
    ipureintro; trivial

/-- `lcmOwn_mono'`, with the premise (unused since 2026-10-14, stage B5: a leader may step
down at its term) that a leader leaves its term only for a higher one. -/
theorem lcmOwn_mono (γ : RaftNames) (id : w64) (s s' : PState) :
    (s'.role = .leader → s.role = .leader ∧ s'.term = s.term) →
    (s'.role ≠ .leader → s.role = .leader → uint.Z s.term < uint.Z s'.term) →
    uint.Z s.term ≤ uint.Z s'.term →
    uint.Z s.commit ≤ uint.Z s'.commit →
    (s'.role = .candidate → s.role = .candidate ∨ uint.Z s.term < uint.Z s'.term) →
    lcmOwn (GF := GF) γ id s ⊢ lcmOwn γ id s' :=
  fun Hlead _ Hle Hcm Hcand => lcmOwn_mono' γ id s s' Hlead Hle Hcm Hcand

/-- A candidate that wins its term allocates the term's lower bound, at its commit
index. -/
theorem lcmOwn_win (E : CoPset) (γ : RaftNames) (id : w64) (s s' : PState) :
    ↑(crashNs γ id) ⊆ E →
    s.role = .candidate → s'.role = .leader → s'.term = s.term →
    uint.Z s.commit ≤ uint.Z s'.commit →
    ⊢ notCrashed -∗ campKey (GF := GF) γ id s.term ∗ lcmOwn γ id s ={E}=∗ notCrashed ∗ lcmOwn γ id s' := by
  intro HE Hr Hr' Hte Hcm
  unfold lcmOwn
  iintro Hnc ⟨#Hck, %γl, %lcm, %Hγl, Ha, #Hf, %Hok, -⟩
  have Hfree : lcm !! s.term = none := by
    cases h : lcm !! s.term with
    | none => rfl
    | some _ =>
      rcases Hok s.term (by simp [h]) with Hlt | ⟨-, Hl⟩
      · omega
      · exact absurd Hr Hl
  imod mono_nat_own_alloc (GF := GF) (uint.nat s.commit) with ⟨%γc, Hac, -⟩
  imod cview_insert E γ id CrashNames.l γ.reLcm (crashLens_l γ id) lcm γl s.term γc HE Hγl Hfree
    $$ Hnc Ha Hck with ⟨Hnc, Ha, #Hfc⟩
  imodintro
  iframe Hnc
  iexists γl, (<[s.term := γc]> lcm)
  iframe Ha
  isplitr; · ipureintro; exact Hγl
  isplitr
  · iapply (BigSepM.bigSepM_insert (Φ := fun t γc => iprop(t ↪[γl]□ γc ∗ campKey γ id t)) Hfree).2
    isplitr; · iframe Hfc Hck
    iexact Hf
  isplitr
  · ipureintro
    intro t Ht
    by_cases Htt : s.term = t
    · subst Htt; right; exact ⟨Hte.symm, by rw [Hr']; decide⟩
    · rw [GMap.lookup_insert_ne _ _ Htt] at Ht
      rcases Hok t Ht with Hlt | ⟨rfl, Hl⟩
      · left; rw [Hte]; exact Hlt
      · exact absurd Hr Hl
  rw [lcmLead_leader s' _ Hr', Hte]
  iexists γc, uint.nat s.commit
  iframe Hac
  ipureintro
  refine ⟨by simp, uint_nat_le_of_Z_le Hcm⟩

/-- A leader's commit moving up to `n`: the lower bound follows, and gives `cmtLb`. -/
theorem lcmOwn_commit (γ : RaftNames) (id : w64) (s s' : PState) (n : w64) :
    s.role = .leader → s'.role = .leader → s'.term = s.term → s'.commit = n →
    uint.Z s.commit ≤ uint.Z n →
    lcmOwn (GF := GF) γ id s ⊢ |==> (lcmOwn γ id s' ∗ cmtLb γ id s.term n) := by
  intro Hr Hr' Hte Hc Hle
  unfold lcmOwn
  iintro ⟨%γl, %lcm, %Hγl, Ha, #Hf, %Hok, Hl⟩
  rw [lcmLead_leader s lcm Hr]
  icases Hl with ⟨%γc, %c, %Hγc, Hac, %Hcle⟩
  have Hcn : c ≤ uint.nat n := by have := uint_nat_le_of_Z_le Hle; omega
  ihave Hup := mono_nat_own_update (GF := GF) (γ := γc) (n := c) (uint.nat n) Hcn $$ Hac
  imod Hup with ⟨Hac, #Hlb⟩
  ihave ⟨#Hfc, -⟩ := BigSepM.bigSepM_lookup (Φ := fun t γc => iprop(t ↪[γl]□ γc ∗ campKey γ id t)) Hγc $$ Hf
  imodintro
  isplitl [Ha Hac]
  · iexists γl, lcm
    iframe Ha Hf
    isplitr; · ipureintro; exact Hγl
    isplitr
    · ipureintro
      intro t Ht
      rcases Hok t Ht with Hlt | ⟨rfl, -⟩
      · left; rw [Hte]; exact Hlt
      · right; exact ⟨Hte.symm, by rw [Hr']; decide⟩
    rw [lcmLead_leader s' lcm Hr', Hte]
    iexists γc, uint.nat n
    iframe Hac
    ipureintro
    exact ⟨Hγc, by rw [Hc]; exact Nat.le_refl _⟩
  · unfold cmtLb
    iexists γl, γc
    iframe Hfc Hlb
    ipureintro; exact Hγl

/-- `lcmOwn_bound`, keeping the lower bounds. -/
theorem lcmOwn_bound_keep (γ : RaftNames) (id : w64) (s : PState) (n : w64) :
    s.role = .leader →
    ⊢ lcmOwn (GF := GF) γ id s -∗ cmtLb γ id s.term n -∗
      lcmOwn γ id s ∗ ⌜uint.Z n ≤ uint.Z s.commit⌝ := by
  intro Hr
  unfold lcmOwn cmtLb
  iintro ⟨%γl, %lcm, %Hγl, Ha, #Hf, %Hok, Hl⟩ ⟨%γl', %γc', %Hγl', #Hfc', #Hlb⟩
  rw [Hγl] at Hγl'; cases Hγl'
  rw [lcmLead_leader s lcm Hr]
  icases Hl with ⟨%γc, %c, %Hγc, Hac, %Hcle⟩
  ihave ⟨#Hfc, -⟩ := BigSepM.bigSepM_lookup (Φ := fun t γc => iprop(t ↪[γl]□ γc ∗ campKey γ id t)) Hγc $$ Hf
  icases ghostMapElem_agree $$ Hfc Hfc' with %Heq
  subst Heq
  ihave %Hv := monoNatLbOwn_valid γc 1 c (uint.nat n) $$ Hac Hlb
  isplitl
  · iexists γl, lcm
    iframe Ha Hf
    isplitr; · ipureintro; exact Hγl
    isplitr; · ipureintro; exact Hok
    rw [lcmLead_leader s lcm Hr]
    iexists γc, c
    iframe Hac
    ipureintro; exact ⟨Hγc, Hcle⟩
  ipureintro
  have h1 : (uint.nat n : Int) = uint.Z n := by simp [uint.nat, uint.Z]
  have h2 : (uint.nat s.commit : Int) = uint.Z s.commit := by simp [uint.nat, uint.Z]
  have h3 : (uint.nat n : Int) ≤ c := by exact_mod_cast Hv.2
  have h4 : (c : Int) ≤ uint.nat s.commit := by exact_mod_cast Hcle
  omega

end crash

/-! ### The read-index ghost state of a node (2026-10-12, notes/decisions.md, "Read-index")

`rdOwn γ id s` is about `s.rd`, the read state the protocol reads off the node:
- `reRdq`'s map `term ↦ γq` of the registries of the terms it led (keys as `TermsOk`'s);
- while it leads, the registry of its term: the records (`RqRec`) of every request it
  queued in the term, each with its `rqRecOk`; the queue is the registry's tail past
  `confirmed`, each request's index and context its record's; every acknowledgement in
  `acks` is a position its voter acknowledged (`HbAckOk`); and the credits the requests
  brought, as many as records (which bounds the positions);
- a non-leader's read-only object is the fresh one;
- each `ReadState` read at least its context's log (`readOk`);
- each pending request a created context and a credit;
- one credit per `MsgReadIndex` in the outbox;
- the credits' invariant. -/

/-- The read credits' invariant's namespace: beside the commit invariant's halves, in the cluster's
(2026-10-27; until then `nroot .@ "raft_read_credits"`). -/
def rdCredN (γ : RaftNames) : Namespace := raftN γ .@ "read_credits"

/-- The read credits' invariant, inside a ghost step (the commit invariant's registry half
open, 2026-10-14, stage R). -/
theorem rdCredN_sub {γ : RaftNames} : (↑(rdCredN γ) : CoPset) ⊆ ⊤ \ ↑(raftRegN γ) :=
  mask_ndot_ne' (raftN γ) "read_credits" "reg" (by decide)

/-- `n` read credits. -/
def rdCred (γ : RaftNames) (n : Nat) : IProp GF :=
  own γ.reRdCred (◯ n : Auth Nat)

/-- The credits handed out are fewer than `2^64 - 1`. -/
def rdCredInv (γ : RaftNames) : IProp GF :=
  inv (rdCredN γ) iprop(∃ B : Nat, own γ.reRdCred (● B : Auth Nat) ∗ ⌜B < 2 ^ 64 - 1⌝)

instance rdCredInv_persistent (γ : RaftNames) : Persistent (rdCredInv (GF := GF) γ) := by
  unfold rdCredInv; infer_instance

theorem rdCred_split (γ : RaftNames) (a b : Nat) :
    rdCred (GF := GF) γ (a + b) ⊣⊢ rdCred γ a ∗ rdCred γ b := by
  unfold rdCred
  rw [show (◯ (a + b) : Auth Nat) = (◯ a) • (◯ b) from Auth.frag_op]
  exact own_op γ.reRdCred _ _

/-- No read credit. -/
theorem rdCred_zero_upd (γ : RaftNames) : ⊢ |==> rdCred (GF := GF) γ 0 := by
  unfold rdCred
  exact own_unit _

/-- The credits handed out are fewer than `2^64 - 1`. -/
theorem rdCred_bound (γ : RaftNames) (n : Nat) (E : CoPset) (HE : ↑(rdCredN γ) ⊆ E) :
    ⊢ rdCredInv (GF := GF) γ -∗ rdCred γ n ={E}=∗ rdCred γ n ∗ ⌜n < 2 ^ 64 - 1⌝ := by
  iintro #Hinv Hcr
  unfold rdCredInv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%B, HB, %Hb⟩
  unfold rdCred
  icombine HB Hcr gives %Hv
  have Hle : n ≤ B := by
    obtain ⟨z, hz⟩ := (Auth.auth_both_valid_discrete.mp Hv).1
    have : B = n + z := hz
    omega
  imod Hclose $$ [HB] with -
  · inext
    iexists B
    iframe HB
    ipureintro; exact Hb
  imodintro
  iframe Hcr
  ipureintro; omega

theorem HbAckOk_app (v : w64) (q : Nat) (recs more : List RqRec) :
    HbAckOk v q recs → HbAckOk v q (recs ++ more) := by
  intro ⟨h1, h2⟩
  refine ⟨by simp; omega, ?_⟩
  rw [List.take_append_of_le_length h1]
  exact h2

theorem HbAckOk_le (v : w64) (q q' : Nat) (recs : List RqRec) :
    q' ≤ q → HbAckOk v q recs → HbAckOk v q' recs := by
  intro hle ⟨h1, h2⟩
  refine ⟨by omega, fun r hr => h2 r ?_⟩
  exact (List.take_subset_take_left _ hle) hr

theorem HbAckOk_w64Max (v x y : w64) (recs : List RqRec) :
    HbAckOk v (uint.nat x) recs → HbAckOk v (uint.nat y) recs →
    HbAckOk v (uint.nat (w64Max x y)) recs := by
  intro hx hy; unfold w64Max; split <;> assumption

theorem HbAckOk_zero (v : w64) (recs : List RqRec) : HbAckOk v 0 recs :=
  ⟨Nat.zero_le _, fun r hr => by simp at hr⟩

/-- What a confirmed request's answer needs (2026-10-13): its entry, whose bytes `c` (the
context) the index reads (`readOk`). -/
def respFacts (γ : RaftNames) (q : ReadReq) : IProp GF :=
  iprop(∃ e c, ⌜q.ents = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readOk γ c q.index)

instance respFacts_persistent (γ : RaftNames) (q : ReadReq) :
    Persistent (respFacts (GF := GF) γ q) := by
  unfold respFacts; infer_instance

/-- How many read-index requests a list of messages holds. -/
def rdCount (ms : List Msg) : Nat := ms.countP (fun m => decide (m.ty = .readIndex))

theorem rdCount_append (a b : List Msg) : rdCount (a ++ b) = rdCount a + rdCount b := by
  unfold rdCount; exact List.countP_append

theorem rdCount_singleton (m : Msg) : rdCount [m] = if m.ty = .readIndex then 1 else 0 := by
  unfold rdCount; by_cases h : m.ty = .readIndex <;> simp [h]

section crash2
variable [CrashGS GF]

/-- A `ReadState` handed out (2026-10-13): its context holds the bytes `c` (D6: the context
is its bytes; until then a slice proposed holding `c`), and its index is at least the log `c`
was created knowing (`readOk`). -/
def readStateRaw (γ : RaftNames) (st : ReadStateM) : IProp GF :=
  iprop(∃ c, ⌜st.RequestCtx' = c⌝ ∗ readOk γ c st.Index')

instance readStateRaw_persistent (γ : RaftNames) (st : ReadStateM) :
    Persistent (readStateRaw (GF := GF) γ st) := by
  unfold readStateRaw; infer_instance

def rdLead (γ : RaftNames) (s : PState) (rqm : GMap w64 GName) : IProp GF :=
  match s.role with
  | .leader => iprop(∃ γq, ∃ (recs : List RqRec), ⌜rqm !! s.term = some γq⌝ ∗
      monoListAuthOwn γq 1 recs ∗
      ([∗list] r ∈ recs, rqRecOk γ s.term r) ∗
      ⌜recs.length = uint.nat s.rd.ro.confirmed + s.rd.ro.pending.length⌝ ∗
      ([∗list] k ↦ q ∈ s.rd.ro.pending, ∃ r e,
         ⌜recs[uint.nat s.rd.ro.confirmed + k]? = some r ∧ q.index = r.1.2 ∧ q.ents = [e]⌝ ∗
         ⌜e.Data' = r.1.1⌝) ∗
      ⌜∀ v a, s.rd.ro.acks !! v = some a → HbAckOk v (uint.nat a) recs⌝ ∗
      rdCred γ recs.length)
  | _ => iprop(⌜s.rd.ro = ⟨[], ∅, W64 0⟩⌝)

theorem rdLead_nl (γ : RaftNames) (s : PState) (rqm : GMap w64 GName) (h : s.role ≠ .leader) :
    rdLead (GF := GF) γ s rqm = iprop(⌜s.rd.ro = ⟨[], ∅, W64 0⟩⌝) := by
  unfold rdLead; split
  · contradiction
  · rfl

def rdOwn (γ : RaftNames) (id : w64) (s : PState) : IProp GF :=
  iprop(∃ γl, ∃ (rqm : GMap w64 GName), ⌜γ.reRdq !! id = some γl⌝ ∗
    cview γ id CrashNames.q (1 : Qp).half rqm ∗ ([∗map] t ↦ γq ∈ rqm, t ↪[γl]□ γq ∗ campKey γ id t) ∗
    ⌜LcmOk rqm s⌝ ∗ rdLead γ s rqm ∗
    ([∗list] st ∈ s.rd.states, readStateRaw γ st) ∗
    ([∗list] p ∈ s.rd.pend, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) ∗
    rdCred γ (s.rd.pend.length + rdCount s.outbox) ∗
    rdCredInv γ ∗
    -- (2026-10-19, D21 M6) the tickets of the outbox's proposals (`msgTks`)
    msgsTks γ s.outbox)

/-- Across a step that touches no read state: a leader stays one only within its term and
read state, a non-leader's read-only object is the fresh one, a leader leaves its term only
for a higher one, the `ReadState`s and pending requests are kept, and the outbox holds no
more read-index requests. -/
theorem rdOwn_mono' (γ : RaftNames) (id : w64) (s s' : PState) :
    (s'.role = .leader → s.role = .leader ∧ s'.term = s.term ∧ s'.rd = s.rd) →
    (s'.role ≠ .leader →
       s'.rd.ro = ⟨[], ∅, W64 0⟩ ∨ (s.role ≠ .leader ∧ s'.rd.ro = s.rd.ro)) →
    uint.Z s.term ≤ uint.Z s'.term →
    s'.rd.states = s.rd.states → s'.rd.pend = s.rd.pend →
    rdCount s'.outbox ≤ rdCount s.outbox →
    -- (2026-10-19, D21 M6) no proposal added to the outbox
    (propsOf s'.outbox).Subperm (propsOf s.outbox) →
    (s'.role = .candidate → s.role = .candidate ∨ uint.Z s.term < uint.Z s'.term) →
    rdOwn (GF := GF) γ id s ⊢ rdOwn γ id s' := by
  intro Hlead Hnl Hle Hst Hpd Hcnt Hpo Hcand
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩
  iexists γl, rqm
  iframe Ha Hf Hinv
  isplitr; · ipureintro; exact Hγl
  isplitr
  · ipureintro
    intro t Ht
    rcases Hok t Ht with Hlt | ⟨rfl, Hr⟩
    · left; omega
    · by_cases Hlt : uint.Z s.term < uint.Z s'.term
      · left; exact Hlt
      · right
        refine ⟨uint_Z_inj.mp (by omega), fun hc => ?_⟩
        rcases Hcand hc with h | h
        · exact Hr h
        · exact Hlt h
  isplitl [Hl]
  · by_cases Hr' : s'.role = .leader
    · obtain ⟨Hr, Hte, Hrd⟩ := Hlead Hr'
      unfold rdLead; rw [Hr, Hr', Hte, Hrd]
      iexact Hl
    · rw [rdLead_nl γ s' rqm Hr']
      rcases Hnl Hr' with H | ⟨Hr, H⟩
      · ipureintro; exact H
      · rw [rdLead_nl γ s rqm Hr]
        icases Hl with %H0
        ipureintro; rw [H]; exact H0
  rw [Hst, Hpd]
  iframe Hst0 Hpd0
  ihave Hcr := (rdCred_split γ (s.rd.pend.length + rdCount s'.outbox)
    (rdCount s.outbox - rdCount s'.outbox)).1 $$ [Hcr]
  · rw [show s.rd.pend.length + rdCount s'.outbox + (rdCount s.outbox - rdCount s'.outbox)
      = s.rd.pend.length + rdCount s.outbox by omega]
    iexact Hcr
  icases Hcr with ⟨Hcr, -⟩
  iframe Hcr
  iapply msgsTks_subperm γ s.outbox s'.outbox Hpo $$ Htk

/-- `rdOwn_mono'`, with the premise (unused since 2026-10-14, stage B5) that a leader leaves
its term only for a higher one. -/
theorem rdOwn_mono (γ : RaftNames) (id : w64) (s s' : PState) :
    (s'.role = .leader → s.role = .leader ∧ s'.term = s.term ∧ s'.rd = s.rd) →
    (s'.role ≠ .leader →
       s'.rd.ro = ⟨[], ∅, W64 0⟩ ∨ (s.role ≠ .leader ∧ s'.rd.ro = s.rd.ro)) →
    (s'.role ≠ .leader → s.role = .leader → uint.Z s.term < uint.Z s'.term) →
    uint.Z s.term ≤ uint.Z s'.term →
    s'.rd.states = s.rd.states → s'.rd.pend = s.rd.pend →
    rdCount s'.outbox ≤ rdCount s.outbox →
    (propsOf s'.outbox).Subperm (propsOf s.outbox) →
    (s'.role = .candidate → s.role = .candidate ∨ uint.Z s.term < uint.Z s'.term) →
    rdOwn (GF := GF) γ id s ⊢ rdOwn γ id s' :=
  fun Hlead Hnl _ Hle Hst Hpd Hcnt Hpo Hcand =>
    rdOwn_mono' γ id s s' Hlead Hnl Hle Hst Hpd Hcnt Hpo Hcand

/-- Winning: a registry for the term, empty, the read-only object fresh. -/
theorem rdOwn_win (E : CoPset) (γ : RaftNames) (id : w64) (s s' : PState) :
    ↑(crashNs γ id) ⊆ E →
    s.role = .candidate → s'.role = .leader → s'.term = s.term →
    s'.rd = rdNL s.rd → rdCount s'.outbox ≤ rdCount s.outbox →
    (propsOf s'.outbox).Subperm (propsOf s.outbox) →
    ⊢ notCrashed -∗ campKey (GF := GF) γ id s.term ∗ rdOwn γ id s ={E}=∗ notCrashed ∗ rdOwn γ id s' := by
  intro HE Hr Hr' Hte Hrd Hcnt Hpo
  unfold rdOwn
  iintro Hnc ⟨#Hck, %γl, %rqm, %Hγl, Ha, #Hf, %Hok, -, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩
  have Hfree : rqm !! s.term = none := by
    cases h : rqm !! s.term with
    | none => rfl
    | some _ =>
      rcases Hok s.term (by simp [h]) with Hlt | ⟨-, Hl⟩
      · omega
      · exact absurd Hr Hl
  imod mono_list_own_alloc (GF := GF) ([] : List RqRec) with ⟨%γq, Haq, -⟩
  imod cview_insert E γ id CrashNames.q γ.reRdq (crashLens_q γ id) rqm γl s.term γq HE Hγl Hfree
    $$ Hnc Ha Hck with ⟨Hnc, Ha, #Hfq⟩
  have Hpd : s'.rd.pend = s.rd.pend := by rw [Hrd]; rfl
  have Hst : s'.rd.states = s.rd.states := by rw [Hrd]; rfl
  ihave Hcr := (rdCred_split γ (s'.rd.pend.length + rdCount s'.outbox)
    (rdCount s.outbox - rdCount s'.outbox)).1 $$ [Hcr]
  · rw [Hpd, show s.rd.pend.length + rdCount s'.outbox + (rdCount s.outbox - rdCount s'.outbox)
      = s.rd.pend.length + rdCount s.outbox by omega]
    iexact Hcr
  icases Hcr with ⟨Hcr, Hcr0⟩
  ihave Hcr0 := (rdCred_split γ 0 (rdCount s.outbox - rdCount s'.outbox)).1 $$ [Hcr0]
  · rw [Nat.zero_add]; iexact Hcr0
  icases Hcr0 with ⟨Hz, -⟩
  imodintro
  iframe Hnc
  iexists γl, (<[s.term := γq]> rqm)
  iframe Ha Hinv Hcr
  isplitr; · ipureintro; exact Hγl
  isplitr
  · iapply (BigSepM.bigSepM_insert (Φ := fun t γc => iprop(t ↪[γl]□ γc ∗ campKey γ id t)) Hfree).2
    isplitr; · iframe Hfq Hck
    iexact Hf
  isplitr
  · ipureintro
    intro t Ht
    by_cases Htt : s.term = t
    · subst Htt; right; exact ⟨Hte.symm, by rw [Hr']; decide⟩
    · rw [GMap.lookup_insert_ne _ _ Htt] at Ht
      rcases Hok t Ht with Hlt | ⟨rfl, Hl⟩
      · left; rw [Hte]; exact Hlt
      · exact absurd Hr Hl
  isplitl [Haq Hz]
  · unfold rdLead
    rw [Hr']
    iexists γq, []
    isplitr
    · ipureintro; rw [Hte]; simp
    iframe Haq
    have Hro : s'.rd.ro = ⟨[], ∅, W64 0⟩ := by rw [Hrd]; rfl
    rw [Hro]
    isplitr; · iapply BigSepL.bigSepL_nil.2; iempintro
    isplitr; · ipureintro; rfl
    isplitr; · iapply BigSepL.bigSepL_nil.2; iempintro
    isplitr
    · ipureintro; intro v a h; simp at h
    · iexact Hz
  rw [Hst, Hpd]
  iframe Hst0 Hpd0
  iapply msgsTks_subperm γ s.outbox s'.outbox Hpo $$ Htk

/-- The `ReadState`s handed out: each `readStateRaw`, and the rest unchanged. -/
theorem rdOwn_takeReads (γ : RaftNames) (id : w64) (s : PState) :
    rdOwn (GF := GF) γ id s ⊢
      rdOwn γ id { s with rd := { s.rd with states := [] } } ∗
      [∗list] st ∈ s.rd.states, readStateRaw γ st := by
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩
  isplitl [Ha Hl Hcr Htk]
  · iexists γl, rqm
    isplitr; · ipureintro; exact Hγl
    isplitl [Ha]; · iexact Ha
    isplitr; · iexact Hf
    isplitr; · ipureintro; exact Hok
    isplitl [Hl]
    · rw [show rdLead (GF := GF) γ { s with rd := { s.rd with states := [] } } rqm =
        rdLead γ s rqm from rfl]
      iexact Hl
    isplitr; · iapply (BigSepL.bigSepL_nil).2; iempintro
    isplitr; · iexact Hpd0
    isplitl [Hcr]; · iexact Hcr
    iframe Hinv
    iexact Htk
  · iexact Hst0

/-- A step that changes only the outbox and the read state, not the read-only object:
`ReadState`s added, pending requests added (each with its facts and a credit), and
messages sent with as many credits as they hold read-index requests. -/
theorem rdOwn_update (γ : RaftNames) (id : w64) (s s' : PState) (sts : List ReadStateM)
    (ps : List (MessageM × List EntryM)) (ms : List Msg) :
    s'.role = s.role → s'.term = s.term → s'.rd.ro = s.rd.ro →
    s'.rd.states = s.rd.states ++ sts → s'.rd.pend = s.rd.pend ++ ps →
    s'.outbox = s.outbox ++ ms →
    -- (2026-10-19, D21 M6) no proposal sent
    (∀ m ∈ ms, m.ty ≠ .propose) →
    ⊢ rdOwn (GF := GF) γ id s -∗ ([∗list] st ∈ sts, readStateRaw γ st) -∗
      ([∗list] p ∈ ps, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) -∗
      rdCred γ (ps.length + rdCount ms) -∗
      rdOwn γ id s' := by
  intro Hr Ht Hro Hst Hpd Hout Hnp
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩ #Hsts #Hps Hcr'
  ihave Htk' : msgsTks γ ms $$ []
  · iapply msgsTks_noprop γ ms Hnp
  iexists γl, rqm
  isplitr; · ipureintro; exact Hγl
  isplitl [Ha]; · iexact Ha
  isplitr; · iexact Hf
  isplitr
  · ipureintro
    intro t Htt
    rw [Ht, Hr]; exact Hok t Htt
  isplitl [Hl]
  · have : rdLead (GF := GF) γ s' rqm = rdLead γ s rqm := by
      unfold rdLead; rw [Hr, Ht, Hro]
    rw [this]; iexact Hl
  isplitr
  · rw [Hst]
    iapply (BigSepL.bigSepL_append (Φ := fun _ st => readStateRaw (GF := GF) γ st)).2
    iframe Hst0 Hsts
  isplitr
  · rw [Hpd]
    iapply (BigSepL.bigSepL_append (Φ := fun _ (p : MessageM × List EntryM) => iprop(∃ e c Lc, ⌜p.2 = [e]⌝ ∗
      ⌜e.Data' = c⌝ ∗ readReq γ c Lc))).2
    iframe Hpd0 Hps
  isplitl [Hcr Hcr']
  · rw [Hpd, Hout, List.length_append, rdCount_append,
      show s.rd.pend.length + ps.length + (rdCount s.outbox + rdCount ms) =
        (s.rd.pend.length + rdCount s.outbox) + (ps.length + rdCount ms) by omega]
    iapply (rdCred_split γ _ _).2
    iframe Hcr Hcr'
  iframe Hinv
  rw [Hout]
  iapply (msgsTks_app γ _ _).2
  iframe Htk Htk'

/-- Messages sent with no read-index request (2026-10-19, D21 M6): their tickets join the
outbox's (a forwarded proposal's). -/
theorem rdOwn_send (γ : RaftNames) (id : w64) (s : PState) (ms : List Msg) (h : rdCount ms = 0) :
    ⊢ rdOwn (GF := GF) γ id s -∗ msgsTks γ ms -∗ rdOwn γ id (psendMsgs s ms) := by
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩ Htk'
  iexists γl, rqm
  isplitr; · ipureintro; exact Hγl
  isplitl [Ha]; · iexact Ha
  isplitr; · iexact Hf
  isplitr; · ipureintro; exact Hok
  isplitl [Hl]
  · rw [show rdLead (GF := GF) γ (psendMsgs s ms) rqm = rdLead γ s rqm from rfl]
    iexact Hl
  isplitr; · rw [show (psendMsgs s ms).rd = s.rd from rfl]; iexact Hst0
  isplitr; · rw [show (psendMsgs s ms).rd = s.rd from rfl]; iexact Hpd0
  isplitl [Hcr]
  · rw [show (psendMsgs s ms).rd.pend.length + rdCount (psendMsgs s ms).outbox =
        s.rd.pend.length + rdCount s.outbox by simp [psendMsgs, rdCount_append, h]]
    iexact Hcr
  iframe Hinv
  rw [show (psendMsgs s ms).outbox = s.outbox ++ ms from rfl]
  iapply (msgsTks_app γ _ _).2
  iframe Htk Htk'

/-- Messages leaving the outbox (`Ready`): their read credits go with them. -/
theorem rdOwn_drain (γ : RaftNames) (id : w64) (s : PState) (o' out : List Msg)
    (Hp : (o' ++ out).Perm s.outbox) :
    rdOwn (GF := GF) γ id s ⊢
      rdOwn γ id { s with outbox := o' } ∗ rdCred γ (rdCount s.outbox - rdCount o') ∗
        msgsTks γ out := by
  have h : rdCount o' ≤ rdCount s.outbox := by
    unfold rdCount; rw [← List.Perm.countP_eq _ Hp, List.countP_append]; omega
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩
  iunfold msgsTks at Htk
  ihave Htk := (BigSepL.bigSepL_perm (Φ := fun m => msgTks (GF := GF) γ m) Hp).2 $$ Htk
  icases (BigSepL.bigSepL_append (Φ := fun _ m => msgTks (GF := GF) γ m)).1 $$ Htk with ⟨Htk, Htk'⟩
  iunfold msgsTks
  iframe Htk'
  rw [show s.rd.pend.length + rdCount s.outbox =
      (s.rd.pend.length + rdCount o') + (rdCount s.outbox - rdCount o') by omega]
  icases (rdCred_split γ _ _).1 $$ Hcr with ⟨Hc1, Hc2⟩
  iframe Hc2
  iexists γl, rqm
  isplitr; · ipureintro; exact Hγl
  isplitl [Ha]; · iexact Ha
  isplitr; · iexact Hf
  isplitr; · ipureintro; exact Hok
  isplitl [Hl]
  · rw [show rdLead (GF := GF) γ { s with outbox := o' } rqm = rdLead γ s rqm from rfl]
    iexact Hl
  isplitr; · iexact Hst0
  isplitr; · iexact Hpd0
  isplitl [Hc1]; · iexact Hc1
  iframe Hinv
  iexact Htk

/-- The pending requests taken out, with their facts and credits. -/
theorem rdOwn_takePend (γ : RaftNames) (id : w64) (s : PState) :
    rdOwn (GF := GF) γ id s ⊢
      rdOwn γ id { s with rd := { s.rd with pend := [] } } ∗
      ([∗list] p ∈ s.rd.pend, ∃ e c Lc, ⌜p.2 = [e]⌝ ∗ ⌜e.Data' = c⌝ ∗ readReq γ c Lc) ∗
      rdCred γ s.rd.pend.length := by
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, Ha, #Hf, %Hok, Hl, #Hst0, #Hpd0, Hcr, #Hinv, Htk⟩
  icases (rdCred_split γ s.rd.pend.length (rdCount s.outbox)).1 $$ Hcr with ⟨Hc1, Hc2⟩
  iframe Hpd0 Hc1
  iexists γl, rqm
  isplitr; · ipureintro; exact Hγl
  isplitl [Ha]; · iexact Ha
  isplitr; · iexact Hf
  isplitr; · ipureintro; exact Hok
  isplitl [Hl]
  · rw [show rdLead (GF := GF) γ { s with rd := { s.rd with pend := [] } } rqm =
      rdLead γ s rqm from rfl]
    iexact Hl
  isplitr; · iexact Hst0
  isplitr; · iapply (BigSepL.bigSepL_nil).2; iempintro
  isplitl [Hc2]
  · rw [show ({ s with rd := { s.rd with pend := [] } } : PState).rd.pend.length +
        rdCount ({ s with rd := { s.rd with pend := [] } } : PState).outbox = rdCount s.outbox
      by simp]
    iexact Hc2
  iframe Hinv
  iexact Htk

/-- What the read-index code needs of a leader's read-only state (2026-10-13; `RdOk`):
its acknowledgements are positions its queue reaches, its requests and pending ones have
entries. -/
theorem rdOwn_rdFacts (γ : RaftNames) (id : w64) (s : PState) (Hr : s.role = .leader) :
    ⊢ rdOwn (GF := GF) γ id s -∗
      ⌜(∀ v a, s.rd.ro.acks !! v = some a →
          uint.nat a ≤ uint.nat s.rd.ro.confirmed + s.rd.ro.pending.length) ∧
        (∀ q ∈ s.rd.ro.pending, q.ents ≠ []) ∧ (∀ p ∈ s.rd.pend, p.2 ≠ [])⌝ := by
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, -, -, -, Hl, -, #Hpd0, -⟩
  unfold rdLead
  rw [Hr]
  icases Hl with ⟨%γq, %recs, %Hq, -, -, %Hlen, #Hpq, %Hacks, -⟩
  ihave Hp1 : ([∗list] k ↦ x ∈ s.rd.ro.pending, ⌜x.ents ≠ []⌝ : IProp GF) $$ []
  · iapply BigSepL.bigSepL_impl $$ Hpq
    imodintro
    iintro %k %x %Hk ⟨%r, %e, %H, -⟩
    ipureintro
    rw [H.2.2]; exact List.cons_ne_nil _ _
  ihave %Hp1' := BigSepL.bigSepL_pure_intro $$ Hp1
  ihave Hp2 : ([∗list] k ↦ x ∈ s.rd.pend, ⌜x.2 ≠ []⌝ : IProp GF) $$ []
  · iapply BigSepL.bigSepL_impl $$ Hpd0
    imodintro
    iintro %k %x %Hk ⟨%e, %c, %Lc, %H, -⟩
    ipureintro
    rw [H]; exact List.cons_ne_nil _ _
  ihave %Hp2' := BigSepL.bigSepL_pure_intro $$ Hp2
  ipureintro
  refine ⟨fun v a h => ?_, fun q hq => ?_, fun p hp => ?_⟩
  · have := (Hacks v a h).1; omega
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq; exact Hp1' k q hk
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp; exact Hp2' k p hk

/-- A heartbeat response's position, at the leader of its term: at most its queue's end. -/
theorem rdOwn_hbResp_pos (γ : RaftNames) (id : w64) (s : PState) (Hr : s.role = .leader)
    (recs0 : List RqRec) (q : w64) (Hq : uint.nat q ≤ recs0.length) :
    ⊢ rdOwn (GF := GF) γ id s -∗ rqLb γ id s.term recs0 -∗
      ⌜uint.nat q ≤ uint.nat s.rd.ro.confirmed + s.rd.ro.pending.length⌝ := by
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, -, #Hf, -, Hl, -⟩ #Hlb
  unfold rdLead
  rw [Hr]
  icases Hl with ⟨%γq, %recs, %Hq', Hauth, -, %Hlen, -⟩
  unfold rqLb
  icases Hlb with ⟨%γl', %γq'', %Hγl', #Hel, #Hlb⟩
  rw [Hγl] at Hγl'
  cases Hγl'
  -- the term's fragment, the node's own (2026-11-21: the authority is in the crash invariant)
  ihave ⟨#Hown, -⟩ := BigSepM.bigSepM_lookup (Φ := fun t γq => iprop(t ↪[γl]□ γq ∗ campKey γ id t)) Hq' $$ Hf
  icases ghostMapElem_agree _ _ _ _ _ _ $$ Hown Hel with %Hqq
  subst Hqq
  icases mono_list_auth_lb_valid $$ Hauth Hlb with %Hpre
  ipureintro
  have := Hpre.2.length_le
  omega

/-- A leader's registry, at least up to the end of its queue. -/
theorem rdOwn_regLb (γ : RaftNames) (id : w64) (s : PState) (Hr : s.role = .leader) :
    ⊢ rdOwn (GF := GF) γ id s -∗
      ∃ (recs : List RqRec), ⌜recs.length = uint.nat s.rd.ro.confirmed + s.rd.ro.pending.length⌝ ∗
        rqLb γ id s.term recs ∗ [∗list] r ∈ recs, rqRecOk γ s.term r := by
  unfold rdOwn
  iintro ⟨%γl, %rqm, %Hγl, -, #Hf, -, Hl, -⟩
  unfold rdLead
  rw [Hr]
  icases Hl with ⟨%γq, %recs, %Hq, Ha, #Hrs, %Hlen, -⟩
  iexists recs
  ihave #Hlb := monoListLbOwn_get $$ Ha
  ihave ⟨#Ht, -⟩ := BigSepM.bigSepM_lookup (Φ := fun t γq => iprop(t ↪[γl]□ γq ∗ campKey γ id t)) Hq $$ Hf
  isplitr; · ipureintro; exact Hlen
  isplitr
  · unfold rqLb
    iexists γl, γq
    isplitr
    · ipureintro; exact Hγl
    iframe Ht Hlb
  · iexact Hrs

/-- What a heartbeat of an allowed context carries. -/
theorem hbCtx_isMessage (γ : RaftNames) (id T : w64) (r : ReadOnly) (ctx : List w8)
    (recs : List RqRec) :
    HbCtxOk r ctx → recs.length = uint.nat r.confirmed + r.pending.length →
    ⊢ rqLb (GF := GF) γ id T recs -∗ ([∗list] x ∈ recs, rqRecOk γ T x) -∗
      (⌜ctx = []⌝ ∨ ∃ (q : w64) (recs : List RqRec),
         ⌜ctx = u64Le q ∧ uint.nat q ≤ recs.length⌝ ∗ rqLb γ id T recs ∗
         [∗list] x ∈ recs, rqRecOk γ T x) := by
  intro Hc Hlen
  iintro #Hlb #Hrs
  rcases Hc with H0 | ⟨q, Hq, Hle⟩
  · ileft; ipureintro; exact H0
  · iright
    iexists q, recs
    iframe Hlb Hrs
    ipureintro; exact ⟨Hq, by omega⟩

end crash2

/-- The terms a node has won: as `TermsOk`. -/
def WinsOk (wins : GMap w64 (GSet w64)) (s : PState) : Prop :=
  ∀ t, (wins !! t).isSome →
    uint.Z t < uint.Z s.term ∨
    (t = s.term ∧ s.role ≠ .candidate)

/-- A candidate has no acknowledgement of its term; a leader's of its term are within its log
(it acknowledges only its own entries then). What a leader that steps down at its term needs
(2026-10-14, stage B5: the non-leader's `acksOk`). -/
def LeadAcksOk (s : PState) (acks : GMap (w64 × w64) Unit) : Prop :=
  (s.role = .candidate → ∀ i, acks !! (s.term, i) = none) ∧
  (s.role = .leader → ∀ i, (acks !! (s.term, i)).isSome →
    uint.Z i ≤ plogLastIndexZ s.base s.log)

/-! ### Entered and pending promises (2026-10-31, durability stage I-1)

`notes/raft-durability-proof-plan.md`, I-1, as amended by its review 1 (R2-R9). A node's
**promises** are its votes, acknowledgements and campaign records. A promise is made in memory at
`Step` and **entered** when the client enters the batch it is in (`raft_enter`,
`Protocol/Enter.lean`): only then is its fragment (`isVote`, `isAcked`, `isCampK`, `isVlog`,
`voteEv`) minted, in the per-id authorities (`reVotes`, `reAcks`, `reCamp`, `reVlogs`, `reEvs`),
which therefore hold only entered promises, and `votesTbl`, `winTbl`, `committedJust` and Leader
Completeness keep their meaning.

- `DurMaps`: the five maps as pure values; `virt W π` applies the pending list `π` in order.
- `Prom`: one promise; `promJust γ id W p` (persistent) is what minting `p` after the state `W`
  needs, given the fragments of `W` (`durFrags`); `PromFresh` the freshness.
- The node's volatile half (`ownRaftGhost`) keeps the invariants over the virtual maps
  `virt V πc`, `V` the entered maps with the queued batch applied (the ghost variable `reSlot`'s
  first name, half in the slot invariant `slotInv`), `πc` the promises made since the last cut.
  Its outbox holds each message's facts outright or behind the fragments of the virtual maps
  (`outMsgOk`), with R9's conjunct for the latter.
- The durable half (`ownDurGhost γ id S`, `raftState`'s sealed body): half the authorities at the
  entered maps `E` (a quarter of `reVotes`), and the durable invariants at `S` (`durPers`).
- The slot (`slotInv`, permanent, at `slotN γ id`): the other half of the authorities, the entered
  fragments, the virtual maps' other half, the generation counter's half, the queue (at most one
  batch per generation, its promises' justifications and the durable invariants of its state).
- `raftIdSlot γ id`, the protocol part of `nodeVacant`: what a node's volatile half gives back at a
  stop (`raft_stop`) and takes at a restart (`raft_restart`): the leader-side authorities (R6),
  each key's campaign, the virtual maps' half, the generation's half and a free queue slot. -/

/-- No promise at all. -/
def DurMaps.empty : DurMaps := ⟨∅, ∅, ∅, ∅, []⟩

/-- `W'` extends `W`: every map is a supermap, the event history an extension. -/
def DurLe (W W' : DurMaps) : Prop :=
  (∀ t c, W.voted !! t = some c → W'.voted !! t = some c) ∧
  (∀ k, (W.acks !! k).isSome → (W'.acks !! k).isSome) ∧
  (∀ t x, W.camps !! t = some x → W'.camps !! t = some x) ∧
  (∀ n x, W.vlogs !! n = some x → W'.vlogs !! n = some x) ∧
  W.evs <+: W'.evs

/-- A promise made in memory: a vote in `T` for `c` knowing the term's leader iff `d`, with the
full log `Fv`; an acknowledgement `(T, i)`; a campaign record of `T` with the full log `F` and
commit index `k`. -/
inductive Prom where
  | vote (T c : w64) (d : Bool) (Fv : List EntryM)
  | ack (T i : w64)
  | camp (T : w64) (F : List EntryM) (k : w64)
  /-- (2026-11-24, the campaign map's closure) closing the campaign map's key `T`: no campaign
  record in `T`, for good (`campNone`, `isCampNone`); the cut makes it for the node's term. -/
  | close (T : w64)

instance Prom_countable : Pos.Countable Prom :=
  .ofInjective (fun
      | .vote T c d Fv => Pos.Countable.encode
          (Sum.inl (T, c, d, Fv) : (w64 × w64 × Bool × List EntryM) ⊕ ((w64 × w64) ⊕ ((w64 × List EntryM × w64) ⊕ w64)))
      | .ack T i => Pos.Countable.encode
          (Sum.inr (Sum.inl (T, i)) : (w64 × w64 × Bool × List EntryM) ⊕ ((w64 × w64) ⊕ ((w64 × List EntryM × w64) ⊕ w64)))
      | .camp T F k => Pos.Countable.encode
          (Sum.inr (Sum.inr (Sum.inl (T, F, k))) : (w64 × w64 × Bool × List EntryM) ⊕ ((w64 × w64) ⊕ ((w64 × List EntryM × w64) ⊕ w64)))
      | .close T => Pos.Countable.encode
          (Sum.inr (Sum.inr (Sum.inr T)) : (w64 × w64 × Bool × List EntryM) ⊕ ((w64 × w64) ⊕ ((w64 × List EntryM × w64) ⊕ w64))))
    (by
      rintro (⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | _) (⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | _) h <;>
        have h := Pos.encode_inj h <;> simp_all)

/-- The key a new vote-time log takes: past every key in use. -/
def vlogKey {V : Type} (m : GMap Nat V) : Nat := m.domList.foldr max 0 + 1

/-- Entering one promise into the maps. -/
def DurMaps.add (W : DurMaps) : Prom → DurMaps
  | .vote T c d Fv => DurMaps.mk (<[T := c]> W.voted) W.acks W.camps
      (<[vlogKey W.vlogs := ((T, d), Fv)]> W.vlogs) (W.evs ++ [Aev.vote T d Fv])
  | .ack T i => DurMaps.mk W.voted (<[(T, i) := ()]> W.acks) W.camps W.vlogs
      (W.evs ++ [Aev.ack T i])
  | .camp T F k => DurMaps.mk W.voted W.acks (<[T := (F, k)]> W.camps) W.vlogs W.evs
  | .close T => DurMaps.mk W.voted W.acks (<[T := campNone]> W.camps) W.vlogs W.evs

/-- The maps with the pending list applied in order. -/
def virt (W : DurMaps) (π : List Prom) : DurMaps := π.foldl DurMaps.add W

/-- A promise is new to the maps before it: a first vote or campaign record of its term (an
acknowledgement may repeat). -/
def PromFresh (W : DurMaps) : Prom → Prop
  | .vote T _ _ _ => W.voted !! T = none
  | .ack _ _ => True
  | .camp T _ _ => W.camps !! T = none
  | .close T => W.camps !! T = none

/-- Every promise of `π` is new to the maps before it. -/
def PromsFresh (W : DurMaps) (π : List Prom) : Prop :=
  ∀ (k : Nat) (p : Prom), π[k]? = some p → PromFresh (virt W (π.take k)) p

/-! #### The virtual maps' monotonicity (stage II helpers) -/

omit [GooseExts] in
private theorem foldr_max_ge (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.foldr]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A new vote-time log's key is free. -/
theorem vlogKey_fresh {V : Type} (m : GMap Nat V) : m !! vlogKey m = none := by
  cases h : m !! vlogKey m with
  | none => rfl
  | some _ =>
    have Hin := (GMap.mem_dom_list m (vlogKey m)).mpr (by rw [h]; rfl)
    have := foldr_max_ge _ _ Hin
    unfold vlogKey at this
    omega

theorem virt_nil (W : DurMaps) : virt W [] = W := rfl

theorem virt_cons (W : DurMaps) (p : Prom) (π : List Prom) :
    virt W (p :: π) = virt (W.add p) π := rfl

theorem virt_append (W : DurMaps) (π1 π2 : List Prom) :
    virt W (π1 ++ π2) = virt (virt W π1) π2 := by
  unfold virt; rw [List.foldl_append]

theorem virt_snoc (W : DurMaps) (π : List Prom) (p : Prom) :
    virt W (π ++ [p]) = (virt W π).add p := by
  rw [virt_append]; rfl

theorem DurLe_refl (W : DurMaps) : DurLe W W :=
  ⟨fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ h => h, List.prefix_refl _⟩

theorem DurLe_trans (W1 W2 W3 : DurMaps) : DurLe W1 W2 → DurLe W2 W3 → DurLe W1 W3 := by
  rintro ⟨a1, b1, c1, d1, e1⟩ ⟨a2, b2, c2, d2, e2⟩
  exact ⟨fun t c h => a2 t c (a1 t c h), fun k h => b2 k (b1 k h),
    fun t x h => c2 t x (c1 t x h), fun n x h => d2 n x (d1 n x h), e1.trans e2⟩

/-- Entering a fresh promise extends the maps. -/
theorem DurLe_add (W : DurMaps) (p : Prom) : PromFresh W p → DurLe W (W.add p) := by
  intro Hf
  cases p with
  | vote T c d Fv =>
    simp only [PromFresh] at Hf
    refine ⟨fun t c' h => ?_, fun _ h => h, fun _ _ h => h, fun n x h => ?_, List.prefix_append _ _⟩
    · have Ht : T ≠ t := by rintro rfl; rw [Hf] at h; cases h
      show (<[T := c]> W.voted) !! t = some c'
      rw [GMap.lookup_insert_ne _ _ Ht]; exact h
    · have Hn : vlogKey W.vlogs ≠ n := by
        rintro rfl; rw [vlogKey_fresh] at h; cases h
      show (<[vlogKey W.vlogs := ((T, d), Fv)]> W.vlogs) !! n = some x
      rw [GMap.lookup_insert_ne _ _ Hn]; exact h
  | ack T i =>
    refine ⟨fun _ _ h => h, fun k h => ?_, fun _ _ h => h, fun _ _ h => h, List.prefix_append _ _⟩
    show ((<[(T, i) := ()]> W.acks) !! k).isSome
    by_cases Hk : (T, i) = k
    · rw [Hk, GMap.lookup_insert_eq]; rfl
    · rw [GMap.lookup_insert_ne _ _ Hk]; exact h
  | camp T F k =>
    simp only [PromFresh] at Hf
    refine ⟨fun _ _ h => h, fun _ h => h, fun t x h => ?_, fun _ _ h => h, List.prefix_refl _⟩
    have Ht : T ≠ t := by rintro rfl; rw [Hf] at h; cases h
    show (<[T := (F, k)]> W.camps) !! t = some x
    rw [GMap.lookup_insert_ne _ _ Ht]; exact h
  | close T =>
    simp only [PromFresh] at Hf
    refine ⟨fun _ _ h => h, fun _ h => h, fun t x h => ?_, fun _ _ h => h, List.prefix_refl _⟩
    have Ht : T ≠ t := by rintro rfl; rw [Hf] at h; cases h
    show (<[T := campNone]> W.camps) !! t = some x
    rw [GMap.lookup_insert_ne _ _ Ht]; exact h

theorem PromsFresh_nil (W : DurMaps) : PromsFresh W [] := by
  intro k p h; simp at h

theorem PromsFresh_cons (W : DurMaps) (p : Prom) (π : List Prom) :
    PromsFresh W (p :: π) ↔ PromFresh W p ∧ PromsFresh (W.add p) π := by
  constructor
  · intro H
    refine ⟨H 0 p rfl, fun k q hq => ?_⟩
    have := H (k + 1) q (by simpa using hq)
    simpa [virt_cons] using this
  · rintro ⟨H0, H⟩ k q hq
    cases k with
    | zero => simp at hq; subst hq; exact H0
    | succ k =>
      have := H k q (by simpa using hq)
      simpa [virt_cons] using this

theorem PromsFresh_snoc (W : DurMaps) (π : List Prom) (p : Prom) :
    PromsFresh W π → PromFresh (virt W π) p → PromsFresh W (π ++ [p]) := by
  intro H Hp k q hq
  by_cases hk : k < π.length
  · rw [List.getElem?_append_left hk] at hq
    rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
    exact H k q hq
  · have hk' : k = π.length := by
      have := (List.getElem?_eq_some_iff.mp hq).1
      simp at this; omega
    subst hk'
    rw [List.getElem?_append_right (Nat.le_refl _)] at hq
    simp at hq; subst hq
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    exact Hp

/-- The pending list's maps extend the ones before it. -/
theorem DurLe_virt (W : DurMaps) (π : List Prom) : PromsFresh W π → DurLe W (virt W π) := by
  induction π generalizing W with
  | nil => intro _; exact DurLe_refl W
  | cons p π ih =>
    intro H
    obtain ⟨H0, H1⟩ := (PromsFresh_cons W p π).mp H
    rw [virt_cons]
    exact DurLe_trans _ _ _ (DurLe_add W p H0) (ih _ H1)

/-- A key with a vote (an acknowledgement) keeps one in any later maps, fresh or not. -/
theorem virt_voted_isSome (W : DurMaps) (π : List Prom) (t : w64) :
    (W.voted !! t).isSome → ((virt W π).voted !! t).isSome := by
  induction π generalizing W with
  | nil => exact id
  | cons p π ih =>
    intro H
    rw [virt_cons]
    apply ih
    cases p with
    | vote T c d Fv =>
      show ((<[T := c]> W.voted) !! t).isSome
      by_cases h : T = t
      · rw [h, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ h]; exact H
    | ack _ _ => exact H
    | camp _ _ _ => exact H
    | close _ => exact H

theorem virt_acks_isSome (W : DurMaps) (π : List Prom) (k : w64 × w64) :
    (W.acks !! k).isSome → ((virt W π).acks !! k).isSome := by
  induction π generalizing W with
  | nil => exact id
  | cons p π ih =>
    intro H
    rw [virt_cons]
    apply ih
    cases p with
    | vote _ _ _ _ => exact H
    | ack T i =>
      show ((<[(T, i) := ()]> W.acks) !! k).isSome
      by_cases h : (T, i) = k
      · rw [h, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ h]; exact H
    | camp _ _ _ => exact H
    | close _ => exact H

theorem virt_camps_isSome (W : DurMaps) (π : List Prom) (t : w64) :
    (W.camps !! t).isSome → ((virt W π).camps !! t).isSome := by
  induction π generalizing W with
  | nil => exact id
  | cons p π ih =>
    intro H
    rw [virt_cons]
    apply ih
    cases p with
    | vote _ _ _ _ => exact H
    | ack _ _ => exact H
    | camp T F k =>
      show ((<[T := (F, k)]> W.camps) !! t).isSome
      by_cases h : T = t
      · rw [h, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ h]; exact H
    | close T =>
      show ((<[T := campNone]> W.camps) !! t).isSome
      by_cases h : T = t
      · rw [h, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ h]; exact H

/-- (2026-11-24, the campaign map's closure) A campaign map entry's fragment: a campaign record
(`isCampK`), or the closed key (`campNone`, `isCampNone`). -/
def campFrag (γ : RaftNames) (id t : w64) (x : List EntryM × w64) : IProp GF :=
  iprop(isCampK γ id t x.1 x.2 ∨ (⌜x = campNone⌝ ∗ isCampNone γ id t))

instance campFrag_persistent (γ : RaftNames) (id t : w64) (x : List EntryM × w64) :
    Persistent (campFrag (GF := GF) γ id t x) := by
  unfold campFrag; infer_instance

instance campFrag_timeless (γ : RaftNames) (id t : w64) (x : List EntryM × w64) :
    Timeless (campFrag (GF := GF) γ id t x) := by
  unfold campFrag; infer_instance

/-- A real record's entry (not the closing value) is a campaign record. -/
theorem campFrag_campK (γ : RaftNames) (id t : w64) (x : List EntryM × w64) :
    x ≠ campNone → campFrag (GF := GF) γ id t x ⊢ isCampK γ id t x.1 x.2 := by
  intro hx
  unfold campFrag
  iintro (#H | ⟨%h, -⟩)
  · iexact H
  · exact absurd h hx

/-- The fragments of node `id`'s maps `W` (persistent): its votes, acknowledgements, campaign
records, vote-time logs and its event history's lower bound. What a message waiting for its
sender's promises to be entered needs (`outMsgOk`), and what *enter* gives. -/
def durFrags (γ : RaftNames) (id : w64) (W : DurMaps) : IProp GF :=
  iprop(([∗map] t ↦ c ∈ W.voted, isVote γ id t c) ∗
    ([∗map] k ↦ _u ∈ W.acks, isAcked γ id k.1 k.2 ∗ ackFrag γ id k.1 k.2) ∗
    ([∗map] t ↦ x ∈ W.camps, campFrag γ id t x) ∗
    ([∗map] n ↦ x ∈ W.vlogs, isVlog γ id n x.1.1 x.1.2 x.2) ∗
    (∃ γe, ⌜γ.reEvs !! id = some γe⌝ ∗ monoListLbOwn γe W.evs))

instance durFrags_persistent (γ : RaftNames) (id : w64) (W : DurMaps) :
    Persistent (durFrags (GF := GF) γ id W) := by
  unfold durFrags; infer_instance

/-- (2026-11-01, durability stage II(d), approved repair 1; round 9 in full-log coordinates)
**An acknowledgement's leader**: `(t, i)` is `0`, or within the full log of a prefix of the term-`t`
leader's log (`leadFull`). Stronger than `ackIn` by the full log: what the restart's `ackAgree` of
an acknowledgement in `(c, S.commit]` needs (`durPers_restart_acks`). Every step that makes an
acknowledgement has it, from the leader's message or its own log; it is the pending
acknowledgement's justification (`promNeed`), and the entered ones' are kept by the slot and
`durPers`. -/
def ackInF (γ : RaftNames) (t i : w64) : IProp GF :=
  iprop(⌜uint.Z i = 0⌝ ∨ ∃ X, leadFull γ t X ∗ ⌜uint.Z i ≤ plogLastIndexZ base0 X⌝)

instance ackInF_persistent (γ : RaftNames) (t i : w64) : Persistent (ackInF (GF := GF) γ t i) := by
  unfold ackInF; infer_instance
instance ackInF_timeless (γ : RaftNames) (t i : w64) : Timeless (ackInF (GF := GF) γ t i) := by
  unfold ackInF; infer_instance

/-- `ackInF` from a leader prefix reaching `i`. -/
theorem ackInF_intro_le (γ : RaftNames) (ldr t : w64) (bL : entryID) (l fp : List EntryM) (i : w64) :
    uint.Z i ≤ plogLastIndexZ bL l →
    ⊢ leadPrefix (GF := GF) γ ldr t bL l -∗ lpfull γ ldr t bL l fp -∗ ackInF γ t i := by
  intro Hi
  iintro #Hp #Hpf
  ihave %Hf : ⌜FullOk bL fp⌝ $$ []
  · iunfold lpfull at Hpf
    icases Hpf with ⟨%F0, -, -, %H⟩
    ipureintro; exact H.1
  unfold ackInF; iright
  iexists fp ++ l
  isplitr; · iapply leadFull_intro $$ Hp Hpf
  ipureintro; rw [full_last_index _ _ _ Hf]; exact Hi

/-- `ackInF` from a leader prefix holding a term at `i`. -/
theorem ackInF_intro (γ : RaftNames) (ldr t : w64) (bL : entryID) (l fp : List EntryM) (i : w64) :
    (plogTermAt bL l i).isSome →
    ⊢ leadPrefix (GF := GF) γ ldr t bL l -∗ lpfull γ ldr t bL l fp -∗ ackInF γ t i := by
  intro Hs
  obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp Hs
  exact ackInF_intro_le γ ldr t bL l fp i (plogTermAt_some_range _ _ _ _ Hx).2

/-- What minting `p` after the maps `W` needs, beyond the fragments: a vote's justification
(`voteJust` without its `isVlog` and `voteEv`, which *enter* mints, and with the histories of
`W`'s earlier acknowledgements, which `voteEv` asks of the vote-time log); a campaign record's
facts (`isCampK` without the map element). -/
def promNeed (γ : RaftNames) (id : w64) (W : DurMaps) : Prom → IProp GF
  | .vote T c d Fv => iprop(∃ Fc, isCamp γ c T Fc ∗ logRecs γ base0 Fv ∗
      ⌜PlogWf base0 Fv ∧ plogUpToDate base0 Fv (plogLast base0 Fc) = true⌝ ∗
      (⌜d = false⌝ ∨ ∃ ldr q, isWin γ ldr T q ∗ ⌜id ∉ q⌝) ∗
      dynOn γ (campDyn γ c T Fc) ∗
      ([∗map] k ↦ _u ∈ W.acks, ∀ (_ : uint.Z k.1 < uint.Z T), hist γ Fv k.1 k.2 (vbnd T d)))
  | .ack T i => ackInF γ T i
  | .camp T F k => iprop(⌜CampOk T F ∧ uint.Z k ≤ plogLastIndexZ base0 F ∧
      γ.reBoot <+: F ∧ (γ.reBoot ≠ [] → 2 ≤ uint.Z T)⌝ ∗ isCommitted γ (F.take (uint.Z k).toNat))
  | .close _ => iprop(True)

instance promNeed_persistent (γ : RaftNames) (id : w64) (W : DurMaps) (p : Prom) :
    Persistent (promNeed (GF := GF) γ id W p) := by
  cases p <;> unfold promNeed <;> infer_instance

/-- (2026-11-30, #66/#67 S0) The campaign records' fragments of the maps `W` (`durFrags`' third
part): all a pending promise's justification reads of the maps before it (`promJust`). -/
def campFrags (γ : RaftNames) (id : w64) (W : DurMaps) : IProp GF :=
  iprop([∗map] t ↦ x ∈ W.camps, campFrag γ id t x)

instance campFrags_persistent (γ : RaftNames) (id : w64) (W : DurMaps) :
    Persistent (campFrags (GF := GF) γ id W) := by
  unfold campFrags; infer_instance

/-- The campaign records' fragments, of the maps' fragments. -/
theorem durFrags_campFrags (γ : RaftNames) (id : w64) (W : DurMaps) :
    durFrags (GF := GF) γ id W ⊢ campFrags γ id W := by
  unfold durFrags campFrags
  iintro ⟨-, -, #Hc, -⟩
  iexact Hc

/-- A pending promise's justification, captured at `Step` (persistent): given the campaign records
of the maps before it -- entered by the time it is (a self-vote's campaign record) -- what minting
it needs. (2026-11-30, #66/#67 S0: of the campaign records only, `campFrags`, until then of all the
maps' fragments: a restart from a durable state whose vote is pending mints the vote and the
campaign records before it, not the batch's acknowledgements, `durPersR`.) -/
def promJust (γ : RaftNames) (id : w64) (W : DurMaps) (p : Prom) : IProp GF :=
  iprop(□ (campFrags γ id W -∗ promNeed γ id W p))

instance promJust_persistent (γ : RaftNames) (id : w64) (W : DurMaps) (p : Prom) :
    Persistent (promJust (GF := GF) γ id W p) := by
  unfold promJust; infer_instance

/-- The justifications of a pending list, each at the maps before it. -/
def promsJust (γ : RaftNames) (id : w64) (W : DurMaps) (π : List Prom) : IProp GF :=
  iprop([∗list] k ↦ p ∈ π, promJust γ id (virt W (π.take k)) p)

instance promsJust_persistent (γ : RaftNames) (id : w64) (W : DurMaps) (π : List Prom) :
    Persistent (promsJust (GF := GF) γ id W π) := by
  unfold promsJust; infer_instance

/-- What entering `p` mints. -/
def promFrag (γ : RaftNames) (id : w64) : Prom → IProp GF
  | .vote T c d Fv => iprop(isVote γ id T c ∗ (∃ n, isVlog γ id n T d Fv) ∗ voteEv γ id T d Fv)
  | .ack T i => isAcked γ id T i
  | .camp T F k => isCampK γ id T F k
  | .close T => isCampNone γ id T

instance promFrag_persistent (γ : RaftNames) (id : w64) (p : Prom) :
    Persistent (promFrag (GF := GF) γ id p) := by
  cases p <;> unfold promFrag <;> infer_instance

/-- R9 (plan-review-1): a non-self message that waits for pending promises is in the outbox
only of a non-leader, and of a candidate only while its campaign of its term is pending: a
candidate generates no such message (its rejections and zero acknowledgements are free), and
one whose campaign is pending cannot win (a vote for it holds the entered record). So a leader's
messages need no promise of its own (`ownRaftGhost_leader_outbox`). -/
def OutPend (id : w64) (s : PState) (πc : List Prom) : Prop :=
  s.role ≠ .leader ∧ (s.role = .candidate → ∃ F k, Prom.camp s.term F k ∈ πc)

/-- (antithesis parity B2, E1) **The types whose facts may wait for the node's promises**: a vote
request (its campaign record, `isCamp`), a granted vote (`isVote`) and an accepting acknowledgement
(`isAcked`); every other message a node sends has its facts outright when it is sent (so an
async `Ready` may hand it out before its write is entered). -/
def PendTy (t : MsgType) : Prop := t = .vote ∨ t = .voteResp ∨ t = .appResp

theorem PendTy.ne_snap {t : MsgType} (h : PendTy t) : t ≠ .snap := by
  rcases h with h | h | h <;> rw [h] <;> intro e <;> cases e

/-- A message in the outbox: its facts, or its facts behind the fragments of the node's virtual
maps `W` (R7: also the queued batch's promises), the latter only as R9 allows and only for a
`PendTy` type (antithesis parity B2, E1). -/
def outMsgOk (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) : IProp GF :=
  iprop(isMessage γ m ∨
    (□ (durFrags γ id W -∗ isMessage γ m)) ∗ ⌜m.dst ≠ id → OutPend id s πc⌝ ∗
    -- (restart S7.3, 2026-11-14) a message waiting for the fragments is no snapshot (the
    -- waiting ones are a follower's responses, a candidate's vote requests and a leader's
    -- self-addressed `MsgAppResp`, `outMsgOk_self`), so a snapshot's
    -- destination fact (`snapDstOk`) is the outright message's, never behind the fragments
    -- (`outMsgOk_snapDst`); (antithesis parity B2, E1) of a type whose facts are promises
    ⌜PendTy m.ty⌝)

instance outMsgOk_persistent (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom)
    (W : DurMaps) (m : Msg) : Persistent (outMsgOk (GF := GF) γ id s πc W m) := by
  unfold outMsgOk; infer_instance

/-- An event history's invariants at a term: in term order, at or below the term, and every
acknowledgement in it in the acknowledgement map (`ownEvs`'s, as a pure fact of the virtual
maps). -/
def EvsOk (T : w64) (W : DurMaps) : Prop :=
  EvSorted W.evs ∧ (∀ e, e ∈ W.evs → uint.Z (aevTerm e) ≤ uint.Z T) ∧
    (∀ t i, Aev.ack t i ∈ W.evs → (W.acks !! (t, i)).isSome) ∧
    -- (2026-11-24, the leader-completeness law) every vote in it is in the vote map
    (∀ T' d F, Aev.vote T' d F ∈ W.evs → (W.voted !! T').isSome)

/-! #### Fragments, justifications and outbox messages across a larger map state (stage II
helpers) -/

/-- (2026-11-30, #66 tier 2, T2: F1) **An acknowledgement of the maps `W` minted**: its fragment, out
of `W`'s fragments (`durFrags`), at `i = 0` too. -/
theorem durFrags_ackFrag (γ : RaftNames) (id : w64) (W : DurMaps) (t i : w64) :
    W.acks !! (t, i) = some () → durFrags (GF := GF) γ id W ⊢ ackFrag γ id t i := by
  intro Hk
  unfold durFrags
  iintro ⟨-, #Ha, -⟩
  icases (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      iprop(isAcked (GF := GF) γ id k.1 k.2 ∗ ackFrag γ id k.1 k.2)) Hk) $$ Ha with ⟨-, #H⟩
  iexact H

/-- The fragments of larger maps give the smaller maps' ones. -/
theorem durFrags_mono (γ : RaftNames) (id : w64) (W W' : DurMaps) :
    DurLe W W' → durFrags (GF := GF) γ id W' ⊢ durFrags γ id W := by
  intro HW
  obtain ⟨Hv, Ha, Hc, Hl, He⟩ := HW
  unfold durFrags
  iintro ⟨#Hv', #Ha', #Hc', #Hl', %γe, %Hγe, #He'⟩
  isplitr
  · iapply (BigSepM.bigSepM_forall (Φ := fun (t : w64) (c : w64) => isVote (GF := GF) γ id t c)).2
    iintro %t %c %h
    iapply (BigSepM.bigSepM_lookup (Φ := fun (t : w64) (c : w64) => isVote (GF := GF) γ id t c)
      (Hv t c h)) $$ Hv'
  isplitr
  · iapply (BigSepM.bigSepM_forall (Φ := fun (k : w64 × w64) (_ : Unit) =>
      iprop(isAcked (GF := GF) γ id k.1 k.2 ∗ ackFrag γ id k.1 k.2))).2
    iintro %k %u %h
    obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (Ha k (Option.isSome_iff_exists.mpr ⟨u, h⟩))
    iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      iprop(isAcked (GF := GF) γ id k.1 k.2 ∗ ackFrag γ id k.1 k.2)) hu') $$ Ha'
  isplitr
  · iapply (BigSepM.bigSepM_forall (Φ := fun (t : w64) (x : List EntryM × w64) =>
      campFrag (GF := GF) γ id t x)).2
    iintro %t %x %h
    iapply (BigSepM.bigSepM_lookup (Φ := fun (t : w64) (x : List EntryM × w64) =>
      campFrag (GF := GF) γ id t x) (Hc t x h)) $$ Hc'
  isplitr
  · iapply (BigSepM.bigSepM_forall (Φ := fun (n : Nat) (x : (w64 × Bool) × List EntryM) =>
      isVlog (GF := GF) γ id n x.1.1 x.1.2 x.2)).2
    iintro %n %x %h
    iapply (BigSepM.bigSepM_lookup (Φ := fun (n : Nat) (x : (w64 × Bool) × List EntryM) =>
      isVlog (GF := GF) γ id n x.1.1 x.1.2 x.2) (Hl n x h)) $$ Hl'
  iexists γe
  isplitr; · ipureintro; exact Hγe
  iapply monoListLbOwn_le W.evs He $$ He'

/-- The justifications of `π ++ [p]`: those of `π`, and `p`'s at the maps after `π`. -/
theorem promsJust_snoc (γ : RaftNames) (id : w64) (W : DurMaps) (π : List Prom) (p : Prom) :
    ⊢ promsJust (GF := GF) γ id W π -∗ promJust γ id (virt W π) p -∗ promsJust γ id W (π ++ [p]) := by
  unfold promsJust
  iintro #H #Hp
  iapply (BigSepL.bigSepL_snoc (Φ := fun k q => promJust (GF := GF) γ id (virt W ((π ++ [p]).take k)) q)).2
  isplitl
  · iapply (BigSepL.bigSepL_mono (Φ := fun k q => promJust (GF := GF) γ id (virt W (π.take k)) q) ?_) $$ H
    intro k x hk
    have hk' := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.take_append_of_le_length (Nat.le_of_lt hk')]
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    iexact Hp

/-- An outbox message's facts across a step that enlarges the virtual maps and keeps R9's
condition. -/
theorem outMsgOk_mono (γ : RaftNames) (id : w64) (s s' : PState) (πc πc' : List Prom)
    (W W' : DurMaps) (m : Msg) :
    DurLe W W' → (OutPend id s πc → OutPend id s' πc') →
    outMsgOk (GF := GF) γ id s πc W m ⊢ outMsgOk γ id s' πc' W' m := by
  intro Hle Hp
  unfold outMsgOk
  iintro (#H | ⟨#H, %Hd, %Hns⟩)
  · ileft; iexact H
  · iright
    isplitl
    · imodintro
      iintro #Hf
      iapply H
      iapply durFrags_mono γ id W W' Hle $$ Hf
    · ipureintro; exact ⟨fun h => Hp (Hd h), Hns⟩

/-- The same for the whole outbox. -/
theorem outbox_mono (γ : RaftNames) (id : w64) (s s' : PState) (πc πc' : List Prom)
    (W W' : DurMaps) (o : List Msg) :
    DurLe W W' → (OutPend id s πc → OutPend id s' πc') →
    ([∗list] m ∈ o, outMsgOk (GF := GF) γ id s πc W m) ⊢
      [∗list] m ∈ o, outMsgOk γ id s' πc' W' m := fun Hle Hp =>
  BigSepL.bigSepL_mono fun _ => outMsgOk_mono γ id s s' πc πc' W W' _ Hle Hp

/-- A message whose facts hold outright. -/
theorem outMsgOk_intro (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) : isMessage (GF := GF) γ m ⊢ outMsgOk γ id s πc W m := by
  unfold outMsgOk
  iintro #H; ileft; iexact H

/-- A message to the node itself whose facts wait for the maps' fragments. -/
theorem outMsgOk_self (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) (Hd : m.dst = id) (Hns : PendTy m.ty) :
    □ (durFrags (GF := GF) γ id W -∗ isMessage γ m) ⊢ outMsgOk γ id s πc W m := by
  unfold outMsgOk
  iintro #H; iright
  isplitl; · iexact H
  ipureintro; exact ⟨fun h => absurd Hd h, Hns⟩

/-- A message waiting for the maps' fragments, as R9 allows. -/
theorem outMsgOk_pend (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) (Hp : m.dst ≠ id → OutPend id s πc) (Hns : PendTy m.ty) :
    □ (durFrags (GF := GF) γ id W -∗ isMessage γ m) ⊢ outMsgOk γ id s πc W m := by
  unfold outMsgOk
  iintro #H; iright
  isplitl; · iexact H
  ipureintro; exact ⟨Hp, Hns⟩

/-- Sending a snapshot requires the leader certificate of its source and term. -/
theorem isMessage_snapshotLeader (γ : RaftNames) (m : Msg) (ht : m.ty = .snap) :
    isMessage (GF := GF) γ m ⊢ isLeader γ m.src m.term := by
  unfold isMessage
  rw [ht]
  dsimp only
  iintro ⟨#Hleader, -⟩
  iexact Hleader

/-- (restart S7.3) **A snapshot's destination fact, out of a message's facts**: the `.snap`
clause's `snapDstOk`. -/
theorem isMessage_snapDst (γ : RaftNames) (m : Msg) (Hty : m.ty = .snap) :
    isMessage (GF := GF) γ m ⊢ snapDstOk γ m.dst := by
  unfold isMessage
  rw [Hty]
  dsimp only
  iintro ⟨-, -, -, -, -, #Hd⟩
  iexact Hd

/-- (restart S7.3) **A queued snapshot's destination fact, outright** (see `outMsgOk`): from the
message's facts when they hold outright; a message waiting for the fragments is no snapshot. It
reads no fragment (`durFrags`). -/
theorem outMsgOk_snapDst (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) (Hty : m.ty = .snap) :
    outMsgOk (GF := GF) γ id s πc W m ⊢ snapDstOk γ m.dst := by
  unfold outMsgOk
  iintro (#H | ⟨-, -, %Hns⟩)
  · iapply isMessage_snapDst γ m Hty $$ H
  · exact absurd Hty Hns.ne_snap

theorem EvsOk_mono (T T' : w64) (W : DurMaps) :
    uint.Z T ≤ uint.Z T' → EvsOk T W → EvsOk T' W := by
  rintro HT ⟨Hs, Ht, Hk, Hvo⟩
  exact ⟨Hs, fun e He => by have := Ht e He; omega, Hk, Hvo⟩

theorem EvsOk_add_ack (T i : w64) (W : DurMaps) : EvsOk T W → EvsOk T (W.add (.ack T i)) := by
  rintro ⟨Hs, Ht, Hk, Hvo⟩
  refine ⟨EvSorted_snoc _ _ Hs (fun e He => Ht e He), fun e He => ?_, fun t i' Hi => ?_,
    fun T' d F Hi => ?_⟩
  rotate_right
  · rcases List.mem_append.mp Hi with Hi | Hi
    · exact Hvo T' d F Hi
    · simp at Hi
  · rcases List.mem_append.mp He with He | He
    · exact Ht e He
    · simp only [List.mem_singleton] at He; subst He; simp [aevTerm]
  · show ((<[(T, i) := ()]> W.acks) !! (t, i')).isSome
    rcases List.mem_append.mp Hi with Hi | Hi
    · by_cases Heq : (T, i) = (t, i')
      · rw [Heq, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ Heq]; exact Hk t i' Hi
    · simp only [List.mem_singleton, Aev.ack.injEq] at Hi
      obtain ⟨rfl, rfl⟩ := Hi; rw [GMap.lookup_insert_eq]; rfl

theorem EvsOk_add_vote (T T' c : w64) (d : Bool) (F : List EntryM) (W : DurMaps) :
    uint.Z T ≤ uint.Z T' → EvsOk T W → EvsOk T' (W.add (.vote T' c d F)) := by
  rintro HT ⟨Hs, Ht, Hk, Hvo⟩
  refine ⟨EvSorted_snoc _ _ Hs (fun e He => ?_), fun e He => ?_, fun t i Hi => ?_,
    fun T'' d' F' Hi => ?_⟩
  rotate_right
  · show ((<[T' := c]> W.voted) !! T'').isSome
    by_cases Heq : T' = T''
    · rw [Heq, GMap.lookup_insert_eq]; rfl
    · rw [GMap.lookup_insert_ne _ _ Heq]
      rcases List.mem_append.mp Hi with Hi | Hi
      · exact Hvo T'' d' F' Hi
      · simp only [List.mem_singleton, Aev.vote.injEq] at Hi; exact absurd Hi.1.symm Heq
  · have := Ht e He; show _ ≤ uint.Z T'; omega
  · rcases List.mem_append.mp He with He | He
    · have := Ht e He; omega
    · simp only [List.mem_singleton] at He; subst He; simp [aevTerm]
  · rcases List.mem_append.mp Hi with Hi | Hi
    · exact Hk t i Hi
    · simp at Hi

theorem EvsOk_add_camp (T T' : w64) (F : List EntryM) (k : w64) (W : DurMaps) :
    EvsOk T W → EvsOk T (W.add (.camp T' F k)) := fun H => H

/-- `VoteHistOk` at a durable state. -/
def VoteHistOkD (voted : GMap w64 w64) (S : RaftState) : Prop :=
  (∀ t, (voted !! t).isSome → uint.Z t ≤ uint.Z S.term) ∧
  voted !! S.term = (if S.vote = W64 0 then none else some S.vote)

/-- The bound of a durable state's histories: its term, plus one if it knew the term's leader
(`kd`, `bnd`'s). -/
def bndD (S : RaftState) (kd : Option w64) : Int :=
  match kd with
  | some _ => uint.Z S.term + 1
  | none => uint.Z S.term

/-- A durable known leader: it won the term, and, if the node had not voted, without it (`klOk`
without the role). -/
def klOkD (γ : RaftNames) (id : w64) (S : RaftState) (kd : Option w64) : IProp GF :=
  match kd with
  | none => iprop(True)
  | some ldr => iprop(∃ q, isWin γ ldr S.term q ∗ ⌜S.vote = W64 0 → id ∉ q⌝)

instance klOkD_persistent (γ : RaftNames) (id : w64) (S : RaftState) (kd : Option w64) :
    Persistent (klOkD (GF := GF) γ id S kd) := by
  unfold klOkD; split <;> infer_instance

/-- **The durable invariants of a state `S` over the entered maps `E`** (persistent): the term
bounds of every promise, the vote history, the vote-time logs' and the acknowledgements'
histories in `S`'s full log (at the durable known-leader bound `kd`), the log's records, base and
shape, the acknowledgements of `S.term` above `S.commit` agreeing with the log (R4: below it the
restart derives them, `durPers_restart_acks`), and `S.commit`'s certificate at a term `≤ S.term`
with the committed log up to it (R1's resolution); and the commit invariant. -/
def durPers (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) : IProp GF :=
  iprop(∃ (kd : Option w64) (fp : List EntryM),
    ⌜VoteHistOkD E.voted S ∧
      (∀ k, (E.acks !! k).isSome → uint.Z k.1 ≤ uint.Z S.term) ∧
      (∀ T, (E.camps !! T).isSome → uint.Z T ≤ uint.Z S.term) ∧
      EvsOk S.term E ∧
      FullOk S.base fp ∧ PlogWf S.base S.ents ∧
      (∀ (j x : w64), plogTermAt base0 (fp ++ S.ents) j = some x → uint.Z x ≤ uint.Z S.term) ∧
      uint.Z S.base.index' ≤ uint.Z S.commit ∧ uint.Z S.commit ≤ plogLastIndexZ S.base S.ents⌝ ∗
    logRecs γ S.base S.ents ∗ baseOk γ S.base ∗ logRecs γ base0 fp ∗
    ([∗map] x ∈ E.vlogs, ⌜uint.Z x.1.1 ≤ uint.Z S.term⌝ ∗
      [∗map] k ↦ _u ∈ E.acks, ∀ (_ : uint.Z k.1 < uint.Z x.1.1),
        hist γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2)) ∗
    ([∗map] k ↦ _u ∈ E.acks, hist γ (fp ++ S.ents) k.1 k.2 (bndD S kd)) ∗
    klOkD γ id S kd ∗
    ([∗map] k ↦ _u ∈ E.acks, ∀ (_ : k.1 = S.term ∧ uint.Z S.commit < uint.Z k.2),
      ackAgree γ S.base S.ents k.1 k.2) ∗
    commitIn γ (fp ++ S.ents) S.commit S.term ∗
    isCommitted γ ((fp ++ S.ents).take (uint.Z S.commit).toNat) ∗
    raftCommitInv γ ∗
    -- (2026-11-01, stage II(d), approved repair 1) every acknowledgement's leader (`ackInF`), given
    -- the maps' fragments (a pending one's justification needs them, `promJust`)
    □ (durFrags γ id E -∗ [∗map] k ↦ _u ∈ E.acks, ackInF γ k.1 k.2) ∗
    -- (2026-11-24, the leader-completeness law) the campaign link of `S`'s term (`campLink`)
    campLink γ id E.camps S.term (fp ++ S.ents) ∗
    -- (2026-11-24, the campaign map's closure) `S`'s term has its campaign map key set: a record,
    -- or closed (`campNone`, which the cut adds); the initial state's term `0` excepted; (2026-11-30,
    -- #66 tier 2) or the node does not lead it (`noLead`: a restart raised the term)
    campSet γ id E.camps S.term)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
set_option maxSynthPendingDepth 4 in
instance durPers_persistent (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) :
    Persistent (durPers (GF := GF) γ id S E) := by
  unfold durPers; infer_instance

/-- A share `q` of node `id`'s promise authorities at the maps `E` (of `reVotes`, half as much:
the other half is `votesTbl`'s). -/
def durShares (γ : RaftNames) (id : w64) (q : Qp) (E : DurMaps) : IProp GF :=
  iprop(∃ γv γa γc γl γe,
    ⌜γ.reVotes !! id = some γv ∧ γ.reAcks !! id = some γa ∧ γ.reCamp !! id = some γc ∧
      γ.reVlogs !! id = some γl ∧ γ.reEvs !! id = some γe⌝ ∗
    ghostMapAuth γv q.half E.voted ∗ ghostMapAuth γa q E.acks ∗ ghostMapAuth γc q E.camps ∗
    ghostMapAuth γl q E.vlogs ∗ monoListAuthOwn γe q E.evs)

-- (2026-11-01, durability stage II(d), approved stage-I repair) `ledgerKey`/`ledgerCamps` (every
-- fragment of a leader-side map a campaign's term, a wand no allocation could establish) deleted:
-- each key carries its `campKey` in the maps' fragment conjuncts, next to the authorities.

/-- A queued batch: the durable state it enters, the virtual maps at its cut, and (2026-11-01,
stage II(d)) the entered maps it was cut from, which the slot pins (`slotBody`) and the batch's
facts (`batchOk`, carried by `pendBatch`) are relative to. -/
abbrev RaftBatch := RaftState × DurMaps × DurMaps

instance RaftState_countable : Pos.Countable RaftState :=
  .ofInjective (fun S => Pos.Countable.encode (S.term, S.vote, S.base, S.ents, S.commit))
    (by
      rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
      have h := Pos.encode_inj h
      simp_all)

/-- (2026-11-27, #33 parity B2: several `Ready`s in flight) **An entry of node `id`'s slot queue**,
at key `(generation, sequence number)`: the next cut's place, a batch cut and not entered, or an
entered one. -/
inductive SlotEnt where
  | free
  | queued (b : RaftBatch)
  | entered

/-- (Lean helper) The injection that makes `SlotEnt` countable. -/
def SlotEnt.toOpt : SlotEnt → Option (Option RaftBatch)
  | .free => none
  | .queued b => some (some b)
  | .entered => some none

instance SlotEnt_countable : Pos.Countable SlotEnt :=
  .ofInjective (fun e => Pos.Countable.encode e.toOpt)
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a <;> cases b <;> simp_all [SlotEnt.toOpt])

/-- The virtual maps of the entered maps `E` with the queue `Q` applied: the last batch's maps,
or `E`. -/
def virtL : DurMaps → List RaftBatch → DurMaps
  | E, [] => E
  | _, b :: Q => virtL b.2.1 Q

theorem virtL_nil (E : DurMaps) : virtL E [] = E := rfl

theorem virtL_cons (E : DurMaps) (b : RaftBatch) (Q : List RaftBatch) :
    virtL E (b :: Q) = virtL b.2.1 Q := rfl

theorem virtL_snoc (E : DurMaps) (Q : List RaftBatch) (S : RaftState) (W E' : DurMaps) :
    virtL E (Q ++ [((S, W, E') : RaftBatch)]) = W := by
  induction Q generalizing E with
  | nil => rfl
  | cons c Q ih => rw [List.cons_append, virtL_cons]; exact ih _

/-- The queue is a chain from the entered maps `E`: each batch cut from the previous one's maps
(the first from `E`), extending them. -/
def QChain : DurMaps → List RaftBatch → Prop
  | _, [] => True
  | E, b :: Q => b.2.2 = E ∧ DurLe E b.2.1 ∧ QChain b.2.1 Q

theorem QChain_le (E : DurMaps) (Q : List RaftBatch) : QChain E Q → DurLe E (virtL E Q) := by
  induction Q generalizing E with
  | nil => intro _; exact DurLe_refl E
  | cons c Q ih =>
    intro H
    have H' : c.2.2 = E ∧ DurLe E c.2.1 ∧ QChain c.2.1 Q := H
    exact DurLe_trans _ _ _ H'.2.1 (ih _ H'.2.2)

theorem QChain_snoc (E : DurMaps) (Q : List RaftBatch) (b : RaftBatch) :
    QChain E Q → b.2.2 = virtL E Q → DurLe (virtL E Q) b.2.1 → QChain E (Q ++ [b]) := by
  induction Q generalizing E with
  | nil =>
    intro _ h1 h2
    show b.2.2 = E ∧ DurLe E b.2.1 ∧ QChain b.2.1 []
    exact ⟨h1, h2, trivial⟩
  | cons c Q ih =>
    intro H h1 h2
    have H' : c.2.2 = E ∧ DurLe E c.2.1 ∧ QChain c.2.1 Q := H
    show c.2.2 = E ∧ DurLe E c.2.1 ∧ QChain c.2.1 (Q ++ [b])
    exact ⟨H'.1, H'.2.1, ih _ H'.2.2 h1 h2⟩

/-- The slot's queue map `Mq` at the generation `g`: entered below `hd`, the queue `Q` from `hd`,
the next cut's place after it, nothing above it; no key of a later generation. -/
def SlotOk (Mq : GMap (Nat × Nat) SlotEnt) (g hd : Nat) (Q : List RaftBatch) : Prop :=
  (∀ k, (Mq !! k).isSome → k.1 ≤ g) ∧
  (∀ i < hd, Mq !! (g, i) = some .entered) ∧
  (∀ i (b : RaftBatch), Q[i]? = some b → Mq !! (g, hd + i) = some (.queued b)) ∧
  Mq !! (g, hd + Q.length) = some .free ∧
  (∀ i, hd + Q.length < i → Mq !! (g, i) = none)

private theorem slot_key_ne {g n i : Nat} (h : n ≠ i) : ((g, n) : Nat × Nat) ≠ (g, i) :=
  fun e => h (congrArg Prod.snd e)

private theorem getElem?_some' {Q : List RaftBatch} {i : Nat} (h : i < Q.length) :
    ∃ b, Q[i]? = some b :=
  ⟨Q[i], List.getElem?_eq_getElem h⟩

/-- The next cut's place is after the queue. -/
theorem SlotOk.free_at {Mq : GMap (Nat × Nat) SlotEnt} {g hd : Nat} {Q : List RaftBatch} {n : Nat}
    (H : SlotOk Mq g hd Q) (hn : Mq !! (g, n) = some .free) : n = hd + Q.length := by
  obtain ⟨_, Hent, Hq, _, Hnone⟩ := H
  refine Classical.byContradiction fun hne => ?_
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · by_cases h1 : n < hd
    · rw [Hent n h1] at hn; cases hn
    · obtain ⟨b, hb⟩ := getElem?_some' (Q := Q) (i := n - hd) (by omega)
      have := Hq (n - hd) b hb
      rw [show hd + (n - hd) = n by omega, hn] at this; cases this
  · rw [Hnone n h] at hn; cases hn

/-- The next cut's place, with every batch below it entered: the queue is empty. -/
theorem SlotOk.free_head {Mq : GMap (Nat × Nat) SlotEnt} {g hd : Nat} {Q : List RaftBatch}
    {n : Nat} (H : SlotOk Mq g hd Q) (hn : Mq !! (g, n) = some .free)
    (hh : n = 0 ∨ Mq !! (g, n - 1) = some .entered) : Q = [] ∧ hd = n := by
  have hn' := H.free_at hn
  obtain ⟨_, _, Hq, _, _⟩ := H
  cases Q with
  | nil => simp only [List.length_nil, Nat.add_zero] at hn'; exact ⟨rfl, hn'.symm⟩
  | cons b Q =>
    exfalso
    simp only [List.length_cons] at hn'
    rcases hh with h0 | he
    · omega
    · obtain ⟨c, hc⟩ := getElem?_some' (Q := b :: Q) (i := Q.length) (by simp)
      have hx := Hq Q.length c hc
      rw [show hd + Q.length = n - 1 by omega, he] at hx; cases hx

/-- A queued batch, with every batch below it entered: the queue's head. -/
theorem SlotOk.queued_head {Mq : GMap (Nat × Nat) SlotEnt} {g hd : Nat} {Q : List RaftBatch}
    {n : Nat} {b : RaftBatch} (H : SlotOk Mq g hd Q) (hn : Mq !! (g, n) = some (.queued b))
    (hh : n = 0 ∨ Mq !! (g, n - 1) = some .entered) : n = hd ∧ ∃ Q', Q = b :: Q' := by
  obtain ⟨_, Hent, Hq, Hfree, Hnone⟩ := H
  have hlo : hd ≤ n := by
    refine Classical.byContradiction fun h => ?_
    rw [Hent n (by omega)] at hn; cases hn
  have hhi : n < hd + Q.length := by
    refine Classical.byContradiction fun h => ?_
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h' | h'
    · rw [Hnone n h'] at hn; cases hn
    · rw [← h', Hfree] at hn; cases hn
  have hnh : n = hd := by
    refine Classical.byContradiction fun hne => ?_
    rcases hh with h0 | he
    · omega
    · obtain ⟨c, hc⟩ := getElem?_some' (Q := Q) (i := n - 1 - hd) (by omega)
      have := Hq _ c hc
      rw [show hd + (n - 1 - hd) = n - 1 by omega, he] at this; cases this
  refine ⟨hnh, ?_⟩
  cases Q with
  | nil => simp only [List.length_nil, Nat.add_zero] at hhi; omega
  | cons c Q' =>
    have h0 := Hq 0 c (by simp)
    rw [Nat.add_zero, ← hnh, hn] at h0
    cases h0
    exact ⟨Q', rfl⟩

/-- The cut: the next place takes the batch `b`, the place after it is the next cut's. -/
theorem SlotOk.cut {Mq : GMap (Nat × Nat) SlotEnt} {g hd : Nat} {Q : List RaftBatch} {n : Nat}
    (H : SlotOk Mq g hd Q) (hn : Mq !! (g, n) = some .free) (b : RaftBatch) :
    (Mq.insert (g, n) (.queued b)) !! (g, n + 1) = none ∧
    SlotOk ((Mq.insert (g, n) (.queued b)).insert (g, n + 1) .free) g hd (Q ++ [b]) := by
  have hn' := H.free_at hn
  obtain ⟨Hdom, Hent, Hq, _, Hnone⟩ := H
  have L1 : ∀ i, i ≠ n → i ≠ n + 1 →
      ((Mq.insert (g, n) (.queued b)).insert (g, n + 1) .free) !! (g, i) = Mq !! (g, i) := by
    intro i h1 h2
    rw [GMap.lookup_insert_ne _ _ (slot_key_ne (Ne.symm h2)),
      GMap.lookup_insert_ne _ _ (slot_key_ne (Ne.symm h1))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GMap.lookup_insert_ne _ _ (slot_key_ne (by omega : n ≠ n + 1))]
    exact Hnone _ (by omega)
  · intro k hk
    by_cases e1 : (g, n + 1) = k
    · subst e1; exact Nat.le_refl _
    · rw [GMap.lookup_insert_ne _ _ e1] at hk
      by_cases e2 : (g, n) = k
      · subst e2; exact Nat.le_refl _
      · rw [GMap.lookup_insert_ne _ _ e2] at hk; exact Hdom k hk
  · intro i hi; rw [L1 i (by omega) (by omega)]; exact Hent i hi
  · intro i c hc
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hc
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases hi : i < Q.length
    · rw [List.getElem?_append_left hi] at hc
      rw [L1 (hd + i) (by omega) (by omega)]; exact Hq i c hc
    · have hi' : i = Q.length := by omega
      subst hi'
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hc
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      rw [GMap.lookup_insert_ne _ _ (slot_key_ne (by omega)), ← hn', GMap.lookup_insert]
  · rw [List.length_append, List.length_singleton, ← Nat.add_assoc, ← hn', GMap.lookup_insert]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [L1 i (by omega) (by omega)]; exact Hnone i (by omega)

/-- *Enter*: the queue's head entered. -/
theorem SlotOk.enter {Mq : GMap (Nat × Nat) SlotEnt} {g hd : Nat} {b : RaftBatch}
    {Q : List RaftBatch} (H : SlotOk Mq g hd (b :: Q)) :
    SlotOk (Mq.insert (g, hd) .entered) g (hd + 1) Q := by
  obtain ⟨Hdom, Hent, Hq, Hfree, Hnone⟩ := H
  have L1 : ∀ i, i ≠ hd → (Mq.insert (g, hd) SlotEnt.entered) !! (g, i) = Mq !! (g, i) :=
    fun i h => GMap.lookup_insert_ne _ _ (slot_key_ne (Ne.symm h))
  simp only [List.length_cons] at Hfree Hnone
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases e : (g, hd) = k
    · subst e; exact Nat.le_refl _
    · rw [GMap.lookup_insert_ne _ _ e] at hk; exact Hdom k hk
  · intro i hi
    by_cases e : i = hd
    · subst e; exact GMap.lookup_insert _ _ _
    · rw [L1 i e]; exact Hent i (by omega)
  · intro i c hc
    rw [L1 (hd + 1 + i) (by omega), show hd + 1 + i = hd + (i + 1) by omega]
    exact Hq (i + 1) c (by simpa using hc)
  · rw [L1 (hd + 1 + Q.length) (by omega), show hd + 1 + Q.length = hd + (Q.length + 1) by omega]
    exact Hfree
  · intro i hi; rw [L1 i (by omega)]; exact Hnone i (by omega)

/-- A stop or a crash: the next generation's queue, empty. -/
theorem SlotOk.bump {Mq : GMap (Nat × Nat) SlotEnt} {g hd : Nat} {Q : List RaftBatch}
    (H : SlotOk Mq g hd Q) :
    Mq !! (g + 1, 0) = none ∧ SlotOk (Mq.insert (g + 1, 0) .free) (g + 1) 0 [] := by
  obtain ⟨Hdom, -, -, -, -⟩ := H
  have Hn : ∀ i, Mq !! (g + 1, i) = none := by
    intro i
    cases h : Mq !! (g + 1, i) with
    | none => rfl
    | some x =>
      have := Hdom (g + 1, i) (by rw [h]; rfl)
      simp only at this; omega
  refine ⟨Hn 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases e : (g + 1, 0) = k
    · subst e; exact Nat.le_refl _
    · rw [GMap.lookup_insert_ne _ _ e] at hk; exact Nat.le_succ_of_le (Hdom k hk)
  · intro i hi; omega
  · intro i c hc; simp at hc
  · exact GMap.lookup_insert _ _ _
  · intro i hi
    simp only [List.length_nil, Nat.add_zero] at hi
    rw [GMap.lookup_insert_ne _ _ (slot_key_ne (by omega))]; exact Hn i

/-- A fresh slot: generation `0`, its queue empty. -/
theorem SlotOk.init : SlotOk ((∅ : GMap (Nat × Nat) SlotEnt).insert (0, 0) .free) 0 0 [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    by_cases e : ((0, 0) : Nat × Nat) = k
    · subst e; exact Nat.le_refl _
    · rw [GMap.lookup_insert_ne _ _ e, GMap.lookup_empty] at hk; cases hk
  · intro i hi; omega
  · intro i c hc; simp at hc
  · exact GMap.lookup_insert _ _ _
  · intro i hi
    simp only [List.length_nil, Nat.add_zero] at hi
    rw [GMap.lookup_insert_ne _ _ (slot_key_ne (by omega)), GMap.lookup_empty]

/-- Node `id`'s slot invariant's namespace (R2): within raft's, apart from the commit
invariant's halves. -/
def slotN (γ : RaftNames) (id : w64) : Namespace := (raftN γ .@ "slot") .@ id

/-- (stage II helper) The slot opens with the commit invariant's registry half open. -/
theorem slotN_sub_reg {γ : RaftNames} {id : w64} : (↑(slotN γ id) : CoPset) ⊆ ⊤ \ ↑(raftRegN γ) :=
  fun p hp => mask_ndot_ne' (raftN γ) "slot" "reg" (by decide) p (nclose_subseteq _ _ p hp)

/-- (stage II helper) ... and its log half too. -/
theorem slotN_sub_reg_log {γ : RaftNames} {id : w64} :
    (↑(slotN γ id) : CoPset) ⊆ (⊤ \ ↑(raftRegN γ)) \ ↑(raftLogN γ) := by
  intro p hp
  have hs := nclose_subseteq (raftN γ .@ "slot") id p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨slotN_sub_reg p hp,
    fun h => ndot_ne_disjoint (raftN γ) (show "slot" ≠ "log" by decide) p ⟨hs, h⟩⟩

/-- What the slot holds of a queued batch `b` cut from the entered maps `E`: the pending list it
applies, fresh, with its justifications, and the durable invariants of the batch's state over its
maps. (2026-11-02 to 2026-11-29, #64: also I1 of its log at its commit, `durI1`, for a restart's I1,
which since the campaign guard of the upstream stale-configuration fix a restart does not need.) -/
def batchOk (γ : RaftNames) (id : w64) (b : RaftBatch) : IProp GF :=
  iprop(∃ π, ⌜b.2.1 = virt b.2.2 π ∧ PromsFresh b.2.2 π⌝ ∗ promsJust γ id b.2.2 π ∗
    durPers γ id b.1 b.2.1)

instance batchOk_persistent (γ : RaftNames) (id : w64) (b : RaftBatch) :
    Persistent (batchOk (GF := GF) γ id b) := by
  unfold batchOk; infer_instance

/-- **Node `id`'s slot** (R2, R7, R8): the other half of its promise authorities at the entered
maps `E`, their fragments, the other half of its virtual maps (`E` with the current generation's
queue applied), the other half of its generation `g`, and the queue (2026-11-27, #33 parity B2: a
queue of batches per generation, entered in order): a ghost map keyed by `(generation, sequence
number)`, generation `g`'s entries entered below `hd`, the queue `Q` from `hd`, then the next cut's
place (`SlotOk`), the queue a chain from `E` (`QChain`). -/
def slotBody (γ : RaftNames) (id : w64) : IProp GF :=
  iprop(∃ (γs : SlotNames) (E : DurMaps) (g hd : Nat) (Q : List RaftBatch)
      (Mq : GMap (Nat × Nat) SlotEnt),
    ⌜γ.reSlot !! id = some γs⌝ ∗
    durShares γ id (1 : Qp).half E ∗ durFrags γ id E ∗
    -- (2026-11-01, stage II(d), approved repair 1) the entered acknowledgements' leaders, for the
    -- cut's `durPers`
    ([∗map] k ↦ _u ∈ E.acks, ackInF γ k.1 k.2) ∗
    -- (2026-11-27, B2) the virtual maps' acknowledgements' leaders, given their fragments (the
    -- cut's, when the queue is not empty)
    □ (durFrags γ id (virtL E Q) -∗ [∗map] k ↦ _u ∈ (virtL E Q).acks, ackInF γ k.1 k.2) ∗
    ghostVar γs.1 (1 : Qp).half (virtL E Q) ∗
    ghostVar γs.2.2 (1 : Qp).half g ∗
    ghostMapAuth γs.2.1 1 Mq ∗
    -- each queued batch's facts (`batchOk`) are with the client's `pendBatchAt`, outside the
    -- invariant
    ⌜SlotOk Mq g hd Q ∧ QChain E Q⌝)

/-- The slot invariant: permanent, allocated with the cluster (R2). -/
def slotInv (γ : RaftNames) (id : w64) : IProp GF := inv (slotN γ id) (slotBody γ id)

instance slotInv_persistent (γ : RaftNames) (id : w64) : Persistent (slotInv (GF := GF) γ id) := by
  unfold slotInv; infer_instance

/-- (2026-11-27, B2) The next batch cut in generation `g` is its `n`-th (the cutter's: raft's
`Ready` side). -/
def slotTail (γ : RaftNames) (id : w64) (g n : Nat) : IProp GF :=
  iprop(∃ γs : SlotNames, ⌜γ.reSlot !! id = some γs⌝ ∗ (g, n) ↪[γs.2.1] SlotEnt.free)

/-- (2026-11-27, B2) Every batch of generation `g` below the `n`-th is entered (persistent: the
enterer's receipt). -/
def slotHeadW (γ : RaftNames) (id : w64) (g n : Nat) : IProp GF :=
  iprop(⌜n = 0⌝ ∨ ∃ γs : SlotNames, ⌜γ.reSlot !! id = some γs⌝ ∗
    (g, n - 1) ↪[γs.2.1]□ SlotEnt.entered)

instance slotHeadW_persistent (γ : RaftNames) (id : w64) (g n : Nat) :
    Persistent (slotHeadW (GF := GF) γ id g n) := by
  unfold slotHeadW; infer_instance

/-- (2026-11-27, B2) The `n`-th batch cut in generation `g`, not entered: it enters `S'`, with the
maps `W` (`raft_enter` mints `W`'s fragments). -/
def pendBatchAt (γ : RaftNames) (id : w64) (g n : Nat) (S' : RaftState) (W : DurMaps) :
    IProp GF :=
  iprop(∃ (γs : SlotNames) (E : DurMaps), ⌜γ.reSlot !! id = some γs⌝ ∗
    (g, n) ↪[γs.2.1] SlotEnt.queued ((S', W, E) : RaftBatch) ∗
    -- (2026-11-01, stage II(d), approved stage-I repair) the batch's facts, persistent, with the
    -- client (so that *enter* reads them without a later)
    batchOk γ id ((S', W, E) : RaftBatch))

/-- Generation `g`'s queue is free: no batch cut and not entered (2026-11-27, B2: the next cut's
place, with every batch below it entered). -/
def slotFree (γ : RaftNames) (id : w64) (g : Nat) : IProp GF :=
  iprop(∃ n : Nat, slotTail γ id g n ∗ slotHeadW γ id g n)

/-- A batch cut in generation `g` and not entered: it enters `S'`, with the maps `W` (`raft_enter`
mints `W`'s fragments). (2026-11-27, B2: generation `g`'s queue is exactly that batch.) -/
def pendBatch (γ : RaftNames) (id : w64) (g : Nat) (S' : RaftState) (W : DurMaps) : IProp GF :=
  iprop(∃ n : Nat, pendBatchAt γ id g n S' W ∗ slotHeadW γ id g n ∗ slotTail γ id g (n + 1))

theorem slotFree_split (γ : RaftNames) (id : w64) (g : Nat) :
    slotFree (GF := GF) γ id g ⊣⊢ iprop(∃ n : Nat, slotTail γ id g n ∗ slotHeadW γ id g n) := .rfl

/-- (the B2 merge, 2026-11-29) A free generation's queue is empty: the next cut's place at `n`, with
every batch below `n` entered. -/
theorem SlotOk.queue_nil {Mq : GMap (Nat × Nat) SlotEnt} {g hd n : Nat} {Q : List RaftBatch}
    (H : SlotOk Mq g hd Q) (hf : Mq !! (g, n) = some .free)
    (hh : n = 0 ∨ Mq !! (g, n - 1) = some .entered) : Q = [] := by
  have hn := H.free_at hf
  rcases hh with h0 | he
  · exact List.eq_nil_of_length_eq_zero (by omega)
  · refine Classical.byContradiction fun hne => ?_
    have hpos : 0 < Q.length := List.length_pos_iff.mpr hne
    obtain ⟨_, _, Hqq, _, _⟩ := H
    have hq := Hqq (Q.length - 1) (Q[Q.length - 1]'(by omega)) (List.getElem?_eq_getElem (by omega))
    rw [show hd + (Q.length - 1) = n - 1 by omega] at hq
    rw [hq] at he; cases he

/-- (Lean helper) The head receipt against the queue's authority. -/
theorem slotHeadW_lookup (γ : RaftNames) (id : w64) (γs : SlotNames) (g n : Nat)
    (Mq : GMap (Nat × Nat) SlotEnt) :
    γ.reSlot !! id = some γs →
    ⊢ ghostMapAuth (GF := GF) γs.2.1 1 Mq -∗ slotHeadW γ id g n -∗
      ghostMapAuth γs.2.1 1 Mq ∗ ⌜n = 0 ∨ Mq !! (g, n - 1) = some SlotEnt.entered⌝ := by
  intro Hs
  iintro Hq Hh
  unfold slotHeadW
  icases Hh with (%H0 | ⟨%γs', %Hs', #He⟩)
  · iframe Hq; ipureintro; exact Or.inl H0
  · rw [Hs] at Hs'; cases Hs'
    icombine Hq He gives %HM
    iframe Hq; ipureintro; exact Or.inr HM

/-- **The durable half of node `id`'s protocol state at `S`** (I-1; `raftState`'s sealed body,
which adds the term counter's lower bound, amendment 3): half its promise authorities at the
entered maps, and the durable invariants of `S` over them. -/
def ownDurGhost (γ : RaftNames) (id : w64) (S : RaftState) : IProp GF :=
  iprop(∃ E : DurMaps, durShares γ id (1 : Qp).half E ∗ durPers γ id S E ∗
    -- (2026-11-01, stage II(d), approved stage-I repair) the slot invariant, for *enter*
    -- (2026-11-02 to 2026-11-29, #64: also `durI1`, I1 of the log at `S.wcommit`)
    slotInv γ id)

/-- (2026-11-30, #66/#67 S0) An acknowledgement promise. -/
def Prom.isAck : Prom → Bool
  | .ack _ _ => true
  | _ => false

/-- (2026-11-30, #66/#67 S0) **The durable invariants of `S` over the entered maps `E`, with
promises pending**: `S`'s invariants (`durPers`) over `E` with the promises `πp` entered -- campaign
records and votes, no acknowledgement -- each fresh after the ones before it and justified
(`promsJust`), which a restart enters (`raft_restart`). With `πp = []`, `durPers` (`durPers_R`).
What a client's durable state is after it wrote a `Ready`'s term and vote before its entries (#67's
term-first order, `cutState` at a write point with `tv`): the batch's vote cannot be entered before
the acknowledgements that precede it in the batch (the event history is in term order,
`EvSorted`), whose entries are not written yet; the restart enters the vote with the campaign
records before it, and the batch's acknowledgements, never sent, are lost. -/
def durPersR (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) : IProp GF :=
  iprop(∃ πp : List Prom, ⌜PromsFresh E πp ∧ (∀ p ∈ πp, p.isAck = false) ∧
      (∀ T d F, Aev.vote T d F ∈ E.evs → (E.voted !! T).isSome)⌝ ∗
    promsJust γ id E πp ∗
    (durPers γ id S (virt E πp) ∨
      -- (2026-11-30, #66 tier 2, T1) a campaign of `S.term` pending, never sent: the invariants given
      -- the node's win mark of `S.term`, which the vacancy mints (`raft_vacant_mint`)
      (⌜E.camps !! S.term = none ∧ (∃ x, (virt E πp).camps !! S.term = some x ∧ x ≠ campNone) ∧
          EvsOk S.term (virt E πp)⌝ ∗
        □ (winMark γ id S.term ={↑(raftLogN γ)}=∗ durPers γ id S (virt E πp)))))

instance durPersR_persistent (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) :
    Persistent (durPersR (GF := GF) γ id S E) := by
  unfold durPersR; infer_instance

/-- No promise pending. -/
theorem durPers_R (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) :
    durPers (GF := GF) γ id S E ⊢ durPersR γ id S E := by
  unfold durPersR
  iintro #H
  ihave %Hv : ⌜∀ T d F, Aev.vote T d F ∈ E.evs → (E.voted !! T).isSome⌝ $$ []
  · iunfold durPers at H
    icases H with ⟨%kd, %fp, %Hp, -⟩
    ipureintro; exact Hp.2.2.2.1.2.2.2
  iexists []
  isplitr; · ipureintro; exact ⟨PromsFresh_nil E, fun p h => (by cases h), Hv⟩
  isplitr; · unfold promsJust; iapply (BigSepL.bigSepL_nil).2; iempintro
  ileft; rw [virt_nil]; iexact H

/-- (2026-11-30, #66/#67 S0) **The durable half at `S`, its vote possibly pending**
(`ownDurGhost` with `durPersR`): what a node API client's durable state (`raftState`) holds, and
a cut at a write point that writes the term and vote gives. -/
def ownDurGhostR (γ : RaftNames) (id : w64) (S : RaftState) : IProp GF :=
  iprop(∃ E : DurMaps, durShares γ id (1 : Qp).half E ∗ durPersR γ id S E ∗ slotInv γ id)

theorem ownDurGhost_R (γ : RaftNames) (id : w64) (S : RaftState) :
    ownDurGhost (GF := GF) γ id S ⊢ ownDurGhostR γ id S := by
  unfold ownDurGhost ownDurGhostR
  iintro ⟨%E, Hsh, #Hd, #Hs⟩
  iexists E; iframe Hsh Hs
  iapply durPers_R $$ Hd

/-- (2026-11-30, #66/#67 S0) A pending list without acknowledgements keeps the maps'
acknowledgements (`durPersR`'s pending promises). -/
theorem virt_acks_noAck (W : DurMaps) (π : List Prom) :
    (∀ p ∈ π, p.isAck = false) → (virt W π).acks = W.acks := by
  induction π generalizing W with
  | nil => intro _; rfl
  | cons p π ih =>
    intro H
    rw [virt_cons, ih _ (fun q hq => H q (List.mem_cons_of_mem _ hq))]
    have Hp := H p List.mem_cons_self
    cases p with
    | vote _ _ _ _ => rfl
    | ack _ _ => simp [Prom.isAck] at Hp
    | camp _ _ _ => rfl
    | close _ => rfl

/-- **No node of `id` runs** (I-1, R2, R6, R8; the protocol part of `nodeVacant`): the half of
its virtual maps (the entered ones: its generation's queue is free), its whole generation with
the free queue slot, the leader-side authorities with their keys' campaigns, and the invariants
a restarted node's volatile half holds. -/
def raftIdSlot (γ : RaftNames) (id : w64) : IProp GF :=
  iprop(∃ (γs : SlotNames) (V : DurMaps) (g : Nat),
    ⌜γ.reSlot !! id = some γs⌝ ∗ ⌜id ≠ W64 0⌝ ∗
    ghostVar γs.1 (1 : Qp).half V ∗ slotLive γ id 1 g ∗ slotFree γ id g ∗
    slotInv γ id ∗ raftCommitInv γ ∗ rdCredInv γ ∗
    (∃ (γm : GName) (terms : GMap w64 TermRec), ⌜γ.reTerms !! id = some γm⌝ ∗ ghostMapAuth γm 1 terms ∗
      [∗map] t ↦ x ∈ terms, t ↪[γm]□ x ∗ campKey γ id t) ∗
    (∃ (γw : GName) (wins : GMap w64 (GSet w64)), ⌜γ.reWins !! id = some γw⌝ ∗ ghostMapAuth γw 1 wins ∗
      [∗map] t ↦ q ∈ wins, t ↪[γw]□ q ∗ campKey γ id t) ∗
    (∃ (γl : GName) (lcm : GMap w64 GName), ⌜γ.reLcm !! id = some γl⌝ ∗ ghostMapAuth γl 1 lcm ∗
      [∗map] t ↦ γc ∈ lcm, t ↪[γl]□ γc ∗ campKey γ id t) ∗
    (∃ (γl : GName) (rqm : GMap w64 GName), ⌜γ.reRdq !! id = some γl⌝ ∗ ghostMapAuth γl 1 rqm ∗
      [∗map] t ↦ γq ∈ rqm, t ↪[γl]□ γq ∗ campKey γ id t))

section crash3
variable [CrashGS GF]

/-- (2026-11-21, the crash invariant) **A share `q` of the generation `g` of an arm of node `id`**:
the client's and `run`'s (half each of the view's half); the invariant keeps the slot's share
(`slotLive 1 g`). What *enter* and the cut read the generation through, and the stop bumps. -/
def genView (γ : RaftNames) (id : w64) (x : CrashNames) (q : Qp) (g : Nat) : IProp GF :=
  iprop(nodeCrashInv γ id x ∗ ghostVar x.g q.half g)

instance genView_fractional (γ : RaftNames) (id : w64) (x : CrashNames) (g : Nat) :
    Fractional (fun q => genView (GF := GF) γ id x q g) where
  fractional p q := by
    unfold genView
    constructor
    · iintro ⟨#Hi, Hv⟩
      icases ((ghostVar_half_fractional (GF := GF) x.g g).fractional p q).1 $$ Hv with ⟨H1, H2⟩
      iframe Hi H1 H2
    · iintro ⟨⟨#Hi, H1⟩, ⟨-, H2⟩⟩
      iframe Hi
      iapply ((ghostVar_half_fractional (GF := GF) x.g g).fractional p q).2
      iframe H1 H2

/-- (2026-11-21, the crash invariant) **No node of `id` runs, armed** (`nodeVacantA`'s body): the
views of the six pieces, which are in the arm's crash invariant, the generation's queue free, and
the invariants the slot's are. What a stop gives back and a start or restart takes. -/
def raftArmed (γ : RaftNames) (id : w64) (x : CrashNames) : IProp GF :=
  iprop(∃ (V : DurMaps) (g : Nat) (terms : GMap w64 TermRec) (wins : GMap w64 (GSet w64))
      (lcm rqm : GMap w64 GName) (D : RaftState), ⌜id ≠ W64 0⌝ ∗
    ghostVar x.v (1 : Qp).half V ∗ ghostVar x.g (1 : Qp).half g ∗
    ghostVar x.t (1 : Qp).half terms ∗ ghostVar x.w (1 : Qp).half wins ∗
    ghostVar x.l (1 : Qp).half lcm ∗ ghostVar x.q (1 : Qp).half rqm ∗
    -- (2026-11-30, #66 tier 2, T2 step 2b) the last cut state's variable, whole
    ghostVar x.d 1 D ∗
    slotFree γ id g ∗ nodeCrashInv γ id x ∗ slotInv γ id ∗ raftCommitInv γ ∗ rdCredInv γ)

/-- (2026-11-21, the crash invariant) **An arm's crash token**: what turns the dead generation's
`crashed` into the vacant slot (`raft_crash`). -/
def raftCrashTok (γ : RaftNames) (id : w64) (x : CrashNames) : IProp GF :=
  iprop(dghostVar x.tok (DFrac.own 1) () ∗ nodeCrashInv γ id x ∗ slotInv γ id ∗ raftCommitInv γ ∗
    rdCredInv γ ∗ ⌜id ≠ W64 0⌝)

/-- (hNS H4, 2026-12-07) **A vacancy's arm is its crash token's** while the generation runs: both hold
an arm of `id`'s crash invariant, and two live arms of one id are one (`nodeCrashInv_agree`). (Without
`notCrashed` it is false: a crash and a re-arm give a vacancy at fresh names beside the old token.) -/
theorem raftArmed_crashTok_agree (E : CoPset) (γ : RaftNames) (id : w64) (x y : CrashNames) :
    ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ raftArmed (GF := GF) γ id x -∗ raftCrashTok γ id y ={E}=∗
      notCrashed ∗ raftArmed γ id x ∗ raftCrashTok γ id y ∗ ⌜x = y⌝ := by
  intro HE
  iintro Hnc Ha Ht
  unfold raftArmed raftCrashTok
  icases Ha with ⟨%V, %g, %terms, %wins, %lcm, %rqm, %D, %Hnz, Hv, Hg, Htm, Hw, Hl, Hq, Hd, Hsf, #Hix,
    #Hsi, #Hrc, #Hrd⟩
  icases Ht with ⟨Htok, #Hiy, #Hsi', #Hrc', #Hrd', %Hnz'⟩
  imod nodeCrashInv_agree E γ id x y HE $$ Hnc Hix Hiy with ⟨Hnc, %Hxy⟩
  imodintro
  iframe Hnc
  isplitl [Hv Hg Htm Hw Hl Hq Hd Hsf]
  · iexists V, g, terms, wins, lcm, rqm, D
    isplitr; · ipureintro; exact Hnz
    iframe Hv Hg Htm Hw Hl Hq Hd Hsf Hix Hsi Hrc Hrd
  isplitl [Htok]
  · iframe Htok Hiy Hsi' Hrc' Hrd'; ipureintro; exact Hnz'
  ipureintro; exact Hxy

/-- (2026-11-30, #66 tier 2, T2 step 2b) **A start sets the last cut state**: the arm's variable,
whole, as its two views (the volatile half's `durWit`, the `RawNode`'s) at `S`. -/
theorem dview_start (γ : RaftNames) (id : w64) (x : CrashNames) (D S : RaftState) :
    ⊢ nodeCrashInv (GF := GF) γ id x -∗ ghostVar x.d 1 D ==∗
      cview γ id CrashNames.d (1 : Qp).half S ∗ cview γ id CrashNames.d (1 : Qp).half S := by
  iintro #Hi Hd
  imod ghostVar_update S x.d D $$ Hd with Hd
  icases (ghostVar_split_half x.d 1 S).1 $$ Hd with ⟨H1, H2⟩
  imodintro
  unfold cview
  isplitl [H1]
  · iexists x; iframe Hi H1
  · iexists x; iframe Hi H2

/-- (2026-11-30, T2 step 2b) **The cut**: the two views of the last cut state agree, and are set
together to the cut state `S`. -/
theorem dview_update (E : CoPset) (γ : RaftNames) (id : w64) (D1 D2 S : RaftState) :
    ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ cview (GF := GF) γ id CrashNames.d (1 : Qp).half D1 -∗
      cview γ id CrashNames.d (1 : Qp).half D2 ={E}=∗
      notCrashed ∗ ⌜D1 = D2⌝ ∗ cview γ id CrashNames.d (1 : Qp).half S ∗
        cview γ id CrashNames.d (1 : Qp).half S := by
  intro HE
  iintro Hnc H1 H2
  unfold cview
  icases H1 with ⟨%x1, #Hi1, H1⟩
  icases H2 with ⟨%x2, #Hi2, H2⟩
  imod nodeCrashInv_agree E γ id x1 x2 HE $$ Hnc Hi1 Hi2 with ⟨Hnc, %Hx⟩
  subst Hx
  icombine H1 H2 gives %HD
  imod ghostVar_update_halves S x1.d _ _ $$ H1 H2 with ⟨H1, H2⟩
  imodintro
  iframe Hnc
  isplitr; · ipureintro; exact HD.2
  isplitl [H1]
  · iexists x1; iframe Hi1 H1
  · iexists x1; iframe Hi1 H2

/-- (2026-11-30, T2 step 2b) **A stop joins the two views of the last cut state** into the arm `x`'s
variable, whole (`raftArmed`'s). -/
theorem dview_join (E : CoPset) (γ : RaftNames) (id : w64) (x : CrashNames) (D1 D2 : RaftState) :
    ↑(crashNs γ id) ⊆ E →
    ⊢ notCrashed -∗ nodeCrashInv (GF := GF) γ id x -∗
      cview γ id CrashNames.d (1 : Qp).half D1 -∗ cview γ id CrashNames.d (1 : Qp).half D2 ={E}=∗
      notCrashed ∗ ∃ D : RaftState, ghostVar x.d 1 D := by
  intro HE
  iintro Hnc #Hi H1 H2
  unfold cview
  icases H1 with ⟨%x1, #Hi1, H1⟩
  icases H2 with ⟨%x2, #Hi2, H2⟩
  imod nodeCrashInv_agree E γ id x x1 HE $$ Hnc Hi Hi1 with ⟨Hnc, %Hx1⟩
  imod nodeCrashInv_agree E γ id x x2 HE $$ Hnc Hi Hi2 with ⟨Hnc, %Hx2⟩
  subst Hx1 Hx2
  icombine H1 H2 gives %HD
  obtain ⟨-, HD⟩ := HD
  subst HD
  imodintro
  iframe Hnc
  iexists D1
  iapply (ghostVar_split_half x.d 1 D1).2
  iframe H1 H2

/-! ### The volatile divergence clause (2026-11-30, #66 tier 2, T2 stage 1b: F4)

A node's volatile half knows, of every position of its log that the last cut's durable state `D0`
does not hold (`DNew`), a **witness**: the log of a leader `L'` not below `D0`'s term that holds the
entry, which either is of `L'`'s own term (or `L'` is `D0`'s term), or follows an acknowledgement the
node entered at `L'` (F1/F3; until 2026-12-01, T2 phase 4b, also the message that carried it). The
cut (`cutWitV_cut`, `Protocol/CutWitV.lean`) turns the witness of a batch's first new position into
`cutWitM`, what the lag cut laws take (`/shared/tmp/i66/tier2-plan.md` 2.4; the packet's "T2"). -/

/-- (2026-11-30, #66 tier 2, T2) **A position `f` new to the durable state `D0`**: above its base,
and not in its log with `f`'s term. -/
def DNew (D0 : RaftState) (f : entryID) : Prop :=
  uint.Z D0.base.index' < uint.Z f.index' ∧ plogTermAt D0.base D0.ents f.index' ≠ some f.term'

/-- (2026-11-30, #66 tier 2, T2) **The witness of a position `f` new to `D0`** (`cutWitM`'s body for
one position): a leader's full log `X` of a term `L'` not below `D0`'s holding `f`; `L'` is `D0`'s
term or not above `f`'s term, or node `id` has an acknowledgement of `L'` entered; for the base (`b`),
the leader's commit at `f`. (Until 2026-12-01, T2 phase 4b, also the interim case of a message of `L'` to
`id` that carried `f`, `MsgCarries`: the receive now turns the message's F3, `msgF3`, into one of the
others, `durWit_accept`, `durWit_restore`.)
(2026-11-30, T2 step 2b) Or, for an entry (not the base), `f` is a position of the bootstrap log: a
booted node's last cut state is `RaftState.init`, against which the bootstrap entries are new, with
no leader to witness them (they are committed from the start: `okL`'s third case). -/
def witE (γ : RaftNames) (id : w64) (D0 : RaftState) (f : entryID) (b : Bool) : IProp GF :=
  iprop((∃ (L' : w64) (X : List EntryM), leadFull γ L' X ∗
    ⌜uint.Z D0.term ≤ uint.Z L' ∧ plogTermAt base0 X f.index' = some f.term'⌝ ∗
    (⌜L' = D0.term ∨ uint.Z L' ≤ uint.Z f.term'⌝ ∨ ∃ i, ackFrag γ id L' i) ∗
    (⌜b = false⌝ ∨ commitIn γ X f.index' L')) ∨
    ⌜b = false ∧ plogTermAt base0 γ.reBoot f.index' = some f.term'⌝)

/-- (2026-11-30, #66 tier 2, T2) **The volatile divergence clause** of a log `(b, l)` against the
last cut's durable state `D0`: the base, if new to `D0`, has a witness with the leader's commit at
it (A); every entry of the log new to `D0` has a witness (B). -/
def cutWitV (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l : List EntryM) : IProp GF :=
  iprop(□ ((⌜DNew D0 b⌝ -∗ witE γ id D0 b true) ∗
    ∀ e, ⌜e ∈ l ∧ DNew D0 (entId e)⌝ -∗ witE γ id D0 (entId e) false))

instance cutWitV_persistent (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID)
    (l : List EntryM) : Persistent (cutWitV (GF := GF) γ id D0 b l) := by
  unfold cutWitV; infer_instance

/-- (2026-11-30, #66 tier 2, T2 stage 1b) **The volatile divergence clause of a node at `s`**: against
the last cut's durable state `D0`, not above its term, `s`'s log's (`cutWitV`). `D0` is bound by the
generation's ghost variable `CrashNames.d` (step 2b): this half's view, the other in the `RawNode` at
`rs.dur` (`ownRawNode`'s `Hdd`); they agree at the cut, which sets both. `ownRaftGhost`'s last conjunct
(step 2a; persistent, with `D0` free, until step 2b). -/
def durWit (γ : RaftNames) (id : w64) (s : PState) : IProp GF :=
  iprop(∃ D0 : RaftState, cview γ id CrashNames.d (1 : Qp).half D0 ∗
    cutWitV γ id D0 s.base s.log ∗ ⌜uint.Z D0.term ≤ uint.Z s.term⌝)

/-- (2026-12-01, #66 tier 2, T2 stage 3) **A `Ready`'s lag cut witness, as the `RawNode` hands it
out** (`ownRawNodeReady_handout`): the volatile divergence clause of the node's log `(b, l)` against
the durable state `D` the batch is cut from (`ownRaftGhost_cut`'s), with (H1) the batch's snapshot,
if any, the volatile base, and (H2) without one, its first entry in the volatile log. What
`cutWitV_cut` turns into the lag cut's witness, `cutWitM` (`lagWit_cutWitM`, `Protocol/CutWitV.lean`),
carried to the node API's lag cut laws by `readyCut` and `readyEnterAt`. -/
def lagWit (γ : RaftNames) (id : w64) (D : RaftState) (snap : Option SnapshotM) (es : List EntryM) :
    IProp GF :=
  iprop(∃ (b : entryID) (l : List EntryM), cutWitV γ id D b l ∗
    ⌜(∀ sn, snap = some sn → entryID.mk sn.Metadata'.Term' sn.Metadata'.Index' = b) ∧
      (snap = none → ∀ e0, es.head? = some e0 → e0 ∈ l)⌝)

instance lagWit_persistent (γ : RaftNames) (id : w64) (D : RaftState) (snap : Option SnapshotM)
    (es : List EntryM) : Persistent (lagWit (GF := GF) γ id D snap es) := by
  unfold lagWit; infer_instance

/-- (2026-12-28, joining a bootstrapped cluster) **The node is no member up to the bootstrap log's
end** (persistent, dynamic mode): by recorded decisions `Ms`, the configuration after every prefix of the
bootstrap log, the whole included, does not have `id` as a voter or a learner. What keeps a joiner that has not caught up
with the bootstrap log from campaigning. Not true of every cluster (a client may decide any change at a
bootstrap entry): the joiner's start takes it from the decisions already recorded. -/
def noBootVoter (γ : RaftNames) (id : w64) : IProp GF :=
  iprop(∃ (D : DynCfg) (Ms : DecMap), ⌜γ.dyn = some D ∧
      ∀ n, n ≤ γ.reBoot.length → ∃ c, D.fold Ms (γ.reBoot.take n) = some c ∧ id ∉ c.ids⌝ ∗
    decLb γ Ms)

instance noBootVoter_persistent (γ : RaftNames) (id : w64) :
    Persistent (noBootVoter (GF := GF) γ id) := by
  unfold noBootVoter; infer_instance

/-- (2026-12-28) **Whether the node at hand may lag** (`joinLag`): an implicit mode of a node's ghost
state, off unless given. A node started with the bootstrap log within its log has it off, and then its
full log always starts with the bootstrap log (`bootIn_off`), as every node's did until 2026-12-28; a
joiner's start turns it on. -/
class LagMode where
  lag : Bool

/-- No lagging: the mode wherever none is named. -/
instance (priority := low) LagMode.off : LagMode := ⟨false⟩

variable [LagMode]

/-- (2026-12-28) **A lagging joiner** (persistent): a node added after bootstrap, whose full log `F` is
still shorter than the bootstrap log. A follower, in an untraced cluster that sends snapshots. -/
def joinLag (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM) : IProp GF :=
  iprop(⌜LagMode.lag = true ∧ γ.reTrace = none ∧ γ.reNoSnap = false ∧ s.role = .follower ∧
      F.length < γ.reBoot.length⌝ ∗
    noBootVoter γ id)

instance joinLag_persistent (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM) :
    Persistent (joinLag (GF := GF) γ id s F) := by
  unfold joinLag; infer_instance

/-- (2026-12-28) **The bootstrap log in a node's full log `F`**: its prefix (the commit index past it in a
traced cluster), or the node a lagging joiner. -/
def bootIn (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM) : IProp GF :=
  iprop(⌜γ.reBoot <+: F ∧ (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit)⌝ ∨
    joinLag γ id s F)

instance bootIn_persistent (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM) :
    Persistent (bootIn (GF := GF) γ id s F) := by
  unfold bootIn; infer_instance

/-- A node that is no follower has the bootstrap log. -/
theorem bootIn_nonfol (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM)
    (h : s.role ≠ .follower) :
    bootIn (GF := GF) γ id s F ⊢
      ⌜γ.reBoot <+: F ∧ (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit)⌝ := by
  unfold bootIn joinLag
  iintro (%H | ⟨%H, -⟩)
  · ipureintro; exact H
  · exact absurd H.2.2.2.1 h

/-- A node of a traced cluster, or of one that sends no snapshots, has the bootstrap log. -/
theorem bootIn_mode (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM)
    (h : γ.reTrace ≠ none ∨ γ.reNoSnap = true) :
    bootIn (GF := GF) γ id s F ⊢
      ⌜γ.reBoot <+: F ∧ (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit)⌝ := by
  unfold bootIn joinLag
  iintro (%H | ⟨%H, -⟩)
  · ipureintro; exact H
  · rcases h with h | h
    · exact absurd H.2.1 h
    · rw [H.2.2.1] at h; cases h

/-- `bootIn` at a state with the role, or a follower's, and a commit index no lower. -/
theorem bootIn_mono (γ : RaftNames) (id : w64) (s s' : PState) (F : List EntryM)
    (hr : s.role = .follower → s'.role = .follower) (hc : uint.Z s.commit ≤ uint.Z s'.commit) :
    bootIn (GF := GF) γ id s F ⊢ bootIn γ id s' F := by
  unfold bootIn joinLag
  iintro (%H | ⟨%H, #Hn⟩)
  · ileft; ipureintro; exact ⟨H.1, fun h => Int.le_trans (H.2 h) hc⟩
  · iright; iframe Hn; ipureintro; exact ⟨H.1, H.2.1, H.2.2.1, hr H.2.2.2.1, H.2.2.2.2⟩

/-- **A node whose mode is off has the bootstrap log.** -/
theorem bootIn_off (γ : RaftNames) (id : w64) (s : PState) (F : List EntryM) (h : LagMode.lag = false) :
    bootIn (GF := GF) γ id s F ⊢
      ⌜γ.reBoot <+: F ∧ (γ.reTrace ≠ none → (γ.reBoot.length : Int) ≤ uint.Z s.commit)⌝ := by
  unfold bootIn joinLag
  iintro (%H | ⟨%H, -⟩)
  · ipureintro; exact H
  · rw [H.1] at h; cases h

def ownLogGhost (γ : RaftNames) (id : w64) (s : PState) (kl : Option w64) (W : DurMaps) :
    IProp GF :=
  iprop(∃ γm, ∃ (terms : GMap w64 TermRec),
    ∃ (fp : List EntryM), ∃ γw,
    ∃ (wins : GMap w64 (GSet w64)),
    "%Htname"  ∷ ⌜γ.reTerms !! id = some γm⌝ ∗
    "Hterms"   ∷ cview γ id CrashNames.t (1 : Qp).half terms ∗
    "#Htfrags" ∷ ([∗map] t ↦ γt ∈ terms, t ↪[γm]□ γt ∗ campKey γ id t) ∗
    "%Hterms_ok" ∷ ⌜TermsOk terms s⌝ ∗
    "Htlog"    ∷ leadLogOwn γ s terms ∗
    -- 2026-10-31 (durability stage I-1): the promise maps are the virtual ones `W` (entered,
    -- queued and pending), pure; their authorities are in the slot and the durable half
    "%Hacks_term" ∷ ⌜AcksTerm s W.acks⌝ ∗
    "#Hacks_ok" ∷ acksOk γ s W.acks ∗
    "%Hlog_ok" ∷ ⌜LogOk s⌝ ∗
    "#Hrecs"   ∷ logRecs γ s.base s.log ∗
    "#Hmatched" ∷ matchedOk γ id s fp ∗
    "#Hcommit" ∷ commitIn γ (fp ++ s.log) s.commit s.term ∗
    "#Hbase"   ∷ baseOk γ s.base ∗
    -- 2026-10-03: the full log, campaign records, vote-time logs and the histories of
    -- acknowledgements
    "%Hfull"   ∷ ⌜FullOk s.base fp ∧ PlogWf s.base s.log ∧
                   TermsLe s (fp ++ s.log)⌝ ∗
    "#Hfrecs"  ∷ logRecs γ base0 fp ∗
    "%Hcamps_ok" ∷ ⌜∀ T, (W.camps !! T).isSome → uint.Z T ≤ uint.Z s.term⌝ ∗
    "#Hcown"   ∷ campOwn γ id W.camps s (fp ++ s.log) ∗
    -- 2026-11-24 (the leader-completeness law): the campaign record of the term, a prefix of the
    -- full log unless another node leads the term
    "#Hclink"  ∷ campLink γ id W.camps s.term (fp ++ s.log) ∗
    "#Hvlogs_ok" ∷ vlogsOk γ s W.acks W.vlogs ∗
    "#Hhists"  ∷ histsOk γ s kl (fp ++ s.log) W.acks ∗
    -- 2026-10-05: winning quorums and the known leader
    "%Hwname"  ∷ ⌜γ.reWins !! id = some γw⌝ ∗
    "Hwins"    ∷ cview γ id CrashNames.w (1 : Qp).half wins ∗
    -- 2026-10-31 (R6): the quorums' elements, for the slot at a stop
    "#Hwfrags" ∷ ([∗map] t ↦ q ∈ wins, t ↪[γw]□ q ∗ campKey γ id t) ∗
    "%Hwins_ok" ∷ ⌜WinsOk wins s⌝ ∗
    "#Hkl"     ∷ klOk γ id s kl ∗
    -- 2026-10-05: the event history, the commit invariant, and the committed prefix as
    -- entries, a prefix of the global log (2026-10-31: the history's invariants over `W`)
    "%Hevs"    ∷ ⌜EvsOk s.term W⌝ ∗
    "#Hinv"    ∷ raftCommitInv γ ∗
    "#Hcmt"    ∷ isCommitted γ (cprefix fp s) ∗
    -- 2026-10-14 (stage B5): a candidate's and a leader's acknowledgements of their term
    "%Hlacks"  ∷ ⌜LeadAcksOk s W.acks⌝ ∗
    -- 2026-10-16 (stage R8b, D12): the full log starts with the bootstrap log (with `TermsLe`
    -- a non-empty one puts the term at `≥ 1`, `ownLogGhost_boot`). 2026-11-26 (#33 parity B1,
    -- the bootstrapped start): no longer that the commit index is past it, which a node started
    -- at commit `0` over its storage's bootstrap entries (`HardState{Term:1}`) does not have;
    -- that only in a traced cluster, where `RawNode.Bootstrap` commits it.
    -- 2026-12-28: or the node is a lagging joiner (`joinLag`), added after bootstrap with an empty
    -- log and not caught up with the bootstrap log yet.
    "#Hboot"   ∷ bootIn γ id s (fp ++ s.log))

-- Not `Timeless` since 2026-10-05: it holds the invariant `raftCommitInv`.

/-- A role other than follower has voted for itself; a candidate has no leader.
(Invariants of every reachable state, 2026-10-03; used for the self-vote of a candidate
and in `Step.win`.) -/
def RoleOk (id : w64) (s : PState) : Prop :=
  (s.role ≠ .follower → s.vote = id) ∧
  (s.role = .candidate → s.lead = W64 0)

def ownRaftGhost (γ : RaftNames) (id : w64) (s : PState) (md : Bool := false) : IProp GF :=
  iprop(∃ (γs : SlotNames) (V : DurMaps) (πc : List Prom) (kl : Option w64),
    -- 2026-10-31 (durability stage I-1, R2, R7): the node's slot, its half of the virtual maps
    -- `V` (the entered promises with the queued batch applied), the promises made since the last
    -- cut `πc`, fresh, with their justifications; the invariants below are over `virt V πc`
    "%Hsname" ∷ ⌜γ.reSlot !! id = some γs⌝ ∗
    "#Hslot"  ∷ slotInv γ id ∗
    "Hvirt"   ∷ cview γ id CrashNames.v (1 : Qp).half V ∗
    "#Hpend"  ∷ promsJust γ id V πc ∗
    "%Hfresh" ∷ ⌜PromsFresh V πc⌝ ∗
    "%Hidnz"  ∷ ⌜id ≠ W64 0⌝ ∗
    "%Hhist"  ∷ ⌜VoteHistOk (virt V πc).voted s⌝ ∗
    -- 2026-10-31 (R7, R9): each message's facts, outright or behind the virtual maps' fragments
    "#Hout"   ∷ ([∗list] m ∈ s.outbox, outMsgOk γ id s πc (virt V πc) m) ∗
    "#Htally" ∷ ([∗map] v ↦ _u ∈ toMap (granted s.votes), isVote γ v s.term id) ∗
    "#Hlead"  ∷ leaderWit γ id s ∗
    "Hlg"     ∷ ownLogGhost γ id s kl (virt V πc) ∗
    "%Hlead_ok" ∷ ⌜LeadOk id s⌝ ∗
    "%Hfollower_votes" ∷ ⌜FollowerVotesOk s⌝ ∗
    "%Hrole_ok" ∷ ⌜RoleOk id s⌝ ∗
    -- 2026-10-12 (read-index): the commit lower bounds of the terms it led
    "Hlcm"     ∷ lcmOwn γ id s ∗
    -- 2026-10-12: the read-index ghost state
    "Hrd"      ∷ rdOwn γ id s ∗
    -- 2026-10-14 (reconfiguration stage B5): the mode, `md` (`false` by default: the code's
    -- ghost state is static, `γ.reDyn = none`, `ownRaftGhost_static`)
    "%Hmode"   ∷ ⌜γ.reDyn.isSome = md⌝ ∗
    -- 2026-11-30 (#66 tier 2, T2 stage 1b, step 2a): the volatile divergence clause (step 2b: with
    -- the last cut state's view, spatial)
    "Hdw"      ∷ durWit γ id s)

-- Not `Timeless` since 2026-10-05: `ownLogGhost` holds the invariant `raftCommitInv`.

/-- (2026-10-31, durability stage I-1; review 1's N3: the signature every step lemma's proof
uses.) -/
theorem ownRaftGhost_intro (γ : RaftNames) (id : w64) (s : PState) (γs : SlotNames)
    (V : DurMaps) (πc : List Prom) (kl : Option w64) {md : Bool} :
    γ.reSlot !! id = some γs →
    id ≠ W64 0 →
    γ.reDyn.isSome = md →
    PromsFresh V πc →
    ⊢ slotInv (GF := GF) γ id -∗
      cview γ id CrashNames.v (1 : Qp).half V -∗
      promsJust γ id V πc -∗
      ⌜VoteHistOk (virt V πc).voted s⌝ -∗
      ([∗list] m ∈ s.outbox, outMsgOk γ id s πc (virt V πc) m) -∗
      ([∗map] v ↦ _u ∈ toMap (granted s.votes), isVote γ v s.term id) -∗
      leaderWit γ id s -∗
      ownLogGhost γ id s kl (virt V πc) -∗
      ⌜LeadOk id s⌝ -∗
      ⌜FollowerVotesOk s⌝ -∗
      ⌜RoleOk id s⌝ -∗
      lcmOwn γ id s -∗
      rdOwn γ id s -∗
      durWit γ id s -∗
      ownRaftGhost γ id s md := by
  intro Hname Hidnz Hmode Hfr
  unfold ownRaftGhost
  iintro #H0 H1 #H2 %H3 #H4 #H5 #H6 H7 %H8 %H9 %H11 H12 H13 H14
  iexists γs, V, πc, kl
  isplitr; · ipureintro; exact Hname
  isplitr; · iexact H0
  isplitl [H1]; · iexact H1
  isplitr; · iexact H2
  isplitr; · ipureintro; exact Hfr
  isplitr; · ipureintro; exact Hidnz
  isplitr; · ipureintro; exact H3
  isplitr; · iexact H4
  isplitr; · iexact H5
  isplitr; · iexact H6
  isplitl [H7]; · iexact H7
  isplitr; · ipureintro; exact H8
  isplitr; · ipureintro; exact H9
  isplitr; · ipureintro; exact H11
  isplitl [H12]; · iexact H12
  isplitl [H13]; · iexact H13
  isplitr; · ipureintro; exact Hmode
  iexact H14

/-- The mode of a node's ghost state. -/
theorem ownRaftGhost_mode (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ ⌜γ.reDyn.isSome = md⌝ := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ipureintro; exact Hmode

/-- The code's ghost state is static. -/
theorem ownRaftGhost_static (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s -∗ ⌜γ.reDyn = none⌝ := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ipureintro
  cases h : γ.reDyn with
  | none => rfl
  | some _ => rw [h] at Hmode; cases Hmode

/-- A non-leader does not record itself as leader. -/
theorem ownRaftGhost_lead_ok (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ ⌜LeadOk id s⌝ := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ipureintro; exact Hlead_ok

/-- A follower's tally is empty. -/
theorem ownRaftGhost_follower_votes (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ ⌜FollowerVotesOk s⌝ := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  ipureintro; exact Hfollower_votes

theorem matchedOk_eq (γ : RaftNames) (id : w64) (s1 s2 : PState) (fp : List EntryM) :
    s2.role = s1.role →
    s2.term = s1.term →
    s2.matched = s1.matched →
    s2.log = s1.log →
    ⊢ matchedOk (GF := GF) γ id s1 fp -∗ matchedOk γ id s2 fp := by
  intro H1 H2 H3 H4
  unfold matchedOk; rw [H1, H2, H3, H4]
  iintro H; iexact H

/-- An outbox message's facts, behind the virtual maps' fragments. -/
theorem outMsgOk_wand (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) :
    outMsgOk (GF := GF) γ id s πc W m ⊢ □ (durFrags γ id W -∗ isMessage γ m) := by
  unfold outMsgOk
  iintro (#H | ⟨#H, %_, %_⟩)
  · imodintro; iintro -; iexact H
  · iexact H

/-- At role leader, a message to another node has its facts outright (R9). -/
theorem outMsgOk_leader (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) (Hrole : s.role = .leader) :
    outMsgOk (GF := GF) γ id s πc W m ⊢ ⌜m.dst ≠ id⌝ -∗ isMessage γ m := by
  unfold outMsgOk
  iintro (#H | ⟨#_, %Hp, %_⟩) %Hd
  · iexact H
  · exact absurd Hrole (Hp Hd).1

/-- Everything in a node's outbox was legitimately put there: its facts, once the node's virtual
maps `W` are entered (2026-10-31, durability stage I-1, R7; the drained messages' wands are
discharged by `raft_enter`'s fragments). -/
theorem ownRaftGhost_outbox (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      ∃ W, [∗list] m ∈ s.outbox, □ (durFrags γ id W -∗ isMessage γ m) := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  iexists (virt V πc)
  iapply (BigSepL.bigSepL_mono (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc (virt V πc) m)
    fun _ => outMsgOk_wand γ id s πc (virt V πc) _) $$ Hout

/-- **A leader's messages need no promise of its own** (2026-10-31, durability R9; F3, "the leader
sends first"): at role leader, every message of the outbox to another node has its facts outright,
before the batch it is in is entered. -/
theorem ownRaftGhost_leader_outbox (γ : RaftNames) (id : w64) (s : PState) :
    s.role = .leader →
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      [∗list] m ∈ s.outbox, ⌜m.dst ≠ id⌝ -∗ isMessage γ m := by
  intro Hrole
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  iapply (BigSepL.bigSepL_mono (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc (virt V πc) m)
    fun _ => outMsgOk_leader γ id s πc (virt V πc) _ Hrole) $$ Hout

/-- (antithesis parity B2, E1) **A message of no `PendTy` type has its facts outright**, at any role:
only a vote request, a granted vote and an accepting acknowledgement wait for the node's promises. -/
theorem outMsgOk_early (γ : RaftNames) (id : w64) (s : PState) (πc : List Prom) (W : DurMaps)
    (m : Msg) (Hty : ¬ PendTy m.ty) :
    outMsgOk (GF := GF) γ id s πc W m ⊢ isMessage γ m := by
  unfold outMsgOk
  iintro (#H | ⟨-, -, %Hp⟩)
  · iexact H
  · exact absurd Hp Hty

/-- (antithesis parity B2, E1) **The outbox's messages of no `PendTy` type have their facts outright**,
before the batch they are in is entered (`ownRaftGhost_leader_outbox`'s counterpart by type). -/
theorem ownRaftGhost_early_outbox (γ : RaftNames) (id : w64) (s : PState) :
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗
      [∗list] m ∈ s.outbox, ⌜¬ PendTy m.ty⌝ -∗ isMessage γ m := by
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  iapply (BigSepL.bigSepL_mono (Φ := fun _ m => outMsgOk (GF := GF) γ id s πc (virt V πc) m)
    fun _ => by
      iintro #H %Hty
      iapply outMsgOk_early γ id s πc (virt V πc) _ Hty $$ H) $$ Hout

theorem ownRaftGhost_isLeader (γ : RaftNames) (id : w64) (s : PState) :
    s.role = .leader →
    ⊢ ownRaftGhost (GF := GF) γ id s md -∗ isLeader γ id s.term := by
  intro Hrole
  unfold ownRaftGhost
  iintro ⟨%γs, %V, %πc, %kl, H⟩
  iNamed H
  unfold leaderWit; simp only [Hrole]
  iexact Hlead


/-! ### The volatile divergence clause's laws (2026-11-30, #66 tier 2, T2 stage 1b; moved from
`CutWitV.lean` for step 2a: `ownRaftGhost`'s steps use them). The message-dependent ones
(`cutWitV_accept`, `cutWitV_restore`, `durWit_accept`, `durWit_restore`) are in `Refinement.lean`,
after `isMessage_app_inv`; the cut-side lemma stays in `CutWitV.lean`. -/

/-- A position at or above a durable state's base reads its log as its full log `F`. -/
theorem durFull_termAt (S : RaftState) (F : List EntryM) (j : w64) :
    DurFull S F → uint.Z S.base.index' ≤ uint.Z j →
    plogTermAt S.base S.ents j = plogTermAt base0 F j := by
  intro ⟨He, Hf⟩ Hj
  have h := full_term_at S.base (F.take (uint.nat S.base.index')) (F.drop (uint.nat S.base.index'))
    j Hf Hj
  rw [List.take_append_drop] at h
  rw [He, h]

/-- An entry of a log `(b, l)` is at its index in the full log `fp ++ l`. -/
theorem plogTermAt_full_mem (b : entryID) (fp l : List EntryM) (e : EntryM) :
    FullOk b fp → PlogWf b l → e ∈ l → plogTermAt base0 (fp ++ l) e.Index' = some e.Term' := by
  intro Hfp Hwf Hel
  obtain ⟨k, Hk⟩ := List.getElem?_of_mem Hel
  have Hki := Hwf k e Hk
  rw [full_term_at b fp l e.Index' Hfp (by push_cast at Hki; omega)]
  exact plogTermAt_lookup b l e.Index' k e Hk Hki

/-- A position of a durable state's full log is not new to it. -/
theorem not_DNew_of_full (D0 : RaftState) (F : List EntryM) (f : entryID) :
    DurFull D0 F → plogTermAt base0 F f.index' = some f.term' → ¬ DNew D0 f := by
  intro HD Hf ⟨Hlt, Hne⟩
  exact Hne (by rw [durFull_termAt D0 F f.index' HD (by omega), Hf])

/-- The entries `truncateAndAppend` leaves are the log's or the batch's. -/
theorem plogTruncateAppend_mem (b : entryID) (es ents : List EntryM) (e : EntryM) :
    e ∈ plogTruncateAppend b es ents → e ∈ es ∨ e ∈ ents := by
  cases ents with
  | nil => intro h; simp only [plogTruncateAppend] at h; exact Or.inl h
  | cons e0 rest =>
    intro h
    simp only [plogTruncateAppend] at h
    rcases List.mem_append.1 h with h1 | h1
    · exact Or.inl (List.mem_of_mem_take h1)
    · exact Or.inr h1

/-- The entries `maybeAppend` leaves are the log's or the batch's. -/
theorem plogMaybeAppend_mem (b : entryID) (es : List EntryM) (prev : entryID) (ents : List EntryM)
    (li : w64) (es' : List EntryM) :
    plogMaybeAppend b es prev ents = some (li, es') → ∀ e ∈ es', e ∈ es ∨ e ∈ ents := by
  unfold plogMaybeAppend
  split
  · intro h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro e he
    split at he
    · exact Or.inl he
    · rcases plogTruncateAppend_mem b es _ e he with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_of_mem_drop h1)
  · intro h; cases h

instance witE_persistent (γ : RaftNames) (id : w64) (D0 : RaftState) (f : entryID) (b : Bool) :
    Persistent (witE (GF := GF) γ id D0 f b) := by
  unfold witE; infer_instance

/-- (2026-11-30, T2) **The reset at a cut**: a volatile log `(b, l)` whose full log is the cut state
`S`'s has nothing new to `S`. -/
theorem cutWitV_reset (γ : RaftNames) (id : w64) (S : RaftState) (b : entryID) (fp l : List EntryM) :
    DurFull S (fp ++ l) → FullOk b fp → PlogWf b l → ⊢ cutWitV (GF := GF) γ id S b l := by
  intro HD Hfp Hwf
  unfold cutWitV
  imodintro
  isplitr
  · iintro %H
    iexfalso; ipureintro
    refine not_DNew_of_full S (fp ++ l) b HD ?_ H
    rw [full_term_at b fp l b.index' Hfp (Int.le_refl _)]
    exact plogTermAt_base b l
  · iintro %e %He
    iexfalso; ipureintro
    obtain ⟨Hel, Hn⟩ := He
    refine not_DNew_of_full S (fp ++ l) (entId e) HD ?_ Hn
    obtain ⟨k, Hk⟩ := List.getElem?_of_mem Hel
    have Hki := Hwf k e Hk
    show plogTermAt base0 (fp ++ l) e.Index' = some e.Term'
    rw [full_term_at b fp l e.Index' Hfp (by push_cast at Hki; omega)]
    exact plogTermAt_lookup b l e.Index' k e Hk Hki

/-- (2026-11-30, T2) **A log grown by positions with witnesses**: each entry of `l'` is `l`'s or
satisfies `P`, whose new entries have witnesses; the base kept. -/
theorem cutWitV_ext (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l l' : List EntryM)
    (P : EntryM → Prop) :
    (∀ e ∈ l', e ∈ l ∨ P e) →
    ⊢ cutWitV (GF := GF) γ id D0 b l -∗
      □ (∀ e, ⌜P e ∧ DNew D0 (entId e)⌝ -∗ witE γ id D0 (entId e) false) -∗
      cutWitV γ id D0 b l' := by
  intro Hsub
  iintro #Hw #Hn
  iunfold cutWitV at Hw
  icases Hw with ⟨#HA, #HB⟩
  unfold cutWitV
  imodintro
  isplitr
  · iexact HA
  iintro %e %He
  rcases Hsub e He.1 with h | h
  · iapply HB; ipureintro; exact ⟨h, He.2⟩
  · iapply Hn; ipureintro; exact ⟨h, He.2⟩

/-- (2026-11-30, T2) **A leader's own entry has a witness**: its full log of its term, the entry of
that term. -/
theorem witE_self (γ : RaftNames) (id : w64) (D0 : RaftState) (T : w64) (X : List EntryM)
    (e : EntryM) :
    uint.Z D0.term ≤ uint.Z T → e.Term' = T → plogTermAt base0 X e.Index' = some e.Term' →
    ⊢ leadFull (GF := GF) γ T X -∗ witE γ id D0 (entId e) false := by
  intro H1 H2 H3
  iintro #HX
  unfold witE
  ileft
  iexists T, X
  isplitr; · iexact HX
  isplitr; · ipureintro; exact ⟨H1, H3⟩
  isplitr
  · ileft; ipureintro; right
    show uint.Z T ≤ uint.Z e.Term'
    exact Int.le_of_eq (by rw [H2])
  ileft; ipureintro; rfl

/-- (2026-11-30, T2) **A leader's append** (`propose`, `win`): entries of its term in its full log
`X` of that term. -/
theorem cutWitV_append_self (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID)
    (l es : List EntryM) (T : w64) (X : List EntryM) :
    uint.Z D0.term ≤ uint.Z T →
    (∀ e ∈ es, e.Term' = T ∧ plogTermAt base0 X e.Index' = some e.Term') →
    ⊢ cutWitV (GF := GF) γ id D0 b l -∗ leadFull γ T X -∗ cutWitV γ id D0 b (l ++ es) := by
  intro HT Hes
  iintro #Hw #HX
  iapply cutWitV_ext γ id D0 b l (l ++ es) (· ∈ es) (fun e he => List.mem_append.1 he) $$ Hw
  imodintro
  iintro %e %He
  obtain ⟨h1, h2⟩ := Hes e He.1
  iapply witE_self γ id D0 T X e HT h1 h2 $$ HX

/-- (2026-11-30, T2 stage 1b) **A step that keeps the log and its base**, not lowering the term. -/
theorem durWit_congr (γ : RaftNames) (id : w64) (s s' : PState) :
    s'.base = s.base → s'.log = s.log → uint.Z s.term ≤ uint.Z s'.term →
    ⊢ durWit (GF := GF) γ id s -∗ durWit γ id s' := by
  intro Hb Hl Ht
  iintro H
  iunfold durWit at H
  icases H with ⟨%D0, Hd, #Hw, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Hl]
  iframe Hd Hw
  ipureintro; omega

/-- (2026-11-30, T2 stage 1b) **The reset at a cut** (or a restart): against the cut state `S`, whose
full log is the node's, the last cut state's view at `S` (step 2b). -/
theorem durWit_reset (γ : RaftNames) (id : w64) (s : PState) (S : RaftState) (fp : List EntryM) :
    DurFull S (fp ++ s.log) → FullOk s.base fp → PlogWf s.base s.log →
    uint.Z S.term ≤ uint.Z s.term →
    ⊢ cview (GF := GF) γ id CrashNames.d (1 : Qp).half S -∗ durWit γ id s := by
  intro HD Hfp Hwf Ht
  iintro Hd
  unfold durWit
  iexists S
  iframe Hd
  isplitr
  · iapply cutWitV_reset γ id S s.base fp s.log HD Hfp Hwf
  ipureintro; exact Ht

/-- (2026-11-30, T2 step 2a; step 2b) **At a boot**: a log from the beginning, the bootstrap log,
against the booted node's last cut state `RaftState.init` (its view's half): the base is not new, and
every entry is new with the boot case of its witness (`witE`). -/
theorem durWit_boot (γ : RaftNames) (id : w64) (s : PState) :
    s.base = base0 → s.log = γ.reBoot → PlogWf base0 s.log →
    ⊢ cview (GF := GF) γ id CrashNames.d (1 : Qp).half RaftState.init -∗ durWit γ id s := by
  intro Hb Hl Hwf
  iintro Hd
  unfold durWit
  iexists RaftState.init
  iframe Hd
  isplitr
  · unfold cutWitV
    imodintro
    isplitr
    · iintro %H
      iexfalso; ipureintro
      have h := H.1
      rw [Hb] at h
      exact absurd h (Int.lt_irrefl _)
    · iintro %e %He
      unfold witE
      iright; ipureintro
      refine ⟨rfl, ?_⟩
      have h := plogTermAt_full_mem base0 [] s.log e FullOk_base0 Hwf He.1
      rw [List.nil_append, Hl] at h
      exact h
  · ipureintro
    show uint.Z (W64 0) ≤ uint.Z s.term
    rw [show uint.Z (W64 0) = 0 from rfl]; exact uint_Z_nonneg _

/-- (2026-11-30, T2 stage 1b) **A leader's append** (`propose`, `win`): entries of its new term in
its full log `X`. -/
theorem durWit_append_self (γ : RaftNames) (id : w64) (s s' : PState) (es X : List EntryM) (T : w64) :
    s'.base = s.base → s'.log = s.log ++ es → s'.term = T → uint.Z s.term ≤ uint.Z T →
    (∀ e ∈ es, e.Term' = T ∧ plogTermAt base0 X e.Index' = some e.Term') →
    ⊢ durWit (GF := GF) γ id s -∗ leadFull γ T X -∗ durWit γ id s' := by
  intro Hb Hl HT Ht Hes
  iintro H #HX
  iunfold durWit at H
  icases H with ⟨%D0, Hd, #Hw, %Hle⟩
  unfold durWit
  iexists D0
  rw [Hb, Hl, HT]
  iframe Hd
  isplitr
  · iapply cutWitV_append_self γ id D0 s.base s.log es T X (by omega) Hes $$ Hw HX
  ipureintro; omega

end crash3

end inv

/-! ### Pure facts about the vote tally -/

omit [GooseExts] in
theorem elem_of_granted (votes : GMap w64 Bool) (v : w64) :
    v ∈ granted votes ↔ votes !! v = some true := by
  unfold granted
  rw [GMap.elem_of_dom]
  constructor
  · rintro ⟨b, Hb⟩
    rw [GMap.mapLookup_filter_Some] at Hb
    obtain ⟨Hv, Hb⟩ := Hb
    cases b
    · exact absurd Hb (by decide)
    · exact Hv
  · intro Hv
    exact ⟨true, (GMap.mapLookup_filter_Some _ _ _ _).mpr ⟨Hv, rfl⟩⟩

omit [GooseExts] in
theorem granted_empty : granted ∅ = ∅ := by
  unfold granted; rw [GMap.map_filter_empty, GMap.dom_empty_L]

omit [GooseExts] in
theorem elem_of_granted_recordVote (votes : GMap w64 Bool) (src : w64) (b : Bool) (v : w64) :
    v ∈ granted (recordVote votes src b) →
    v ∈ granted votes ∨ (v = src ∧ b = true) := by
  intro H
  unfold recordVote at H
  cases Hf : votes !! src with
  | some _ => simp only [Hf] at H; exact .inl H
  | none =>
    simp only [Hf] at H
    rw [elem_of_granted] at H ⊢
    by_cases Hv : v = src
    · subst Hv; rw [GMap.lookup_insert_eq] at H; cases H; exact .inr ⟨rfl, rfl⟩
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm Hv)] at H; exact .inl H

end ghost

end EtcdGrove
end Perennial

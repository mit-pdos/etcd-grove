-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/SpecResults.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Pure definitions that the model-level lemmas (`StepLemmasR`, `StepGhostMode`) name and that the
old proof kept in files with heap facts (raft v3.7 retarget, stage R1). Moved here verbatim (with
R1's type rename), so that those lemmas port without the physical predicates; the files they
came from, ported with the log and raft layers (stages R3/R4), import this one and drop them:

* from `InvReadylog.lean`: the message type `MsgStorageApplyResp` and the local threads'
  ids `LocalAppendThread`, `LocalApplyThread`;
* from `InvRaftlog.lean`: `scanRange` and `unappliedEnts` (the entries `scan` pages through,
  the committed entries not applied yet);
* from `Spec/go_etcd_io/raft/v3/raft__hup.lean`, its `section results`: `HupOk`, `HupGuard`,
  `HupOkC` (what `hup` leaves and checked), `HupOkC.simple`;
* from `Spec/go_etcd_io/raft/v3/raft__restore.lean`, its `section results`: `SnapScope`,
  `CSLists.Has`, `snapCfg`, `RestoreResult` (and until 2026-10-28 `restoreCfg`) (stated on the snapshot's record
  `SnapshotM` instead of the Goose value `raftpb.Snapshot`; they read the same fields,
  `sv.Metadata'.Index'`, `sv.Metadata'.ConfState'.AutoLeave'`). See that spec file's header for
  what they mean.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.StepLemmasC
public import KvRaft.Proof.go_etcd_io.raft.v3.InvRestore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

def MsgStorageApplyResp : w32 := W32 22
def LocalAppendThread : w64 := W64 18446744073709551615
def LocalApplyThread : w64 := W64 18446744073709551614

section scan
variable [GooseExts]

/-- The entries `scan lo hi` pages through: the log's at `[lo, hi)`. -/
def scanRange (ls : LogState) (lo hi : w64) : List EntryM :=
  (plogFrom ls.prev (ls.sents ++ ls.uents) lo).take (uint.Z hi - uint.Z lo).toNat

/-- The committed entries not applied yet (2026-10-13): the log's at
`(applied, committed]`, which `hasUnappliedConfChanges` scans. -/
def unappliedEnts (ls : LogState) : List EntryM :=
  scanRange ls (ls.applied + W64 1) (ls.committed + W64 1)

/-- (2026-11-29) The log's entries past `applied`, to its end, which `hasUnappliedConfChanges`
scans since the upstream raft fix for campaigning in a stale configuration after losing the commit
index: a leader appends a conf entry only after applying every earlier one (`pendingConfIndex`), so
every conf entry of the log but the last is committed, even past this node's `committed` (which a
crash may have set back). -/
def unappliedLogEnts (ls : LogState) : List EntryM :=
  plogFrom ls.prev (ls.sents ++ ls.uents) (ls.applied + W64 1)

/-- (2026-11-29) `hasUnappliedConfChanges`' answer since the upstream fix (`unappliedLogEnts`): a
conf entry committed but not applied (`unappliedEnts`, the answer until then), or two conf entries
past `applied` (the first of them is committed, whatever `committed` says). -/
def UnappliedConf (ls : LogState) : Prop :=
  (∃ e ∈ unappliedEnts ls, IsConfEnt e) ∨
  2 ≤ (unappliedLogEnts ls).countP (fun e => decide (IsConfEnt e))

end scan

/-! ## `hup`'s results (`Spec/go_etcd_io/raft/v3/raft__hup.lean`) -/

section hup_results
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- What `hup` checked before it campaigned (2026-10-14, reconfiguration stage B7: the dynamic
model's `StepR.campaign` guard): nothing done, or a campaign (`campaignState`) by a non-leader
voter of either half, with no snapshot pending (`promotable`) and no conf-change entry committed
but not applied (`hasUnappliedConfChanges`), asking every other voter. `HupCampaigns` is the
campaign's conditions (2026-11-10, slice 19a). (2026-11-29) `hasUnappliedConfChanges`' answer is
`UnappliedConf` since the upstream fix for a stale-configuration campaign: also no two conf entries
past `applied`; `HupCampaigns.noUnapplied` is the old conjunct, which the model's guard needs. -/
def HupCampaigns (c : CfgM) (id : w64) (s : NState) : Prop :=
  s.role ≠ .leader ∧ id ∈ c.voters ∧ s.logst.snap = none ∧ ¬ UnappliedConf s.logst

/-- (2026-11-29) A campaign's guard has no conf entry committed but not applied (`HupCampaigns`'
last conjunct until the upstream fix for a stale-configuration campaign). -/
theorem HupCampaigns.noUnapplied {c : CfgM} {id : w64} {s : NState} (h : HupCampaigns c id s) :
    ¬ ∃ e ∈ unappliedEnts s.logst, IsConfEnt e :=
  fun h' => h.2.2.2 (.inl h')

/-- See `HupCampaigns`. (2026-11-10, trace-check Q8 stage 1 slice 19a) **Exclusive**: nothing done
exactly when the campaign's conditions fail (until then `s' = s ∨ …`, which let a caller not tell a
campaign from nothing done at `s' = s`: a traced `MsgHup`'s close, `notes/decisions.md`, "Q8 stage 1
(slice 19a)"); `promotable`'s and `hasUnappliedConfChanges`' specs state their results exactly. And a
pre-campaign only with pre-vote on (`hup`'s premise on a pre-election), so that the close tells an
election from a pre-election too. (#33 parity B1, 2026-11-26) **At the campaign type `t`** `hup` was
called with: a pre-campaign exactly for `campaignPreElection`, the requests' `Context` `transferCtx t`
(the leader-transfer marker for `campaignTransfer`, `[]` otherwise); until then both existential. -/
def HupGuard (c : CfgM) (id : w64) (t : CampaignType) (s s' : NState) : Prop :=
  (¬ HupCampaigns c id s ∧ s' = s) ∨
  (HupCampaigns c id s ∧ (t = campaignPreElection → s.prevote = true) ∧
   ∃ (peers : List w64) (pvs : GMap w64 Progress), peers ≡ₚ elements (c.voters \ {[id]}) ∧
     s' = { campaignState id s (decide (t = campaignPreElection)) peers (transferCtx t) with
            prvals := pvs })

/-- What `hup` leaves (its postcondition's pure part, 2026-10-13, for `stepFollower`'s
`MsgTimeoutNow`), at a joint configuration (2026-10-13, reconfiguration stage A2): `r.step` agrees
with the role, a `StepC c` step that receives nothing, the log untouched, the term up by at most
one (a step at every bound `B`: it creates no entry), `r.preVote` and the ghost bounds kept; a
node that is not a voter of either half does nothing (it is not `promotable`). (2026-10-14,
stage B7) And what `hup` checked (`HupGuard`). (Until 2026-10-21 also `HupOk`, at a simple
configuration and the old `Step` model.) -/
def HupOkC (c : CfgM) (id : w64) (t : CampaignType) (s s' : NState) : Prop :=
  NStateWf s' ∧ (∀ B, StepC c id B (toPState s) [] (toPState s')) ∧
  (s'.logst = s.logst ∧ uint.Z s.term ≤ uint.Z s'.term ∧
   uint.Z s'.term ≤ uint.Z s.term + 1 ∧ s'.prevote = s.prevote ∧ s'.gh = s.gh) ∧
  (id ∉ c.voters → s' = s) ∧ HupGuard c id t s s'

/-- (2026-10-17) After `hup`, a pre-candidate is at the term it was at (a pre-campaign keeps the
term; an election raises it, but makes a candidate). -/
theorem HupGuard.precand {c : CfgM} {id : w64} {t : CampaignType} {s s' : NState}
    (h : HupGuard c id t s s') (hp : s'.role = .preCandidate) : s'.term = s.term := by
  rcases h with ⟨-, rfl⟩ | ⟨-, -, peers, pvs, -, rfl⟩
  · rfl
  · generalize decide (t = campaignPreElection) = pre at hp ⊢
    cases pre
    · simp [campaignState, sendMsgs, becomeCandidate] at hp
    · simp [campaignState, sendMsgs, becomePrecandidate]

/-- (#33 parity B1, 2026-11-26) `HupGuard` with the campaign's kind and context forgotten (its shape
until they were pinned): for the users that read neither. -/
theorem HupGuard.exists_pre_ctx {c : CfgM} {id : w64} {t : CampaignType} {s s' : NState}
    (h : HupGuard c id t s s') :
    (¬ HupCampaigns c id s ∧ s' = s) ∨
    (HupCampaigns c id s ∧
     ∃ (pre : Bool) (peers : List w64) (pvs : GMap w64 Progress) (cl : List w8),
       (pre = true → s.prevote = true) ∧ peers ≡ₚ elements (c.voters \ {[id]}) ∧
       s' = { campaignState id s pre peers cl with prvals := pvs }) := by
  rcases h with h | ⟨hc, hpv, peers, pvs, hp, rfl⟩
  · exact .inl h
  · exact .inr ⟨hc, _, peers, pvs, _, fun h => hpv (of_decide_eq_true h), hp, rfl⟩

end hup_results

/-! ## `restore`'s results (`Spec/go_etcd_io/raft/v3/raft__restore.lean`) -/

section restore_results
variable [GooseExts]

/-- The scope for a snapshot's `ConfState`; see the file header. -/
def SnapScope (sv : SnapshotM) (cl : CSLists) : Prop :=
  let cs := sv.Metadata'.ConfState'
  CSWf cl.outgoing cl.voters cl.learners cl.learnersNext ∧
  cl.voters.Nodup ∧ cl.learners.Nodup ∧ cl.outgoing.Nodup ∧ cl.learnersNext.Nodup ∧
  (cl.voters.length + cl.learners.length + cl.outgoing.length + cl.learnersNext.length : Int)
    ≤ 2 ^ 62 ∧
  (cl.outgoing = [] → cs.AutoLeave' = false) ∧
  uint.Z sv.Metadata'.Index' < 2^61

/-- (D22 S-b′4, 2026-10-20) What a receiver needs of a snapshot's `ConfState`: its scope once it
names the node `id` (`restore` reads the lists only past its `!found` exit), and its index below
`2^61` either way (a refused snapshot is no boundary, but the bound is the transport's). The
scope comes from the message's certificate (`raftSnapCert`'s `SnapListsOk`, under `Has`). -/
def SnapScopeIf (id : w64) (sv : SnapshotM) (cl : CSLists) : Prop :=
  (cl.Has id → SnapScope sv cl) ∧ uint.Z sv.Metadata'.Index' < 2^61

theorem SnapScopeIf.of_scope {id : w64} {sv : SnapshotM} {cl : CSLists} (h : SnapScope sv cl) :
    SnapScopeIf id sv cl := ⟨fun _ => h, h.2.2.2.2.2.2.2⟩

/-- The configuration a snapshot's `ConfState` denotes (2026-10-14, reconfiguration stage B8). -/
abbrev snapCfg (sv : SnapshotM) (cl : CSLists) : CfgM :=
  csCfgM cl.outgoing cl.voters cl.learners cl.learnersNext sv.Metadata'.ConfState'.AutoLeave'

/-- The three exits of `restore`; see the file header. (D22 S-b, D22j, 2026-10-19: the first
also when the node `id` is in none of the `ConfState`'s sets, the `!found` exit, until then a
premise of the spec.) (2026-10-28, stage U0) The third keeps the tracker (until then rebuilt, its
progress map, `Progress` values and learner flag unpinned): `appliedSnap` rebuilds it. -/
def RestoreResult (id : w64) (s : NState) (sv : SnapshotM) (cl : CSLists) (b : Bool)
    (s' : NState) : Prop :=
  let ls := s.logst
  let es := ls.sents ++ ls.uents
  let sid := snapId sv
  ((uint.Z sid.index' ≤ uint.Z ls.committed ∨ ¬ cl.Has id) ∧
   b = false ∧ s' = s)
  ∨
  (uint.Z ls.committed < uint.Z sid.index' ∧ cl.Has id ∧
   PlogMatches ls.prev es sid ∧ b = false ∧
   s' = { s with logst := { ls with committed := sid.index' } })
  ∨
  (uint.Z ls.committed < uint.Z sid.index' ∧ cl.Has id ∧
   ¬ PlogMatches ls.prev es sid ∧ b = true ∧
   s' = { s with logst := logRestore ls (snapTrip sv cl) })

end restore_results

end EtcdGrove
end Perennial

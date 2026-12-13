-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__maybeSendSnapshot.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raft__maybeSendSnapshot.v.

raft v3.7 (stage R4): `raftLog.snapshot` returns a fresh clone, owned (`ownSnapM snap 1 sv`); its
index and term are read through `GetMetadata().GetIndex()/GetTerm()`, `IsEmptySnap` takes it as
`snapOpt`, and the message `&pb.Message{To: new(to), Type: MsgSnap.Enum(), Snapshot: snapshot}`
owns it (`msgOwn_of_struct`); `send`'s `SnapOut` is the snapshot at its own conf-state lists.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__maybeSendSnapshot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__snapshot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftLog__firstIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsEmptySnap
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.Progress__BecomeSnapshot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__send
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetMetadata
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetTerm
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.MessageType__Enum
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasSendR
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntraced

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Returning without sending: the state the caller expects. -/
private theorem ownRaftPhys_nosend (c : CfgM) (r : Loc) (id : w64) (s : NState) :
    ⊢ ownRaftPhysCV (GF := GF) c c.voters r id { s with prvals := s.prvals } -∗
      ownRaftPhysCV c c.voters r id { sendMsgs s [] with prvals := s.prvals } := by
  iintro H
  iapply ownRaftPhysC_eq c r id _ _ (by cases s; simp [sendMsgs]) $$ H

/-- Three exits, and the two `panic`s are both killed by `isStorageD`'s
`HSnapshot` (`InvStorage.lean`), whose postcondition is the disjunction
"`ErrSnapshotTemporarilyUnavailable`, or a snapshot with
`Metadata.Index ≠ 0`":

- `!pr.RecentActive`: log, `false`. Nothing is touched.
- `err = ErrSnapshotTemporarilyUnavailable`: log, `false`. This is
  where the `panic(err)` below would be, and the disjunction says the
  error is either this one or `nil`.
- otherwise the snapshot is non-empty, so `IsEmptySnap` answers
  `false` and the `panic("need non-empty snapshot")` is dead; the
  `MsgSnap` goes out and the answer is `true`.

**Comparing two non-`nil` errors is not free.** `err ==
ErrSnapshotTemporarilyUnavailable` does not reduce to a
`decide`: Goose's interface equality first runs `CheckComparable`
on the dynamic type, which has no reduction for an unknown type, so
the proof is *stuck* until it knows the error's representation. That
is what `Base.lean`'s `IsNewError` clause on
`ErrSnapshotTemporarilyUnavailable` supplies -- an interface holding a
pointer, which is what `errors.New` builds. `raftLog.slice`
compares against `ErrCompacted`/`ErrUnavailable` and does not need it
only because there the error is `interface.nil`, which the
`nil`/`ok` case answers outright.

The `send` is `SendOk`'s `MsgSnap` clause (c'): `Term` is unset in
the literal and `To = to ≠ id` (the premise; the caller chain
`bcastAppend` -> `maybeSendAppend` skips the leader itself). The
outbox grows by `absSnapFrom` of the snapshot `raftLog.snapshot`
returned, which `SnapOk` accepts because its index is non-zero.
(This paragraph described `SendOk`'s third clause, with the
outbox unchanged, until 2026-10-01.)

**Resources.** The struct arrives as `ownRaftPhys`, and stays
whole except around the two accesses to `*pr`: the
`pr.RecentActive` load and `pr.BecomeSnapshot`. Each borrows `pr`
out of the tracker by its key (`ownTrackerC_lookup_same`, resp.
`ownRaftPhysC_pr_upd`; the premise puts it at `to` in `s.progress`) and gives it back at
once -- the first at the same value, the second at whatever
`BecomeSnapshot` leaves, which the postcondition's `pvs` records.
In between, the log lines read raft fields and the `raftLog` calls
take the log out with `ownRaftPhysC_log_same`. (Until 2026-09-29
the tracker was lent out of the struct for the whole body,
`nstate.lent`.) -/
theorem raft.maybeSendSnapshot.wp_proof
    (wp_raftLog_snapshot : raftLog.snapshot.spec (GF := GF) (hG := hG))
    (wp_raftLog_firstIndex : raftLog.firstIndex.spec (GF := GF) (hG := hG))
    (wp_IsEmptySnap : IsEmptySnap.spec (GF := GF) (hG := hG))
    (wp_Progress_BecomeSnapshot : tracker.Progress.BecomeSnapshot.spec (GF := GF) (hG := hG))
    (wp_raft_send : raft.send.spec (GF := GF) (hG := hG))
    (wp_Snapshot_GetMetadata : raftpb.Snapshot.GetMetadata.spec (GF := GF) (hG := hG))
    (wp_SnapshotMetadata_GetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_SnapshotMetadata_GetTerm : raftpb.SnapshotMetadata.GetTerm.spec (GF := GF) (hG := hG))
    (wp_MessageType_Enum : raftpb.MessageType.Enum.spec (GF := GF) (hG := hG))
    -- (W02 `hBF`, stage 4; named premise until stage 3 lands, coordinator 2026-12-13) the tracker's
    -- active-peer clause, exactly stage 3's `ownRaftPhysC_activePeer` (#92 7680256071), which the
    -- `Link` passes
    (ownRaftPhysC_activePeer : ∀ (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState)
      (to : w64) (p : Progress), s.role = .leader → s.stepfn = stepFuncOf .leader → to ≠ id →
      s.prvals !! to = some p → p.active = true →
      ⊢ ownRaftPhysCV (GF := GF) c V r id s -∗
        ⌜(s.gh.pe !! to).isSome = true⌝ ∗ ownRaftPhysCV c V r id s) :
    raft.maybeSendSnapshot.spec (GF := GF) (hG := hG) := by
  -- (Q8 stage 1, slice 5) `send`'s untraced instance (`TracedUntraced.lean`)
  have wp_raft_send := raft.send.untraced wp_raft_send
  intro c r id s to pr Hto Hprto Hlead Hsf Hns Htz Hlt0 Htr
  wp_start as H
  iNamed H
  icases Hnext with ⟨%n, %Hnx, #Hn⟩
  -- (U8 v2) the no-snapshot mode is off at raft's level, and the log's storage names are the ghost
  -- state's (`ownRaftPhysC_sn`)
  icases ownRaftPhysC_sn c r id s $$ Hphys with ⟨%Hnsn, Hphys⟩
  -- `isInitialized_access` hands the globals out; the `raftLog.snapshot` call below
  -- consumes `ErrSnapUnavail`'s points-to, and the
  -- `err == ErrSnapshotTemporarilyUnavailable` test afterwards needs it again: it is
  -- persistent, and `iNamed` puts it in the intuitionistic context.
  ihave Hinit := isInitialized_access $$ Hpkg
  unfold isInitialized
  iNamed Hinit
  -- `pr.RecentActive`: borrow `pr` for the load, and give it back
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_lookup_same c tv ⟨s.votes, s.progress, s.prvals⟩ to pr Hprto $$ Htrk
    with ⟨%pp, %Hpl, Hpr, Htrkback⟩
  iunfold ownProgress at Hpr
  iNamed Hpr
  wp_auto
  ihave Hpr : ownProgress (GF := GF) pr pp $$ [Hpv Hinfl]
  · unfold ownProgress
    iexists pv
    iframe Hpv Hinfl
    ipureintro; exact Habs
  ihave Htrk := Htrkback $$ Hpr
  ihave Hphys := Hback $$ %tv Htrkf Htrk
  -- (2026-12-01, #66 T2 phase 4b: F3) the peer's floor `cf` (`prAkW`), raised to `n`: `raftLog.snapshot`
  -- at it gives a snapshot at or past the floor, of the term unless the peer is recorded
  icases ownRaftPhysC_hld c r id s $$ Hphys with ⟨%Hhl, Hphys⟩
  icases ownRaftPhysC_f2 c r id s $$ Hphys with ⟨#Hf2, Hphys⟩
  ihave #Hv := prAkW_lookup s to pp ⟨Hlead, Hsf, Hpl, by rw [Hhl Hlead Hsf]; exact Hto⟩ $$ Hf2
  iunfold prAkV at Hv
  icases Hv with ⟨%cf, #Hcf, %Hpk⟩
  -- (W02 `hBF`, stage 4) a recently active peer is a recorded one (`NGhost.pe`): the tracker's
  -- active-peer clause (`ownRaftPhysC_activePeer`, stage 3; the leader itself excluded by `to ≠ id`)
  icases (by
      by_cases hra : pv.RecentActive' = true
      · iintro H
        icases ownRaftPhysC_activePeer c r id s to pp Hlead Hsf Hto Hpl
          (by rw [← ((progressAbs_Some _ _ _).1 Habs).2.2.2.2.2.2.2.2]; exact hra) $$ H with ⟨%h, H⟩
        iframe H
        ipureintro; exact fun _ => h
      · iintro H
        iframe H
        ipureintro; exact fun h => absurd h hra :
      ⊢ ownRaftPhysCV (GF := GF) c c.voters r id s -∗
        ⌜pv.RecentActive' = true → (s.gh.pe !! to).isSome = true⌝ ∗ ownRaftPhysCV c c.voters r id s)
    $$ Hphys with ⟨%Hpes, Hphys⟩
  ihave #Hcn : storPast (GF := GF) s.logst.storage (max cf n) $$ []
  · by_cases hle : cf ≤ n
    · rw [Int.max_eq_right hle]; iexact Hn
    · rw [Int.max_eq_left (by omega)]; iexact Hcf
  -- nothing below writes a `Progress` until `BecomeSnapshot`
  ihave Hphys : ownRaftPhysCV (GF := GF) c c.voters r id { s with prvals := s.prvals } $$ [Hphys]
  · iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ Hphys
  cases Hra : pv.RecentActive' <;> wp_auto
  · -- not recently active: log and return `false`
    wp_raft_logC
    iapply HΦ $$ %false %([] : List Msg) %s.prvals
    isplitl [Hphys]
    · iapply ownRaftPhys_nosend $$ Hphys
    ipureintro
    exact ⟨fun _ h => (nomatch h), rfl⟩
  wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
  icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
  wp_apply wp_raftLog_snapshot _ _ _ (max cf n) $$ [$Hlog $ErrSnapUnavail $Hcompact $Hcn] as %snap %err ⟨Hlog, Herr⟩
  -- (stage R8a) the commit index is within the log: `BecomeSnapshot`'s index is at most it
  icases ownRaftLog_committed _ _ $$ Hlog with ⟨%Hcmb, Hlog⟩
  ihave Hphys := Hlogback $$ Hlog
  icases Herr with (%Herr | ⟨%Herr, %sv, Hsnap, ⟨%Hnz, %Hkidx⟩, Hsrcs⟩)
  · -- `ErrSnapshotTemporarilyUnavailable`: log and return `false`. The
    -- `panic(err)` that follows the inner `if` is never reached.
    subst Herr
    obtain ⟨t, p, rfl⟩ := HErrSnapUnavail_new
    wp_auto
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_raft_logC
    iapply HΦ $$ %false %([] : List Msg) %s.prvals
    isplitl [Hphys]
    · iapply ownRaftPhys_nosend $$ Hphys
    ipureintro
    exact ⟨fun _ h => (nomatch h), rfl⟩
  · -- a real snapshot: `Metadata.Index ≠ 0` kills `IsEmptySnap`'s panic
    -- (U8 v2) at or below the commit index and an entry id of the log, from `raftLog.snapshot`
    -- (a pending snapshot is the log's base; a stored one has its term certified at a committed
    -- index, `raftDL`); its certificate as the node holds it (`ksnCert`, `svCert`)
    ihave ⟨%Hsle, %Hsterm, #Hcert⟩ : ⌜uint.Z sv.Metadata'.Index' ≤ uint.Z s.logst.committed⌝ ∗
        ⌜plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) sv.Metadata'.Index'
          = some sv.Metadata'.Term'⌝ ∗
        (∀ ty, tsSrc (GF := GF) s.gh.sn ty (some sv) (· ∈ s.logst.ksn)) $$ [Hsrcs]
    · icases Hsrcs with (⟨%Hp, #Hk⟩ | ⟨%Hp, #Hk⟩)
      · isplitr; · ipureintro; exact Hp.2.2.1
        isplitr; · ipureintro; exact Hp.2.2.2
        iintro %ty; iapply tsSrc_ksn _ _ _ _ Hp.2.1; rw [← Hnsn.2]; iexact Hk
      · isplitr; · ipureintro; exact Hp.2.2.1
        isplitr; · ipureintro; exact Hp.2.2.2
        iintro %ty; iapply tsSrc_snap; rw [← Hnsn.2]; iexact Hk
    subst Herr
    wp_auto
    wp_apply wp_IsEmptySnap snap (DFrac.own 1) (some sv) $$ [Hsnap] as %b ⟨%Hb, Hsnap⟩
    · simp only [named, snapOpt]; iexact Hsnap
    simp only [snapOpt] at *
    subst Hb
    simp only [Option.elim, Hnz, _root_.decide_false]
    wp_auto
    wp_apply wp_Snapshot_GetMetadata.1 snap _ sv $$ [$Hsnap] as %pm ⟨Hm, Hsback⟩
    wp_apply wp_SnapshotMetadata_GetIndex pm _ _ $$ [$Hm] as Hm
    ispecialize Hsback $$ Hm
    try wp_auto
    wp_apply wp_Snapshot_GetMetadata.1 snap _ sv $$ [$Hsback] as %pm ⟨Hm, Hsback⟩
    wp_apply wp_SnapshotMetadata_GetTerm pm _ _ $$ [$Hm] as Hm
    ispecialize Hsback $$ Hm
    try wp_auto
    -- the third `Debugf`'s argument list calls `firstIndex` and then
    -- reads `r.raftLog.committed` directly: the log's struct, for the
    -- read
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
    wp_apply wp_raftLog_firstIndex _ _ 0 $$ [$Hlog] as %fi ⟨Hlog, %Hfi, -⟩
    · iapply storPast_zero
    ihave Hphys := Hlogback $$ Hlog
    wp_apply raft.wp_load_raftLogC $$ Hphys as Hphys
    icases ownRaftPhysC_log_same c r id s $$ Hphys with ⟨Hlog, Hlogback⟩
    icases ownRaftLog_struct _ _ $$ Hlog with ⟨%lv, Hl, -, Hlb⟩
    wp_auto
    ihave Hlog := Hlb $$ Hl
    ihave Hphys := Hlogback $$ Hlog
    wp_raft_logC
    -- `pr.BecomeSnapshot(sindex)`: borrow `pr` again, give it back at
    -- the new value
    icases ownRaftPhysC_pr_updV c r id s to pr pp $$ Hphys %Hprto %Hpl with ⟨%Hok, #Hak, %Hnw, Hpr, Hback⟩
    wp_apply wp_Progress_BecomeSnapshot $$ [$Hpr] as Hpr
    -- (2026-12-01, T2 (A)) F2 at the floor raised to `n` (`Next ≤ cutFloor n`, the storage compacted
    -- past `n`)
    ihave #Hak' : □ (⌜s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ to ≠ id⌝ -∗
        prAkV (GF := GF) s to (progressBecomeSnapshot pp sv.Metadata'.Index')) $$ []
    · iintro !> %Hg
      ihave #Hv := Hak $$ %Hg
      iapply prAkV_raise s to pp _ n (fun c H => (H.floor_mono (Int.le_max_left c n)).becomeSnapshot _
          (Int.le_trans (Hnx pp Hpl) (cutFloor_mono (Int.le_max_right c n)))) $$ Hv Hn
    ihave Hphys := Hback $$ %(progressBecomeSnapshot pp sv.Metadata'.Index') Hpr %rfl
      %(fun Hl => by
          have H := Hok Hl
          rw [Hns] at H ⊢
          exact H.becomeSnapshot Hnw (by
            obtain ⟨⟨-, -, Hcle⟩, -⟩ := Hcmb
            rw [Hnw.logLast_Z]; omega))
      Hak'
    wp_apply raft.wp_load_idC $$ Hphys as Hphys
    wp_raft_logC
    -- `&pb.Message{To: new(to), Type: pb.MsgSnap.Enum(), Snapshot: snapshot}`: the message owns
    -- the fresh clone `raftLog.snapshot` returned (stage R4)
    haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
    wp_apply wp_MessageType_Enum (W32 7)
    iintro %pty Hpty
    imod cellRO_alloc $$ Hpty with #cTy
    imod cellRO_alloc $$ «$v0» with #cTo
    wp_auto
    ihave Hnil : (slice.nil ↦* ([] : List Loc) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod ownSlice_persist $$ Hnil with #Hnil
    ihave Hnilb : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod ownSlice_persist $$ Hnilb with #Hnilb
    ihave Hnilr : (slice.nil ↦* ([] : List Loc) : IProp GF) $$ []
    · iapply ownSlice_nil
    let mm : MessageM := ⟨W32 7, to, 0, 0, 0, 0, 0, 0, false, 0⟩
    imod msgOwn_of_struct_uf «$a0_ptr»
      { state' := zeroValDef, Type' := pty, To' := «$v0_ptr», From' := null, Term' := null,
        LogTerm' := null, Index' := null, Entries' := slice.nil, Commit' := null, Vote' := null,
        Snapshot' := snap, Reject' := null, RejectHint' := null, Context' := slice.nil,
        Responses' := slice.nil, unknownFields' := slice.nil, sizeCache' := 0 }
      [] ⟨mm, [], some sv, [], []⟩ ⊤ rfl
      $$ [«$a0» Hsback Hnilr] with ⟨Hm, #Hpb⟩
    · iframe «$a0» cTy cTo Hnil Hnilb Hnilr
      simp only [snapOpt]
      iframe Hsback
      msg_nulls
      iapply BigSepL2.bigSepL2_nil.2; itrivial
    -- (out_size C3) held at its content: a `MsgSnap`, whose size is not bounded
    ihave Hm := msgOwnZ_of_uf s.gh.sn.sz «$a0_ptr» (DFrac.own 1) ⟨mm, [], some sv, [], []⟩
      ⟨rfl, fun _ h => absurd rfl h⟩ $$ [Hm Hpb]
    · iframe Hm Hpb
    -- (F3) the snapshot's term the node's, unless the peer is recorded: its index is at or past the
    -- raised floor (`cutFloor`), from which the log's terms are the node's (the peer's F2)
    have Hf3 : sv.Metadata'.Term' = s.term ∨ (s.gh.ak !! (to, s.term)).isSome := by
      rcases Hpk with h | h
      · exact .inr h
      · left
        have hR := (plogTermAt_some_range _ _ _ _ Hsterm).1
        have h1 := cutFloor_mono (ls := s.logst) (Int.le_max_left cf n)
        have h2 := cutFloor_mono (ls := s.logst) (Int.le_max_right cf n)
        have h3 := Hnx pp Hpl
        have hT : TermFromL s.logst s.term (cutFloor (max cf n) s.logst) := h.1.mono (by omega)
        refine hT _ _ ?_ Hsterm
        unfold cutFloor
        split
        · exact hR
        · rename_i hs
          rcases Hkidx with hk | hk
          · omega
          · exact absurd hk hs
    have Hok : SendOk id { s with prvals := <[to := progressBecomeSnapshot pp sv.Metadata'.Index']> s.prvals }
        mm [] [] [absSnapFrom mm id s.term sv sv.Metadata'.ConfState'.lists] :=
      Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl, rfl, Hto, Hns, Htz, Hlt0⟩)))
    wp_apply wp_raft_send c r id _ «$a0_ptr» mm [] (some sv) [] []
        [absSnapFrom mm id s.term sv sv.Metadata'.ConfState'.lists] (Or.inl rfl) Hok
        (fun _ => ⟨sv, rfl, rfl, Hf3, Hpes Hra⟩) (fun h => absurd h (by simp [mm, MsgApp])) rfl (by tr_none) $$ [$Hphys $Hm] as Hphys
    · -- (D22 S-b′3) the snapshot's certificate, from `raftLog.snapshot`
      iapply Hcert
    iapply HΦ $$ %true %([absSnapFrom mm id s.term sv sv.Metadata'.ConfState'.lists] : List Msg)
      %(<[to := progressBecomeSnapshot pp sv.Metadata'.Index']> s.prvals)
    isplitl [Hphys]
    · iapply ownRaftPhysC_eq c r id _ _ (by cases s; rfl) $$ Hphys
    ipureintro
    constructor
    · -- `SnapOk`: the snapshot's index is non-zero, at or below the
      -- commit index, and an entry id of the log (`raftLog.snapshot`)
      intro m' Hm'
      rw [List.mem_singleton] at Hm'
      subst Hm'
      -- (D19p) to `to`, a peer of the progress map
      refine ⟨?_, fun h => absurd h (by simp [absSnapFrom]),
        GMap.elem_of_dom_2 s.progress to pr Hprto, fun _ => Hns⟩
      right
      exact ⟨rfl, rfl, rfl, Hto, Hnz, Hsle, Hsterm⟩
    · exact prvalsMatch_insert_same _ _ pp _ Hpl rfl

end proof

end EtcdGrove
end Perennial

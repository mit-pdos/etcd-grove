/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/Replica__run.lean`. Lean-first (no
Rocq counterpart; kvreconf's `Replica.run` proof, with the durable part).

The loop keeps `runInv` (`RunInv.lean`). Each `Ready` (`readyGot`) is handled as kvreconf's, with,
in `dmu`, its storage changes on the `MemoryStorage` and the image (`RunImage.lean`): `run`'s claim
finds no batch pending (the phase idle at the driver's durable state), and its half of the image's
hard state ties the image's to the driver's (G12). A cut batch (`sync`: a snapshot, entries, or the
term or vote moved) is recorded (`KdPhase.waiting`) and written (`persist.specRun`, which enters it),
its messages sent before the write only at role leader (`readyLeaderMsgs`); a commit-only batch is
entered at once (`RunDmu.lean`), written or not (`persist.spec`). The frozen bound is raised to the
delivered log (the delivered entries are the batch's durable log's: G14). `stopc` closed (`stop`), or a
log past `maxIndex`, ends the loop, `run`'s claim sent with its `nodeRunning` on `runDone`.

kvraft (2026-11-22): no crashed flag (`persist` returns nothing: the write's failure branches are gone),
`Stats.add` by index, and `dmu` keeps the file's handle (`kdDmuRest`); the commit-only batch is entered
through the file invariant `kdFileInvK` (`RunDmu.dmu_close_enter`). (2026-11-24, G5) The `Ready` is
received in a `select` with `stopc`, as kvdurable's, and both exits send on `runDone`.

The committed entries are applied in order (`applyEntry`, with a snapshot request at random), the
entries the replicated state covers skipped: after a restart below the snapshot `ap` is ahead of the
delivered log, and the node's configuration stays at `len ap` until the delivered log reaches it (G22:
`applyEntry` takes the view only for an entry it does not cover; `runInv`'s view). Then `answer`,
`Advance` (its stopped answer refuted by `run`'s `nodeRunning`) and a request with raft's applied
index as the compaction bound at random. A snapshot `Ready`: its data decodes (`kd_snap_recv`), both
storages take it under `dmu` (the image does not refuse it: G7), its batch is cut (always written),
the replicated state takes it (`install`), and `Advance` gives the node's configuration at it: the
invariant at the snapshot's log, compacted and frozen at its index.

raft's facts on a `Ready` are its `readyRest` laws (G4, G7-G10, G14, G17, G20, G21; G7's in the hard
state's commit index, the image's: `img_snap_fresh_hs`). (G23: `MemoryStorage.ApplySnapshot`'s
`memSnapLb γs 0` is `isReplicaR`'s `#HsnLb`.)

`run`'s write (2026-11-29, #64): when `split := splitAllowed(snap, hs, prev)` (computed under `dmu`,
after `Append`; `prev := hs` before `dmu` is the driver's hard state `hd`, `runInv`'s `hsOpt hsp hd`),
a `Ready` that must be written is written in two: `persistEntries(r, prev.GetCommit())` if it has
entries, as `persist.spec` (no claim: a batch pending in `dmu` is entered and left `fired`, `run`'s half
of the phase untouched), with `run`'s half of `nodeRunning`; then `persist`, as for the atomic image
(`persist.specRun`, which takes the results back from `fired`, for a cut batch; `persist.spec` for a
commit-only one). In a `Ready` without a snapshot both branches are proved whatever `split` is; in one
with a snapshot `split` is `false` (`splitAllowed.spec` gives it exactly), so the write is the atomic
image. (Until 2026-11-29 this was `runContract`'s proof, the contract driver's copy of this one, whose
split was also chosen at random.)
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Replica__run
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.splitAllowed
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Storage__saveReady
public import KvRaft.Proof.go_etcd_io.raft.v3.LemmasMiscR
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Replica__applyEntry
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Replica__install
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Replica__answer
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Replica__request
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.PersistLemmas
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Stats__add
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.fits
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.oneIn
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.decodeState
public import KvRaft.Spec.go_etcd_io.raft.v3.node__Ready
public import KvRaft.Spec.go_etcd_io.raft.v3.node__Advance
public import KvRaft.Spec.go_etcd_io.raft.v3.IsEmptySnap
public import KvRaft.Spec.go_etcd_io.raft.v3.IsEmptyHardState
public import KvRaft.Spec.go_etcd_io.raft.v3.MustSync
public import KvRaft.Spec.go_etcd_io.raft.v3.MemoryStorage__Append
public import KvRaft.Spec.go_etcd_io.raft.v3.MemoryStorage__ApplySnapshot
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetData
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetMetadata
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndex
public import KvRaft.Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.RunDmu
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.SnapMake
public import KvRaft.Proof.go_etcd_io.raft.v3.Base
public import Proof.go_etcd_io.raft.v3.FrameH

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-! ## raft's facts on a `Ready`

raft's `readyRest` laws (`InvNode.lean`: `readyRest_commit_mono` (G4), `_snap` (G7), `_commit_le_last`
(G8), `_ents_start` (G9), `_delivered_le_commit` (G10), `_durable_has_delivered` (G14),
`_ents_above_commit` (G17), `readyRest_ents_type` (G20's type half), `softStateIs_ne_null` (G21)). -/

/-- An entry slice's entries have data of a Go slice's length. -/
private theorem entsRO_data_len (s : GoSlice) (es : List EntryM) :
    entsRO (GF := GF) s es ⊢ ⌜∀ e ∈ es, (e.Data'.length : Int) < 2 ^ 63⌝ := by
  have key : ∀ (l : Loc) (e : EntryM), entRO (GF := GF) l e ⊢ ⌜(e.Data'.length : Int) < 2 ^ 63⌝ := by
    intro l e
    unfold entRO entPts
    iintro H
    iNamed H
    ihave %h := ownSlice_len $$ Hd
    ipureintro; word
  unfold entsRO entsPts
  iintro H
  icases H with ⟨%ls, -, Hb⟩
  ihave %Hp := (BigSepL2.bigSepL2_mono_of_forall (fun {_ x1 x2} => key x1 x2)).trans
    BigSepL2.bigSepL2_pure_intro $$ Hb
  ihave %Hl := entsBig_length $$ Hb
  ipureintro
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact Hp k ls[k] es[k] (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hk)

/-- (G20) A `Ready`'s entries decode back from the file (`EntWf`: a type of raft's, `EntryNormal`,
`EntryConfChange` or `EntryConfChangeV2` (raft's `readyRest_ents_type`), and data of a Go slice's
length (`entsRO`)). -/
private theorem ready_ents_wf_G20 (γc : Cluster) (N : Namespace) (id : w64) (rd : Ready) (st : NodeDriverState)
    (ce : List LogEntry) (es : List EntryM) (h : HardStateM) (L : Option SnapLoan) (ms : List QMsg)
    (ss : Option (w64 × StateType)) :
    readyRest (GF := GF) γc N id rd st ce es h L ms ss ⊢ readyRest γc N id rd st ce es h L ms ss ∗
      ⌜∀ e ∈ es, EntWf e⌝ := by
  iintro H
  icases readyRest_ents_type γc N id rd st ce es h L ms ss $$ H with ⟨H, %Hty⟩
  ihave #Hes : entsRO rd.Entries' es $$ [H]
  · iunfold readyRest at H
    icases H with ⟨#HesO, -⟩
    ihave #Hes := readyEnts_entsRO _ _ _ $$ HesO
    iexact Hes
  ihave %Hd := entsRO_data_len _ _ $$ Hes
  iframe H
  ipureintro
  intro e he
  exact ⟨Hty e he, Hd e he⟩

/-- The applier's view at `i` from the node's configuration at `i` (nothing to skip). -/
private theorem appNode_at (γr : KdNames) (n : NodeH) (L : List LogEntry) (i : Nat) (m : Membership) :
    nodeConfig (GF := GF) n γr.r.cluster kdRaftN ⟨i, m⟩ ∗ deliveredLogLb n γr.r.cluster kdRaftN L ⊢
      appNode γr n L i m := by
  iintro ⟨Hc, #Hd⟩
  unfold appNode
  iexists ⟨i, m⟩
  iframe Hc Hd
  isplitl []
  · iapply skippedIn_noConf
    intro j e h1 h2; simp only at h1 h2; omega
  · ipureintro; exact ⟨rfl, Nat.le_refl _⟩

/-- The persistent facts of the replicated state: committed, its configuration, its bound. -/
private theorem repOwn_facts (γ : KdNames) (r : Loc) (ap : List LogEntry) (idx : w64) (csp : Loc)
    (m : Membership) (mA : Loc) (A : GMap (List w8) (List w8)) :
    repOwn (GF := GF) γ r ap idx csp m mA A ⊢ repOwn γ r ap idx csp m mA A ∗
      (isCommittedLogLb γ.r.cluster ap ∗ confAt γ.r.cluster ap.length m ∗
        ⌜(ap.length : Int) < 2 ^ 61⌝) := by
  iintro Hown
  iunfold repOwn at Hown
  iNamed Hown
  iframe Hap Hcfg
  isplitl
  · unfold repOwn
    iexists mK, K, c
    iframe
    iframe Hap HcsO Hcfg
    ipureintro; exact ⟨Hlen, Hval, HKfit, HA, Hcsm, Hsz⟩
  · ipureintro; exact Hlen

/-- A snapshot raft hands out reads back from the file (`SnapWf`: its conf state's and data's
lengths are a Go slice's). -/
private theorem ownSnapS_wf (p : Loc) (dq : DFrac) (sv : SnapshotM) :
    ownSnapS (GF := GF) p dq sv ⊢ ⌜SnapWf sv⌝ := by
  iintro H
  iNamed H
  iNamed Hm
  ihave %Hd' := ownSlice_len $$ Hd
  iunfold csSet at Hc
  icases Hc with (Hc | Hc)
  all_goals
    iNamed Hc
    ihave %H1 := ownSlice_len $$ Hv
    ihave %H2 := ownSlice_len $$ Hl
    ihave %H3 := ownSlice_len $$ Ho
    ihave %H4 := ownSlice_len $$ Hn
    ipureintro
    unfold SnapWf ConfWf
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> word

set_option hygiene false in
/-- `run`'s exit (`stopc` closed, or a log past `maxIndex`): `run`'s half of `nodeRunning` and its
claim sent on `runDone`, then `return`. -/
local macro "run_exit" : tactic => `(tactic| (
    try wp_auto
    wp_apply wp_handoff_send ρ.rd ρ.rdc (fun _ => iprop(nodeRunning n γ.r.cluster kdRaftN (1 : Qp).half ∗
        ∃ v : Option GName × RaftState, ghostVar ρ.ph.ph (1 : Qp).half v)) iprop(True)
      iprop(False) () $$ [$(frameH `HrdH) $(frameH `Hprod) Hrun Hclaim] as -
    · isplitl [Hrun Hclaim]
      · iframe Hrun; iexists _; iexact Hclaim
      · itrivial
    try wp_auto
    wp_for_post
    try wp_auto
    iapply HΦ
    itrivial
  ))

set_option maxHeartbeats 8000000 in
theorem Replica.run.wp_proof
    (wp_applyEntry : Replica.applyEntry.spec (GF := GF) (hG := hG))
    (wp_install : Replica.install.spec (GF := GF) (hG := hG))
    (wp_answer : Replica.answer.spec (GF := GF) (hG := hG))
    (wp_request : Replica.request.spec (GF := GF) (hG := hG))
    (wp_splitAllowed : splitAllowed.spec (GF := GF) (hG := hG))
    (wp_saveReady : Storage.saveReady.spec (GF := GF) (hG := hG))
    (wp_Write : github_com.mit_pdos.etcd_grove.examples.lib.durable.Write.spec (GF := GF) (hG := hG))
    (wp_add : Stats.add.spec (GF := GF) (hG := hG))
    (wp_fits : fits.spec (GF := GF) (hG := hG))
    (wp_oneIn : oneIn.spec (GF := GF) (hG := hG))
    (wp_decodeState : decodeState.spec (GF := GF) (hG := hG))
    (wp_Ready : node.Ready.spec (GF := GF) (hG := hG))
    (wp_Advance : node.Advance.spec (GF := GF) (hG := hG))
    (wp_IsEmptySnap : IsEmptySnap.spec (GF := GF) (hG := hG))
    (wp_IsEmptyHardState : IsEmptyHardState.spec (GF := GF) (hG := hG))
    (wp_MustSync : MustSync.spec (GF := GF) (hG := hG))
    (wp_GetData : raftpb.Snapshot.GetData.spec (GF := GF) (hG := hG))
    (wp_GetMetadata : raftpb.Snapshot.GetMetadata.spec (GF := GF) (hG := hG))
    (wp_MdGetIndex : raftpb.SnapshotMetadata.GetIndex.spec (GF := GF) (hG := hG))
    (wp_EGetIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (wp_Append : MemoryStorage.Append.spec (GF := GF) (hG := hG))
    (wp_ApplySnapshot : MemoryStorage.ApplySnapshot.spec (GF := GF) (hG := hG)) :
    Replica.run.spec (GF := GF) (hG := hG) := by
  intro γ vs dir id r n st sts sq ρ f l ap0 hs0 hsp0 S0 m0 snapIndex0 rafted0 Hraf Hsi0
  wp_start as ⟨#Hrr, Hstart, #HhsO0, #Hsend⟩
  ihave #Hrr' := Hrr
  iunfold isReplicaR at Hrr'
  iNamed Hrr'
  ihave #Hrep' := Hrep
  iunfold isReplica at Hrep'
  iNamed Hrep'
  ihave #HrP : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #HkC := Hcl
  iclear Hcl
  try wp_auto
  ihave Hinv := runInv_init γ id r n st ρ l ap0 hs0 S0 m0 pending_ptr lead_ptr snapIndex_ptr hs_ptr
    rafted_ptr hsp0 snapIndex0 rafted0 Hraf Hsi0 $$ [Hstart pending lead snapIndex hs rafted]
  · iframe Hstart pending lead snapIndex hs rafted HhsO0
  wp_for Hinv
  wp_apply (lc := 3) wp_Ready γ.r.cluster kdRaftN id n $$ [$HrP $HisNode] as %ch #Hch
  try wp_auto
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- a `Ready`
    simp only [chan.blockingClausePre]
    icases isReadyChan_recvAu n ch γ.r.cluster kdRaftN id _ _ rfl $$ Hch HisNode Hdrv
      with ⟨%γc, #Hchan, Hau⟩
    iexists Ready, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hchan
    iapply Hau $$ [$Hlc1 $Hlc2]
    inext
    iintro %rdv Hgot
    iunfold readyGot at Hgot
    icases Hgot with ⟨%ce, %es, %h, %L, %ms, %ss, -, #Hce, #Hcomm, Hrs, Hrest, Hlm, Henter, -, -⟩
    ihave ⟨%Hidx, Hrest⟩ := readyRest_indices _ _ _ _ _ _ _ _ _ _ $$ Hrest
    ihave ⟨Hrest, %G4⟩ := readyRest_commit_mono _ _ _ _ _ _ _ _ _ _ _ $$ Hrest
    ihave ⟨Hrest, %G8⟩ := readyRest_commit_le_last _ _ _ _ _ _ _ _ _ _ _ $$ Hrest
    ihave ⟨Hrest, %G20⟩ := ready_ents_wf_G20 _ _ _ _ _ _ _ _ _ _ _ $$ Hrest
    simp only at Hidx G4 G8 G20
    try wp_auto
    cases L with
    | none =>
      ihave ⟨Hrest, %G9⟩ := readyRest_ents_start _ _ _ _ _ _ _ _ _ _ $$ Hrest
      ihave ⟨Hrest, %G10⟩ := readyRest_delivered_le_commit _ _ _ _ _ _ _ _ _ _ $$ Hrest
      ihave ⟨Hrest, %G14⟩ := readyRest_durable_has_delivered _ _ _ _ _ _ _ _ _ _ $$ Hrest
      ihave ⟨Hrest, %G17⟩ := readyRest_ents_above_commit _ _ _ _ _ _ _ _ _ _ $$ Hrest
      ihave ⟨%Hin, Hrest⟩ := readyRest_ceInBatch _ _ _ _ _ _ _ _ _ $$ Hrest
      simp only at G9 G10 G14 G17 Hin
      iunfold readyRest at Hrest
      icases Hrest with ⟨#HesO, Hmsl, Hmsok, -, #Hhs, #Hss, %Hbnd, Hsnap, -⟩
      ihave #Hhs := hsOptC_hsOpt _ _ $$ Hhs
      ihave #Hes := readyEnts_entsRO _ _ _ $$ HesO
      iunfold readySnap at Hsnap
      icases Hsnap with ⟨%Hnull, Happ, #Hcef, -⟩
      ihave %Hesl := entsPts_len _ _ _ $$ Hes
      wp_apply wp_fits rdv.Entries' es DFrac.discard $$ [$Hpkg $Hes] as %b ⟨-, %Hfit⟩
      cases b
      · run_exit
      have Hfit' := Hfit rfl
      simp only [NodeDriverState.afterReady]
      wp_pures
      -- `lead`, from the `SoftState`
      wp_join iprop(∃ lead' : Bool, lead_ptr ↦ lead' ∗ rd_ptr ↦ rdv ∗
          ⌜lead' = true → roleAfter role ss = StateLeader⌝) at next with [lead rd] as ⟨%lead', lead, rd, %Hlead'⟩
      · cases ss with
        | none =>
          iunfold softStateIs at Hss
          icases Hss with %Hn
          try wp_auto
          wp_if_destruct
          rotate_left
          · exfalso; exact Hif Hn
          wp_join_done
          iexists lead
          iframe
          ipureintro
          intro hl
          simp only [roleAfter, Option.map_none, Option.getD_none]; exact Hsi.1 hl
        | some x =>
          obtain ⟨ld, rs⟩ := x
          ihave %Hnn := softStateIs_ne_null _ _ $$ Hss
          iunfold softStateIs at Hss
          icases Hss with ⟨-, #Hld, #Hrs⟩
          try wp_auto
          wp_if_destruct
          · exfalso; exact Hnn Hif
          · try wp_auto
            wp_join_done
            iexists _
            iframe
            ipureintro
            intro hl
            simp only [roleAfter, Option.map_some, Option.getD_some]
            have := (by simpa using hl : rs = (W64 2))
            rw [this]; rfl
      wp_apply wp_IsEmptySnap rdv.Snapshot' DFrac.discard none $$ [$HrP] as %b2 ⟨%Hb2, -⟩
      · unfold snapOpt; ipureintro; exact Hnull
      subst Hb2
      simp only [Option.elim]
      try wp_auto
      wp_apply wp_IsEmptyHardState rdv.HardState' h $$ [$HrP $Hhs]
      try wp_auto
      -- `sync`: entries, or the term or vote moved
      wp_join (Q := fun v => iprop(⌜∃ b : Bool, v = #b ∧ (b = true ↔ (rdv.Entries'.len ≠ W64 0 ∨
          (¬ (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) ∧
            (h.Vote' ≠ hd.Vote' ∨ h.Term' ≠ hd.Term'))))⌝ ∗ rd_ptr ↦ rdv ∗ hs_ptr ↦ hsp ∗
          changed_ptr ↦ !decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)))
        at (if: _ then _ else _) with [rd hs changed] as ⟨%Hv, rd, hs, changed⟩
      · wp_if_destruct
        · try wp_auto
          have Hlen0 := Hif
          wp_if_destruct
          · try wp_auto
            iframe
            ipureintro
            refine ⟨false, rfl, ?_⟩
            simp only [Bool.false_eq_true, false_iff, not_or, not_and]
            refine ⟨fun h1 => h1 Hlen0, fun h1 => absurd h1 (by simpa using Hif)⟩
          · have Hchg := Hif
            try wp_auto
            wp_apply wp_MustSync rdv.HardState' hsp h hl (W64 0) $$ [$HrP $Hhs $HhsO]
            rw [Hhl.1, Hhl.2.1]
            iframe
            ipureintro
            refine ⟨_, rfl, ?_⟩
            simp only [decide_eq_true_eq]
            constructor
            · intro h1; right; exact ⟨by simpa using Hchg, by simpa using h1⟩
            · intro h1; rcases h1 with h1 | ⟨-, h1⟩
              · exact absurd Hlen0 h1
              · rcases h1 with h1 | h1
                · right; left; exact h1
                · right; right; exact h1
        · try wp_auto
          iframe
          ipureintro
          exact ⟨true, rfl, by simp only [true_iff]; exact Or.inl Hif⟩
      obtain ⟨syncb, rfl, Hsync⟩ := Hv
      try wp_auto
      -- `prev := hs`; `hs = rd.HardState` if it changed: `run`'s hard state, below the driver's next
      wp_join iprop(∃ (hsp' : Loc) (hl' : HardStateM), hs_ptr ↦ hsp' ∗ hsOpt hsp' hl' ∗
          ⌜KdHsLe hl' (phsNext hd h)⌝ ∗ rd_ptr ↦ rdv) with [hs rd]
      · -- unchanged
        have Hpe := phsNext_empty hd h (by simpa using Hif)
        iexists hsp, hl
        iframe
        isplitr
        · iexact HhsO
        ipureintro; rw [Hpe]; exact Hhl
      · have Hpe := phsNext_ne hd h (by simpa using Hif)
        try wp_auto
        try wp_join_done
        iexists rdv.HardState', h
        iframe
        isplitr
        · iexact Hhs
        ipureintro; rw [Hpe]; exact ⟨rfl, rfl, Nat.le_refl _⟩
      iintro ⟨%hsp', %hl', hs, #HhsO', %Hhl', rd⟩
      wp_auto
      -- `write`: the batch's, or a commit-only one one time in two
      wp_join iprop(∃ wb : Bool, write_ptr ↦ wb ∗ ⌜syncb = true → wb = true⌝ ∗
          changed_ptr ↦ !decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) ∗ r_ptr ↦ r) at next
        with [write changed r] as ⟨%wb, write, %Hwb, changed, r⟩
      · cases syncb
        · try wp_auto
          wp_if_destruct
          rotate_left
          · wp_apply wp_oneIn (W64 2) (by decide) $$ [$Hpkg] as %b -
            wp_if_destruct
            rotate_left
            · try wp_auto
              wp_join_done
              iexists true; iframe; ipureintro; intro h'; cases h'
            · try wp_auto
              wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
              try wp_auto
              wp_join_done
              iexists false; iframe; ipureintro; intro h'; cases h'
          · wp_join_done
            iexists false; iframe; ipureintro; intro h'; cases h'
        · try wp_auto
          wp_join_done
          iexists true; iframe; ipureintro; intro _; rfl
      -- `split := splitAllowed(hs, prev)`: the term and vote kept
      wp_apply wp_splitAllowed hsp' hsp hl' hl $$ [$Hpkg $HhsO' $HhsO] as %sb %Hsb
      have Hsplit : sb = true → (phsNext hd h).Term' = S.term ∧ (phsNext hd h).Vote' = S.vote := by
        intro hsb; rw [Hsb] at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb
        exact ⟨by rw [← Hhl'.1, hsb.1, Hhl.1, Htie.1], by rw [← Hhl'.2.1, hsb.2, Hhl.2.1, Htie.2]⟩
      try wp_auto
      -- `first`: at role leader, a cut batch's messages sent before the write one time in two
      wp_join (Q := fun v => iprop(⌜∃ fb : Bool, v = #fb ∧ (fb = true → syncb = true ∧ lead' = true)⌝ ∗
          lead_ptr ↦ lead' ∗ sync_ptr ↦ syncb)) at (if: _ then _ else _) with [lead sync]
        as ⟨%Hfv, lead, sync⟩
      · cases lead' <;> cases syncb
        all_goals try wp_auto
        all_goals first
          | (iframe; ipureintro; exact ⟨false, rfl, fun h' => by cases h'⟩)
          | (wp_apply wp_oneIn (W64 2) (by decide) $$ [$Hpkg] as %b -
             iframe; ipureintro; exact ⟨b, rfl, fun _ => ⟨rfl, rfl⟩⟩)
      obtain ⟨fb, rfl, Hfb⟩ := Hfv
      try wp_auto
      -- sent first: at role leader (`readyLeaderMsgs`)
      wp_join iprop((⌜fb = true⌝ ∨ (rdv.Messages' ↦* List.map QMsg.loc ms ∗
            [∗list] q ∈ ms, iprop(msgOut γ.r.cluster q.loc (readyDq q.st) q.st ∗ msgCredits γ.r.cluster kdRaftN q.st))) ∗
          r_ptr ↦ r ∗ rd_ptr ↦ rdv ∗ send_ptr ↦ f) at next with [Hmsl Hmsok Hlm r rd send]
        as ⟨Hmq, r, rd, send⟩
      · cases fb
        · try wp_auto
          wp_join_done
          iframe
          iright
          iframe
        · obtain ⟨-, Hl⟩ := Hfb rfl
          have Hrole := Hlead' Hl
          iunfold readyLeaderMsgs at Hlm
          ihave #Hmsgs := Hlm $$ %Hrole
          try wp_auto
          wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
          try wp_auto
          wp_bind (App (Val #f) _)
          iunfold sendSpec at Hsend
          iapply Hsend $$ [Hmsl Hmsok]
          · iframe Hpkg Hmsl
            iapply kd_readyMsgs_sent $$ [$Hmsok $Hmsgs]
          iintro !> -
          try wp_auto
          wp_join_done
          iframe
          ileft; ipureintro; rfl
      try wp_auto
      -- `dmu`: the phase idle at the driver's durable state, the image's hard state below the driver's
      irename Hfz => HfzD
      wp_apply (lc := 2) sync.Mutex.wp_Lock _ _ $$ [$Hdmu] as ⟨Hlocked, HI⟩
      iunfold kdDmuInv at HI
      iNamed HI
      icases Hlive with ⟨%S1, %o, %pz, Hwr, %HMok, #Hcert, %Hfbd, Hph⟩
      ihave ⟨Hclaim, Hph, %Hidle⟩ := kd_claim_idle γ id n ρ.ph.ph S S1 M pz $$ [Hclaim Hph]
      · iframe Hclaim Hph
      obtain ⟨rfl, HS1, HSM⟩ := Hidle
      subst S1
      icases Hcm with ⟨%c0, Hcm, %Hmc⟩
      ihave %Hcmeq := ghostVar_agree ρ.ph.cm _ _ _ _ $$ Hcm Hcmh
      rw [Hcmeq] at Hmc
      ihave %Hfzd := monoNatLbOwn_valid ρ.ph.ic 1 fz D.length $$ Hic Hicl
      ihave #Hst' : st.[KStorage, go!"img"] ↦□ ip $$ []
      · iexact Himg
      generalize Hst0 : (NodeDriverState.mk (kdStorIface st) D hd none ρ.key S role) = st0
      generalize Hst0' : (NodeDriverState.mk (kdStorIface st) (D ++ ce) (phsNext hd h) (some (es, none)) ρ.key (readyDurable S (phsNext hd h) none es) (roleAfter role ss)) = st0'
      have Hd0 : st0.durable = S := by rw [← Hst0]
      have Hd0' : st0'.durable = readyDurable S (phsNext hd h) none es := by rw [← Hst0']
      have Hh0' : st0'.handling = some (es, none) := by rw [← Hst0']
      have Hhs0' : st0'.hardState = phsNext hd h := by rw [← Hst0']
      -- the batch: a commit-only one entered at once (its durable state's commit only moves); a cut
      -- one at its first write point
      iapply (wp_ncfupd _ _ (by rfl))
      unfold ncfupd
      iintro Hnc
      ihave Hw0 : iprop(|={⊤}=> notCrashed ∗ ∃ w0 : KdWst, kdWstR γ id n st0 st0' ms w0 ∗
          kdWriter ρ.ph.fl (w0.S st0 st0') o ∗ nodeRunning n γ.r.cluster kdRaftN (1 : Qp).half ∗
          ⌜w0 = .done ∧ es = [] ∨ w0 = .at WritePt.init ∧ wb = true⌝) $$ [Hlc1 Hnc Hwr Henter Hrun]
      · cases syncb
        · have Hlen0 : rdv.Entries'.len = W64 0 := by
            refine Classical.byContradiction fun hne => ?_
            exact absurd (Hsync.2 (Or.inl hne)) (by simp)
          have Hes0 : es = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [Hesl.1, Hlen0]; rfl
          have Htv : (phsNext hd h).Term' = S.term ∧ (phsNext hd h).Vote' = S.vote := by
            by_cases hE : h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0
            · rw [phsNext_empty hd h hE]; exact ⟨Htie.1.symm, Htie.2.symm⟩
            · rw [phsNext_ne hd h hE]
              have hn : ¬ (h.Vote' ≠ hd.Vote' ∨ h.Term' ≠ hd.Term') := fun hv =>
                absurd (Hsync.2 (Or.inr ⟨hE, hv⟩)) (by simp)
              simp only [ne_eq, not_or, Decidable.not_not] at hn
              exact ⟨hn.2.trans Htie.1.symm, hn.1.trans Htie.2.symm⟩
          ihave Henter := readyEnterAt_init n γ.r.cluster kdRaftN id st0 st0' ms $$ Henter
          imod kd_enter_now γ id n ρ.ph.fl S o st0 st0' ms Hd0 (fun f hf => (Hfbd f hf).1)
            (by rw [Hd0', Hes0]; exact contents_commit_only S o M hd (phsNext hd h) Hfbd HMok Hmc G4 Htv.1 Htv.2)
            $$ [$Hlc1 $Hnc $HfInv $Hwr $Henter $Hrun] with ⟨Hnc, Hwr, Hres, Hrun⟩
          imodintro
          iframe Hnc Hrun
          iexists KdWst.done
          iunfold kdWstR
          simp only [KdWst.S]
          iframe Hres Hwr
          ipureintro; left; exact ⟨trivial, Hes0⟩
        · imodintro
          iframe Hnc Hrun
          iexists KdWst.at WritePt.init
          iunfold kdWstR
          iframe Henter
          simp only [KdWst.S, NodeDriverState.cutState_init, Hd0]
          iframe Hwr
          ipureintro
          first | (right; exact ⟨rfl, Hwb rfl⟩) | (right; exact ⟨trivial, Hwb rfl⟩) | simp [Hwb rfl]
      imod Hw0 with ⟨Hnc, %w0, Hw, Hwr, Hrun, %Hw0⟩
      imodintro
      iframe Hnc
      -- `saveReady`: the `Ready` applied to the storage and the image, the images to write
      ihave #Hinit := isInitialized_access $$ HrP
      iunfold isInitialized at Hinit
      iNamed Hinit
      iunfold errorsNewVar at ErrSnapOODNew
      icases ErrSnapOODNew with ⟨%eood, #Heood, -⟩
      -- the entries, on the `MemoryStorage` (the range raft lends) and the image
      icases append_none_pre st ρ.ms ρ.γs es $$ Hrec Happ with ⟨%k, %old, ⟨%Hk, %Hk0⟩, Hrange⟩
      have h1 : ∀ (j : Nat) (e : EntryM), es[j]? = some e → uint.nat e.Index' = k + j := by
        intro j e hj
        cases hes : es with
        | nil => rw [hes] at hj; cases hj
        | cons e0 rest =>
          rw [Hk e0 (by rw [hes]; rfl)]
          exact Hidx e0 (by rw [hes]; rfl) j e hj
      have h2 : k + es.length ≤ 2 ^ 61 := by
        cases hes : es with
        | nil => rw [Hk0 hes]; simp
        | cons e0 rest =>
          have := Hfit' e0 (by rw [hes]; rfl)
          rw [Hk e0 (by rw [hes]; rfl)]
          rw [hes] at this
          word
      have Hlast := holds_last S M HSM
      have hk9 : es ≠ [] → k ≤ uint.nat M.prev + 1 +
          M.ents.length := by
        intro hne
        obtain ⟨e0, he0⟩ : ∃ e0, es.head? = some e0 := by
          cases es with
          | nil => exact absurd rfl hne
          | cons x xs => exact ⟨x, rfl⟩
        have := G9 e0 he0
        rw [Hk e0 he0]; omega
      have hsz : uint.nat M.prev + 1 +
          M.ents.length + es.length < 2 ^ 63 := by
        obtain ⟨-, Hp61, Hlen, -⟩ := HMok
        cases hes : es with
        | nil => simp only [List.length_nil]; word
        | cons e0 rest =>
          have := Hfit' e0 (by rw [hes]; rfl)
          rw [hes] at this
          simp only [List.length_cons] at this ⊢
          word
      ihave #HmsInv' := HmsInv
      iunfold memStorInvP at HmsInv'
      icases HmsInv' with ⟨#Hlock, -, -⟩
      ihave #HrecZ := Hrec
      iunfold kdStorRec at HrecZ
      icases HrecZ with ⟨-, -, %HszR⟩
      have Htrip : {{ iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
            memStorLock ρ.ms ρ.γs ∗
            (if es = [] then emp else memLog ρ.γs k (DFrac.own 1) old ∗ memEnd ρ.γs (k + old.length))) ∗
            entsPts rdv.Entries' DFrac.discard es }}
          (App (Val (ρ.ms @!! go.GoType.PointerType MemoryStorage.ty @!! go!"Append")) (Val #rdv.Entries'))
          {{ RET #interface.nil; entsPts rdv.Entries' DFrac.discard es ∗
            (if es = [] then emp else memLog ρ.γs k (DFrac.own 1) es ∗ memEnd ρ.γs (k + es.length)) }} := by
        iintro %Φ ⟨⟨#Hr, #Hl, Hb⟩, He⟩ HΦ
        ihave He : entsPtsZ ρ.γs.sz rdv.Entries' DFrac.discard es $$ [He]
        · rw [HszR]; iapply entsPts_entsPtsZ $$ He
        iapply wp_Append ρ.ms ρ.γs k old es rdv.Entries' DFrac.discard h1 h2 $$ [Hb He]
        · iframe Hr Hl Hb He
        inext
        iintro ⟨He, Hm⟩
        iapply HΦ
        iframe Hm
        iapply entsPtsZ_entsPts $$ He
      try wp_auto
      simp only [Bool.not_true]
      wp_apply wp_saveReady st ρ.ms ρ.γs ip M M.hs false rdv.Snapshot' DFrac.discard memSnapEmpty
          (!decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)) rdv.HardState' h rdv.Entries'
          k es wb sb sts _
          iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ memStorLock ρ.ms ρ.γs ∗
            (if es = [] then emp else memLog ρ.γs k (DFrac.own 1) old ∗ memEnd ρ.γs (k + old.length)))
          iprop(emp)
          iprop(if es = [] then emp else memLog ρ.γs k (DFrac.own 1) es ∗ memEnd ρ.γs (k + es.length))
          (fun h => by cases h) h1 (by simpa [snapImg] using hk9)
          (fun h => by cases h) hsz (fun h => by cases h) (fun h => by cases h)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Htrip)
        $$ [$Hpkg $Hrec $Hst' $Himage $Hmeta $Hhs $Hes $Hstats $Heood Hrange]
        as %imgs ⟨%bl, %Is, Hil, Hbig, %HRI, Himage, Hmeta, -, Hb⟩
      · iframe Hrange Hlock
      simp only [Bool.false_eq_true, ↓reduceIte] at HRI ⊢
      -- the images: what each holds (`plan_none`), their snapshot the image's
      obtain ⟨ch, Hch⟩ : ∃ ch, (!decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)) = ch :=
        ⟨_, rfl⟩
      rw [Hch] at HRI ⊢
      have Hph1 : ch = true → phsNext hd h = h := fun hc =>
        phsNext_ne hd h (by intro hE; rw [← Hch] at hc; simp [hE] at hc)
      have Hph0 : ch = false → phsNext hd h = hd := fun hc =>
        phsNext_empty hd h (by rw [← Hch] at hc; simpa using hc)
      have HsA : saveAfter M none ch h k es = imgAppend (imgSetHardState M (if ch then h else M.hs)) k es := by
        unfold saveAfter snapImg; cases ch <;> simp [imgSetHardState_self]
      have Hhead : es ≠ [] → ∃ e0, es.head? = some e0 := by
        intro hne; cases es with
        | nil => exact absurd rfl hne
        | cons x xs => exact ⟨x, rfl⟩
      have G17' : es ≠ [] → uint.nat hd.Commit' < k := by
        intro hne; obtain ⟨e0, he0⟩ := Hhead hne; rw [Hk e0 he0]; exact G17 e0 he0
      have G9' : es ≠ [] → k ≤ S.last + 1 := by
        intro hne; obtain ⟨e0, he0⟩ := Hhead hne; rw [Hk e0 he0]; exact G9 e0 he0
      have Hsc := img_snap_le_c M hd HMok Hmc
      have HMc := Hmc
      obtain ⟨⟨HmT, HmV, HmC⟩, HmP, HmR⟩ := HMc
      have Hsm7 := HMok.2.2.2.2.2.2.1
      have HA := img_next_ok M S (if ch then h else M.hs) (phsNext hd h).Term' (phsNext hd h).Vote'
        (phsNext hd h).Commit' es k HSM HMok
        (by cases ch
            · rw [Hph0 rfl]; exact ⟨HmT, HmV⟩
            · rw [Hph1 rfl]; exact ⟨rfl, rfl⟩)
        (by cases ch
            · rw [Hph0 rfl]; exact HmC
            · rw [Hph1 rfl]; exact Nat.le_refl _)
        (by omega)
        (by cases ch
            · simpa using Hsm7
            · have := Hph1 rfl; simp only [↓reduceIte]; rw [← this]; omega)
        h1 G20 (fun _ => h2) G8 G9' (fun hne => by have := G17' hne; omega)
        (fun hne => by have := G17' hne; omega)
      rw [← HsA] at HA
      obtain ⟨AI, HAd⟩ : ∃ AI, saveAfter M none ch h k es = AI := ⟨_, rfl⟩
      rw [HAd] at HA HsA ⊢
      have HAok : KdFileOk AI ∧ StorageHolds st0'.durable (kdContents (some AI)) := by rw [Hd0']; exact HA
      have HAprev : AI.prev = M.prev := by rw [HsA, imgAppend_prev]; rfl
      have HAsnap : AI.snap = M.snap := by rw [HsA, imgAppend_snap]; rfl
      have HAhs : AI.hs = if ch then h else M.hs := by rw [HsA, imgAppend_hs]; rfl
      have Hplan : PlanFrom st0 st0' w0 Is := by
        refine plan_none st0 st0' M ch h k es wb sb Is w0 HRI Hw0
          (by rw [HAd]; exact HAok) ?_
        intro hsb _ cs Hcs
        have Htv := Hsplit hsb
        rw [HAd]
        refine split_plan_none st0 st0' M AI ch k es cs Hh0' (by rw [Hhs0', Hd0]; exact Htv)
          (by rw [Hd0]; exact HSM) HMok h1 G20 (fun _ => h2) (by rw [Hd0]; exact G9')
          (fun hne => by have := G17' hne; omega) Hcs HAok ?_
        intro _
        have H3 := img_next_ok M S M.hs (phsNext hd h).Term' (phsNext hd h).Vote'
          (phsNext hd h).Commit' es k HSM HMok ⟨by rw [Htv.1]; exact HSM.2.2.2.1, by rw [Htv.2]; exact HSM.2.2.2.2.1⟩
          (by omega) (by omega) (by simpa using Hsm7)
          h1 G20 (fun _ => h2) G8 G9' (fun hne => by have := G17' hne; omega)
          (fun hne => by have := G17' hne; omega)
        rw [imgSetHardState_self] at H3
        have Hi3 : imgSetHardState AI M.hs = imgAppend M k es := by
          rw [HsA, imgSetHardState_imgAppend]
          congr 1
        rw [Hi3, Hd0']
        exact H3
      have Hsnaps := readyImgs_snap M none ch h k es wb sb Is HRI
      have HMA : uint.nat M.hs.Commit' ≤ uint.nat AI.hs.Commit' := by
        rw [HAhs]; cases ch
        · simp
        · have := Hph1 rfl; simp only [↓reduceIte]; rw [← this]; omega
      ihave %Hbl := BigSepL2.bigSepL2_length $$ Hbig
      ihave %Hill := ownSlice_len $$ Hil
      icases Hcpm with ⟨%qc, Hcpm⟩
      ihave #Hdur : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable
        $$ []
      · iPkgInit
      -- the writes, in order: each moves the batch as the plan says
      ihave IH : iprop(∃ (j : w64) (w : KdWst) (o' : Option StorFile) (bv : GoSlice),
          "i" ∷ i_ptr ↦ j ∗ "b" ∷ b_ptr ↦ bv ∗ "Hil" ∷ imgs ↦* bl ∗
          "Hbig" ∷ ([∗list] b;I ∈ bl.drop (sint.nat j);Is.drop (sint.nat j), b ↦* encStor I) ∗
          "Hw" ∷ kdWstR γ id n st0 st0' ms w ∗ "Hwr" ∷ kdWriter ρ.ph.fl (w.S st0 st0') o' ∗
          "Hrun" ∷ nodeRunning n γ.r.cluster kdRaftN (1 : Qp).half ∗
          "Hdh" ∷ DurFs.durHandle ρ.ph.fl.γd ρ.ph.fl.df ρ.ph.fl.fR ∗
          "Hcpm" ∷ Fs.osCallPerm (Fs.callKey ρ.ph.fl.fR ρ.ph.fl.df.d) qc ∗ "r" ∷ r_ptr ↦ r ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.nat j ≤ Is.length ∧ PlanFrom st0 st0' w (Is.drop (sint.nat j)) ∧
            ∀ f, o' = some f → StorWf f ∧ uint.nat f.hs.Commit' ≤ uint.nat AI.hs.Commit' ∧
              uint.nat f.prev ≤ uint.nat AI.prev ∧
              uint.nat f.snap.Metadata'.Index' ≤ uint.nat AI.snap.Metadata'.Index'⌝)
        $$ [i b Hil Hbig Hw Hwr Hrun Hdh Hcpm r]
      · iexists W64 0, w0, o, _
        rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.drop_zero]
        iframe
        ipureintro
        refine ⟨by decide, by simp, Hplan, ?_⟩
        intro f hf
        obtain ⟨h0, h1', h2', h3'⟩ := Hfbd f hf
        exact ⟨h0, by omega, by rw [HAprev]; exact h2', by rw [HAsnap]; exact h3'⟩
      wp_for IH
      wp_if_destruct
      · -- a write
        have Hjl : sint.nat j < Is.length := by rw [← Hbl, Hill.1]; word
        obtain ⟨I, HI⟩ : ∃ I, Is[sint.nat j]? = some I := ⟨_, List.getElem?_eq_getElem Hjl⟩
        obtain ⟨bI, HbI⟩ : ∃ bI, bl[sint.nat j]? = some bI := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have Hdi : Is.drop (sint.nat j) = I :: Is.drop (sint.nat j + 1) := by
          rw [List.drop_eq_getElem_cons Hjl]; congr; exact (List.getElem?_eq_some_iff.1 HI).2
        have Hdb : bl.drop (sint.nat j) = bI :: bl.drop (sint.nat j + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]; congr; exact (List.getElem?_eq_some_iff.1 HbI).2
        obtain ⟨Hj0, Hjle, Hpl, Hfo⟩ := Hj
        rw [Hdi] at Hpl
        obtain ⟨HIok, mv, w', Hstep, HIS, Hpl'⟩ := Hpl
        rw [Hdi, Hdb]
        icases Hbig with ⟨HbI, Hbig⟩
        try wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z imgs.len from ⟨Hj0, by omega⟩)]
        wp_apply wp_load_slice_index imgs (sint.Z j) bl (DFrac.own 1) bI Hj0 $$ [Hil] as Hil
        · iframe Hil; ipureintro; rw [show (sint.Z j).toNat = sint.nat j by word]; exact HbI
        try wp_auto
        ihave %HbIl := ownSlice_len $$ HbI
        wp_apply (lc := 3) wp_bytes_to_string bI (encStor I) (DFrac.own 1) $$ [$HbI] as -
        try wp_auto
        have Hdl : (encStor I).length < 2 ^ 63 := by have := HbIl.1; word
        rw [← Hdf.2]
        have HsnI : I.snap = M.snap := Hsnaps I (List.mem_of_getElem? HI)
        wp_apply wp_kd_write wp_Write γ id n ρ.ph st0 st0' ms w w' mv (1 : Qp).half qc I o' Hstep HIok HIS
            Hdf.1 Hdl $$ Hdur Hos HosS Hdi Hdh Hcpm HfInv Harm Hwr Hlc1 Hlc2 Hlc3 Hrun [] Hw
        · rw [HsnI]; iexact Hcert
        iintro Hdh Hcpm Hwr Hrun Hw
        try wp_auto
        wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
        try wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, w', some I, bI
        have Hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
        rw [Hj1]
        iframe
        ipureintro
        refine ⟨by word, by omega, Hpl', ?_⟩
        intro f hf
        cases hf
        obtain ⟨HIp, HIh⟩ := readyImgs_shape M none ch h k es wb sb Is HRI I (List.mem_of_getElem? HI)
        rw [HAd] at HIh
        refine ⟨HIok.1, ?_, by rw [HIp, HAprev]; exact Nat.le_refl _, by rw [HsnI, HAsnap]; exact Nat.le_refl _⟩
        rcases HIh with h' | h'
        · rw [h']; exact HMA
        · rw [h']; exact Nat.le_refl _
      -- the writes done: the batch entered
      obtain ⟨Hj0, Hjle, Hpl, Hfo⟩ := Hj
      have Hjn : sint.nat j = Is.length := by rw [← Hbl, Hill.1]; word
      rw [Hjn, List.drop_length] at Hpl
      have Hwd : w = KdWst.done := Hpl
      subst Hwd
      iunfold kdWstR at Hw
      try wp_auto
      -- the frozen bound raised to the delivered log; the receipt
      imod append_none_post st ρ.ms ρ.γs c D ce es k Hsi.2.2.1 Hin Hidx Hk
        $$ Hrec HfzD Hcef Hb with ⟨#HfzD', Hrcpt⟩
      have HcL : uint.nat M.hs.Commit' ≤ uint.nat M.prev + M.ents.length := HMok.2.2.2.2.2.2.2.1
      have Hfz0c : max fz (uint.nat M.prev) ≤ uint.nat hd.Commit' := by
        rcases Hfzc with h' | h' <;> omega
      have Hfz0l : max fz (uint.nat M.prev) ≤ uint.nat M.prev + M.ents.length := by
        rcases Hfzc with h' | h' <;> omega
      have Htk := imgAppend_take (imgSetHardState M (if ch then h else M.hs)) k es
        (max fz (uint.nat M.prev) - uint.nat M.prev)
        (fun hne => by have := G17' hne; simp only [imgSetHardState]; omega)
        (by simp only [imgSetHardState]; omega)
      rw [← HsA] at Htk
      have HbS : uint.nat S.base.index' ≤ uint.nat M.prev := by
        have := HSM.1; simp only [kdContents] at this; word
      have Hent := img_frozen_facts AI (readyDurable S (phsNext hd h) none es) (D ++ ce) (uint.nat M.prev)
        (max fz (uint.nat M.prev)) (max fz (uint.nat M.prev)) (by rw [← Hd0']; exact HAok.2)
        (by rw [HAprev]) (Nat.le_refl _) (by omega) (by
          intro i hi1 hi2
          have hj : i - D.length - 1 < ce.length := by simp only [List.length_append] at hi2; omega
          obtain ⟨x, hx⟩ : ∃ x, ce[i - D.length - 1]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
          refine ⟨x, ?_, ?_⟩
          · rw [List.getElem?_append_right (by omega), show i - 1 - D.length = i - D.length - 1 by omega]
            exact hx
          · have Hg := G14 (i - D.length - 1) x hx (by rw [readyDurable_base_none]; omega)
            rw [readyDurable_base_none] at Hg ⊢
            rw [show ((D.length : Int) + 1 + ((i - D.length - 1 : Nat) : Int)) = (i : Int) by omega,
              show D.length + (i - D.length - 1) - uint.nat S.base.index' =
                i - 1 - uint.nat S.base.index' by omega] at Hg
            exact Hg)
      ihave #Hfzo : memLog ρ.γs (uint.nat M.prev + 1) DFrac.discard
          (M.ents.take (max fz (uint.nat M.prev) - uint.nat M.prev)) $$ []
      · rw [show max fz (uint.nat M.prev) - uint.nat M.prev = fz - uint.nat M.prev by omega]
        iexact Hfz
      ihave #Hfz3 := frozen_extend ρ.γs (uint.nat M.prev) M.ents AI.ents c (max fz (uint.nat M.prev))
        (D ++ ce) (by omega) (by omega) Htk Hent $$ [Hfzo HfzD']
      · iframe Hfzo HfzD'
      have Hfzc3 : max (max fz (uint.nat M.prev)) (D ++ ce).length ≤ uint.nat AI.hs.Commit' ∨
          max (max fz (uint.nat M.prev)) (D ++ ce).length ≤ uint.nat AI.prev := by
        rw [HAhs, HAprev]
        have G10' := G10
        cases ch
        · rw [Hph0 rfl] at G10'
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [↓reduceIte]
          have := Hph1 rfl
          left; rw [← this]; omega
      have HAc : KdImgC AI (phsNext hd h) := by
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [HAhs]; cases ch
          · rw [Hph0 rfl]; exact HmT
          · rw [Hph1 rfl]; rfl
        · rw [HAhs]; cases ch
          · rw [Hph0 rfl]; exact HmV
          · rw [Hph1 rfl]; rfl
        · rw [HAhs]; cases ch
          · rw [Hph0 rfl]; exact HmC
          · rw [Hph1 rfl]; exact Nat.le_refl _
        · rw [HAprev]; omega
        · rw [HAprev, HAhs]; cases ch
          · rw [Hph0 rfl]; simpa using HmR
          · rw [Hph1 rfl]; simp only [↓reduceIte]; omega
      -- `dmu` closed: the image after the `Ready`, the file written (or kept), the phase idle
      imod ghostVar_update_halves ((none : Option GName), st0'.durable) ρ.ph.ph _ _ $$ Hph Hclaim
        with ⟨Hph, Hclaim⟩
      ihave Hcm : ghostVar ρ.ph.cm (1 : Qp).half hd $$ [Hcm]
      · rw [← Hcmeq]; iexact Hcm
      imod ghostVar_update_halves (phsNext hd h) ρ.ph.cm _ _ $$ Hcm Hcmh with ⟨Hcm, Hcmh⟩
      imod mono_nat_own_update (max (max fz (uint.nat M.prev)) (D ++ ce).length) (by omega) $$ Hic
        with ⟨Hic, #Hicl'⟩
      ihave Hmeta : memStorMeta ρ.ms ρ.γs AI.hs $$ [Hmeta]
      · rw [HAhs]; iexact Hmeta
      ihave #Hfz3' : memLog ρ.γs (uint.nat AI.prev + 1) DFrac.discard
          (AI.ents.take (max (max fz (uint.nat M.prev)) (D ++ ce).length - uint.nat AI.prev)) $$ []
      · rw [HAprev]; iexact Hfz3
      ihave His : monoNatAuthOwn ρ.ph.is 1 (uint.nat AI.snap.Metadata'.Index') $$ [His]
      · rw [HAsnap]; iexact His
      ihave #HcertA : kdSnapCert γ AI.snap $$ []
      · rw [HAsnap]; iexact Hcert
      ihave Hwr : kdWriter ρ.ph.fl st0'.durable o' $$ [Hwr]
      · simp only [KdWst.S]; iexact Hwr
      wp_apply sync.Mutex.wp_Unlock _ _ $$ [$Hdmu $Hlocked Himage Hmeta Hic His Hcm Hdh Hcpm Hwr Hph]
      · inext
        iunfold kdDmuInv
        iexists ip, AI, max (max fz (uint.nat M.prev)) (D ++ ce).length
        iframe Himg Himage Hmeta Hic Hfz3' His Hdh
        isplitr
        · ipureintro; exact Hfzc3
        isplitl [Hcm]
        · iexists phsNext hd h; iframe Hcm; ipureintro; exact HAc
        isplitl [Hcpm]
        · iexists qc; iexact Hcpm
        iexists st0'.durable, o', KdPhase.idle
        iframe Hwr HcertA
        isplitr
        · ipureintro; exact HAok.1
        isplitr
        · ipureintro; exact Hfo
        simp only [kdPhaseInv]
        iframe Hph
        ipureintro; exact HAok.2
      try wp_auto
      subst Hst0 Hst0'
      iunfold kdBatchRes at Hw
      icases Hw with ⟨Hdrv, #Hmsgs⟩
      -- sent after the write
      wp_join iprop(r_ptr ↦ r ∗ rd_ptr ↦ rdv ∗ send_ptr ↦ f) at next with [Hmq r rd send]
        as ⟨r, rd, send⟩
      · cases fb
        · icases Hmq with (%h' | ⟨Hmsl, Hmsok⟩)
          · cases h'
          try wp_auto
          wp_bind (App (Val #f) _)
          iunfold sendSpec at Hsend
          iapply Hsend $$ [Hmsl Hmsok]
          · iframe Hpkg Hmsl
            iapply kd_readyMsgs_sent $$ [$Hmsok $Hmsgs]
          iintro !> -
          try wp_auto
          wp_join_done
        · try wp_auto
          wp_join_done
      -- the read states, noted
      icases Hrs with ⟨%rsts, #Hsts, #Hstsok⟩
      ihave Hvs := kd_readStatesPts_rsOk γ.r.cluster rdv.ReadStates' rsts $$ [Hsts Hstsok]
      · iframe Hsts Hstsok
      icases Hvs with ⟨%vls, #Hvls, #Hvlsok⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$Hpv $Hpcap $Hvls] as %pv' ⟨Hpv, Hpcap, -⟩
      ihave #Hps' : iprop([∗list] v ∈ ps ++ vls, rsOk γ.r.cluster v) $$ []
      · iapply (BigSepL.bigSepL_append (Φ := fun _ v => rsOk (GF := GF) γ.r.cluster v)).2
        iframe Hps Hvlsok
      iclear Hps
      -- applying the committed entries, in order (those the replicated state covers skipped)
      iunfold committedEntriesAt at Hce
      icases entsPts_elim _ _ _ $$ Hce with ⟨%cls, #Hcel, #Hceb⟩
      ihave %Hcelen := ownSlice_len $$ Hcel
      ihave %Hcebl := entsBig_length $$ Hceb
      rw [raft_kvreconf.kvr_toEntries_length] at Hcebl
      ihave ⟨Hdrv, #Hdl⟩ := nodeDriver_deliveredLogLb _ _ _ _ $$ Hdrv
      icases nodeDriver_nodeCommitLb _ _ _ _ $$ Hdrv with ⟨Hdrv, #HclD⟩
      ihave %Hlen61 := kd_frozenTo_len _ _ _ $$ HfzD'
      ihave #HfzM := HfzD'
      iunfold raft_kvreconf.frozenTo at HfzM
      try wp_auto
      -- the view at `D ++ ce`: the node's configuration stays at `len ap` while `ap` is ahead
      ihave ⟨%HDap, Hview⟩ : iprop(⌜D.length ≤ ap.length⌝ ∗
          ((⌜D.length + sint.nat (W64 0) = ap.length⌝ ∗ appNode γ n (D ++ ce) ap.length m) ∨
          (⌜D.length + sint.nat (W64 0) < ap.length⌝ ∗
            nodeConfig n γ.r.cluster kdRaftN ⟨ap.length, m⟩))) $$ [Hview]
      · icases Hview with (⟨%Heq, Hv⟩ | ⟨%Hlt, Hc, -⟩)
        · isplitr
          · ipureintro; omega
          ileft
          isplitr
          · ipureintro; simp only [show sint.nat (W64 0) = 0 from rfl]; omega
          rw [← Heq]
          iapply appNode_extend γ n D (D ++ ce) D.length m (List.prefix_append _ _) (Nat.le_refl _)
            $$ [$Hv $Hdl]
        · isplitr
          · ipureintro; omega
          iright
          iframe Hc
          ipureintro; simp only [show sint.nat (W64 0) = 0 from rfl]; omega
      ihave IH : iprop(∃ (k : w64) (ev : Loc) (si rf : w64) (ap' : List LogEntry) (csp' : Loc)
          (m' : Membership) (A' : GMap (List w8) (List w8)),
          "i" ∷ i_ptr ↦ k ∗ "e" ∷ e_ptr ↦ ev ∗ "r" ∷ r_ptr ↦ r ∗ "snapIndex" ∷ snapIndex_ptr ↦ si ∗
          "rafted" ∷ rafted_ptr ↦ rf ∗
          "Hown" ∷ repOwn γ r ap' (W64 ap'.length) csp' m' mA A' ∗
          "Hview" ∷ ((⌜D.length + sint.nat k = ap'.length⌝ ∗ appNode γ n (D ++ ce) ap'.length m') ∨
            (⌜D.length + sint.nat k < ap'.length⌝ ∗ nodeConfig n γ.r.cluster kdRaftN ⟨ap'.length, m'⟩)) ∗
          "Hrun" ∷ nodeRunning n γ.r.cluster kdRaftN (1 : Qp).half ∗
          "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ (ce.length : Int) ∧ c ≤ uint.nat si ∧
            uint.nat rf = D.length + sint.nat k ∧ D.length + sint.nat k ≤ ap'.length ∧
            (ap'.length ≤ uint.nat si ∨ ap'.length ≤ D.length + sint.nat k)⌝)
        $$ [i e r snapIndex rafted Hown Hview Hrun]
      · iexists W64 0, _, snapIndex, rafted, ap, csp, m, A
        iframe
        ipureintro
        simp only [show sint.nat (W64 0) = 0 from rfl, Nat.add_zero]
        exact ⟨by word, by word, Hsi.2.1, Hsi.2.2.2.1, HDap, Hsi.2.2.2.2⟩
      wp_for IH
      wp_if_destruct
      · have Hlt : sint.nat k < ce.length := by rw [← Hcebl, Hcelen.1]; have := Hk.1; word
        obtain ⟨en, Hen⟩ : ∃ en, ce[sint.nat k]? = some en := ⟨_, List.getElem?_eq_getElem Hlt⟩
        have HD'len : D.length + sint.nat k < (D ++ ce).length := by
          simp only [List.length_append]; omega
        have H61 : (D ++ ce).length < 2 ^ 61 := Hlen61 (by have := Hsi.2.2.1; omega)
        have Hget : (LogEntry.toEntries ce D.length)[sint.nat k]? =
            some (en.toEntryM (W64 (((D.length + sint.nat k : Nat) : Int) + 1))) := by
          rw [raft_kvreconf.kvr_toEntries_get _ _ _ _ Hen]; push_cast; rfl
        ihave ⟨%ln, %Hln, #Hent⟩ := entsBig_lookup cls _ (sint.nat k) _ Hget $$ Hceb
        simp only [show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z rdv.CommittedEntries'.len from ⟨Hk.1, Hif⟩,
          _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index rdv.CommittedEntries' (sint.Z k) _ DFrac.discard ln Hk.1 $$ [Hcel] as -
        · iframe Hcel; ipureintro; rw [show (sint.Z k).toNat = sint.nat k by word]; exact Hln
        have Htk : ce.take (sint.nat k + 1) = ce.take (sint.nat k) ++ [en] := by
          rw [List.take_add_one, Hen]; rfl
        have Hpre : (D ++ ce).take (D.length + sint.nat k) ++ [en] <+: D ++ ce := by
          rw [List.take_length_add_append, List.append_assoc, ← Htk]
          exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
        ihave ⟨Hown, #Hap', #Hcfg', %Hapl⟩ := repOwn_facts γ r ap' _ csp' m' mA A' $$ Hown
        ihave %Hag := isCommittedLogLb_agree γ.r.cluster ap' (D ++ ce) $$ [$Hap' $Hcomm]
        have Hcov : D.length + sint.nat k < ap'.length ∨ ap' <+: D ++ ce := by
          by_cases hc : D.length + sint.nat k < ap'.length
          · exact .inl hc
          · right; rcases Hag with h' | h'
            · exact h'
            · have := h'.length_le; omega
        ihave ⟨Hvpre, Hvcfg⟩ : iprop((if D.length + sint.nat k < ap'.length then emp
              else appNode γ n (D ++ ce) ap'.length m') ∗
            (if D.length + sint.nat k < ap'.length then nodeConfig n γ.r.cluster kdRaftN ⟨ap'.length, m'⟩
              else emp)) $$ [Hview]
        · by_cases hc : D.length + sint.nat k < ap'.length
          · simp only [hc, ↓reduceIte]
            icases Hview with (⟨%Heq, -⟩ | ⟨-, Hc⟩)
            · exfalso; omega
            · iframe Hc
          · simp only [hc, ↓reduceIte]
            icases Hview with (⟨-, Hv⟩ | ⟨%Hlt', -⟩)
            · iframe Hv
            · exfalso; omega
        wp_apply wp_applyEntry γ vs dir id r n st sts sq ρ.ms ρ.γs ρ.ph (1 : Qp).half ap' _ csp' m' mA A'
            (D ++ ce) (D.length + sint.nat k) en ln Hpre Hcov (by push_cast; omega) (by word)
            Hk.2.2.2.2.1
          $$ [$Hrep $Hown $Hvpre $Hent $Hcomm $Hrun] as ⟨%ap2, %csp2, %m2, %A2, %Hap2, Hown, Hvpost, Hrun⟩
        have Hap2f : D.length + sint.nat k + 1 ≤ ap2.length ∧
            (ap2.length ≤ uint.nat si ∨ ap2.length ≤ D.length + sint.nat k + 1) := by
          by_cases hc : D.length + sint.nat k < ap'.length
          · simp only [hc, ↓reduceIte] at Hap2; subst ap2; have := Hk.2.2.2.2.2; omega
          · simp only [hc, ↓reduceIte] at Hap2; subst ap2; simp only [List.length_append, List.length_singleton]
            have := Hk.2.2.2.2.1; omega
        ihave ⟨Hown, #Hap2', #Hcfg2, %Hap2l⟩ := repOwn_facts γ r ap2 _ csp2 m2 mA A2 $$ Hown
        ihave Hview2 : iprop((⌜D.length + (sint.nat k + 1) = ap2.length⌝ ∗
              appNode γ n (D ++ ce) ap2.length m2) ∨
            (⌜D.length + (sint.nat k + 1) < ap2.length⌝ ∗
              nodeConfig n γ.r.cluster kdRaftN ⟨ap2.length, m2⟩)) $$ [Hvpost Hvcfg]
        · by_cases hc : D.length + sint.nat k < ap'.length
          · simp only [hc, ↓reduceIte] at Hap2; subst ap2
            simp only [hc, ↓reduceIte]
            ihave %Hm := confAt_agree γ.r.cluster _ m' m2 $$ [$Hcfg' $Hcfg2]
            subst Hm
            rcases Nat.lt_or_ge (D.length + sint.nat k + 1) ap'.length with h' | h'
            · iright; iframe Hvcfg; ipureintro; omega
            · ileft
              isplitr
              · ipureintro; omega
              iapply appNode_at γ n (D ++ ce) ap'.length m' $$ [$Hvcfg $Hdl]
          · simp only [hc, ↓reduceIte] at Hap2; subst ap2
            simp only [hc, ↓reduceIte]
            ileft
            isplitr
            · ipureintro; simp only [List.length_append, List.length_singleton]; omega
            iexact Hvpost
        ihave %Hag2 := isCommittedLogLb_agree γ.r.cluster ap2 (D ++ ce) $$ [$Hap2' $Hcomm]
        have Hpre2 : uint.nat si < ap2.length → ap2 <+: D ++ ce := by
          intro hs
          rcases Hag2 with h' | h'
          · exact h'
          · have := h'.length_le
            have hl : (D ++ ce).length = ap2.length := by have := Hap2f.2; omega
            rw [← h'.eq_of_length hl]
            exact List.prefix_refl _
        have Hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
        try wp_auto
        wp_apply wp_EGetIndex.1 ln DFrac.discard _ $$ [$Hpb $Hent] as -
        try simp only [LogEntry.toEntryM]
        try wp_auto
        wp_apply wp_oneIn (W64 8) (by decide) $$ [$Hpkg] as %b -
        wp_if_destruct
        · wp_for_post
          iframe
          iexists k + W64 1, ln, si, W64 (((D.length + sint.nat k : Nat) : Int) + 1), ap2, csp2, m2, A2
          rw [Hk1]
          iframe
          ipureintro
          refine ⟨by word, by word, Hk.2.2.1, by word, by omega, by omega⟩
        · ihave Hicp : iprop(⌜ap2.length ≤ uint.nat si⌝ ∨ monoNatLbOwn ρ.ph.ic ap2.length) $$ []
          · rcases Nat.lt_or_ge (uint.nat si) ap2.length with h' | h'
            · iright
              iapply monoNatLbOwn_le ap2.length (by have := (Hpre2 h').length_le; omega) $$ Hicl'
            · ileft; ipureintro; exact h'
          wp_apply wp_request γ vs dir id r n st sts sq ρ ap2 csp2 m2 mA A2 (D ++ ce) c si (W64 0) true
              Hpre2 Hk.2.2.1 (by simp)
            $$ [$Hrr $Hown $Hcp $HfzM $Hdl $HclD Hicp] as %ret ⟨Hown, %Hsv1⟩
          · iframe Hicp; ileft; ipureintro; rfl
          wp_for_post
          iframe
          iexists k + W64 1, ln, ret, W64 (((D.length + sint.nat k : Nat) : Int) + 1), ap2, csp2, m2, A2
          rw [Hk1]
          iframe
          ipureintro
          refine ⟨by word, by word, ?_, by word, by omega, ?_⟩
          · rcases Hsv1 with h' | ⟨h', h''⟩
            · rw [h']; exact Hk.2.2.1
            · rw [h']; have := Hk.2.2.1; word
          · rcases Hsv1 with h' | ⟨h', h''⟩
            · rw [h']; omega
            · left; rw [h']; word
      · have Hfull : sint.nat k = ce.length := by
          rw [← Hcebl, Hcelen.1]; have := Hk.2.1; have := Hk.1; word
        obtain ⟨-, -, Hc1, Hrf, HDk, Hdisj⟩ := Hk
        rw [Hfull] at Hrf HDk Hdisj
        have HDce : (D ++ ce).length = D.length + ce.length := List.length_append
        ihave ⟨Hown, #Hap', #Hcfg', %Hapl⟩ := repOwn_facts γ r ap' _ csp' m' mA A' $$ Hown
        ihave %Hag := isCommittedLogLb_agree γ.r.cluster ap' (D ++ ce) $$ [$Hap' $Hcomm]
        wp_apply wp_answer γ vs dir id r n st sts sq ρ.ms ρ.γs ρ.ph ap' _ csp' m' mA A' pv' (ps ++ vls)
            (DFrac.own 1) (by word) $$ [$Hrep $Hown $Hpv $Hps'] as %rest ⟨Hown, %ps', Hrest, Hcap2, #Hps2⟩
        -- `r.node.Advance()`: the view opened (nothing skipped while `ap` is ahead)
        ihave #HkC' := HkC
        iunfold kdCluster at HkC'
        icases HkC' with ⟨#Hic, -⟩
        ihave ⟨%v, Hcfg, #Hsk, Hback⟩ : iprop(∃ v : ConfigView, nodeConfig n γ.r.cluster kdRaftN v ∗
            skippedIn γ.r.cluster (D ++ ce) v.applied (D ++ ce).length ∗
            (nodeConfig n γ.r.cluster kdRaftN v -∗
              ((⌜(D ++ ce).length = ap'.length⌝ ∗ appNode γ n (D ++ ce) (D ++ ce).length m') ∨
               (⌜(D ++ ce).length < ap'.length⌝ ∗ nodeConfig n γ.r.cluster kdRaftN ⟨ap'.length, m'⟩ ∗
                 deliveredLogLb n γ.r.cluster kdRaftN (D ++ ce))))) $$ [Hview]
        · rw [Hfull]
          icases Hview with (⟨%Heq, Hv⟩ | ⟨%Hlt, Hc⟩)
          · rw [show (D ++ ce).length = ap'.length by omega]
            icases appNode_open γ n (D ++ ce) ap'.length m' $$ Hv with ⟨%v, Hcfg, #Hsk, Hback⟩
            iexists v
            iframe Hcfg Hsk
            iintro Hc
            ileft
            isplitr
            · ipureintro; rfl
            iapply Hback $$ Hc
          · iexists ⟨ap'.length, m'⟩
            iframe Hc
            isplitr
            · iapply skippedIn_noConf
              intro j e h1 h2; simp only at h1; omega
            iintro Hc
            iright
            iframe Hc Hdl
            ipureintro; omega
        wp_apply wp_Advance n γ.r.cluster kdRaftN id _ es none v rfl (fun _ h => by cases h)
          $$ [$HrP $Hic $HisNode $Hdrv $Hrcpt $Hcfg $Hsk] as Hadv
        icases Hadv with (⟨Hdrv, #Hal', Hcfg⟩ | ⟨#Hstop, -⟩)
        rotate_left
        · iexfalso
          iapply nodeRunning_stopped n γ.r.cluster kdRaftN _ $$ [$Hrun $Hstop]
        ihave Hview := Hback $$ Hcfg
        -- `snapIndex = r.request(snapIndex, oneIn(4), bound)`, `bound` raft's applied index or `0`
        try wp_auto
        wp_apply wp_oneIn (W64 4) (by decide) $$ [$Hpkg] as %b1 -
        wp_join iprop(∃ bnd : w64, bound_ptr ↦ bnd ∗ rafted_ptr ↦ rf ∗ ⌜bnd = W64 0 ∨ bnd = rf⌝)
          at next with [bound rafted] as ⟨%bnd, bound, rafted, %Hbnd'⟩
        · wp_if_destruct
          · try wp_auto
            wp_join_done
            iexists _; iframe; ipureintro; first | (left; rfl) | (right; rfl)
          · wp_join_done
            iexists _; iframe; ipureintro; first | (left; rfl) | (right; rfl)
        try wp_auto
        wp_apply wp_oneIn (W64 4) (by decide) $$ [$Hpkg] as %b2 -
        have Hpre2 : uint.nat si < ap'.length → ap' <+: D ++ ce := by
          intro hs
          rcases Hag with h' | h'
          · exact h'
          · have := h'.length_le
            have hl : (D ++ ce).length = ap'.length := by omega
            rw [← h'.eq_of_length hl]
            exact List.prefix_refl _
        ihave Hicp : iprop(⌜ap'.length ≤ uint.nat si⌝ ∨ monoNatLbOwn ρ.ph.ic ap'.length) $$ []
        · rcases Nat.lt_or_ge (uint.nat si) ap'.length with h' | h'
          · iright
            iapply monoNatLbOwn_le ap'.length (by have := (Hpre2 h').length_le; omega) $$ Hicl'
          · ileft; ipureintro; exact h'
        ihave Hbndp : iprop(⌜bnd = W64 0⌝ ∨ nodeAppliedLb γ.r.cluster ρ.key (uint.nat bnd)) $$ []
        · rcases Hbnd' with h' | h'
          · ileft; ipureintro; exact h'
          · iright; rw [h', Hrf, ← HDce]; iexact Hal'
        have Hble : uint.nat bnd ≤ (D ++ ce).length := by
          rcases Hbnd' with h' | h'
          · rw [h']; simp
          · rw [h', Hrf]; omega
        wp_apply wp_request γ vs dir id r n st sts sq ρ ap' csp' m' mA A' (D ++ ce) c si bnd b2
            Hpre2 Hc1 Hble
          $$ [$Hrr $Hown $Hcp $HfzM $Hdl $HclD Hicp Hbndp] as %ret ⟨Hown, %Hsv1⟩
        · iframe Hicp Hbndp
        -- the loop's invariant, at `D ++ ce`
        ihave #Hicl2 : monoNatLbOwn ρ.ph.ic (D ++ ce).length $$ []
        · iapply monoNatLbOwn_le (D ++ ce).length (by omega) $$ Hicl'
        wp_for_post
        iframe
        unfold runInv
        iexists D ++ ce, phsNext hd h, readyDurable S (phsNext hd h) none es, roleAfter role ss, ap', csp',
          mA, m', A', ret, rf, c, rest, ps', lead', hsp', hl'
        iframe
        iframe Hcp HfzD' HhsO' Hps2 Hicl2
        ipureintro
        obtain ⟨Ht, Hv, -⟩ := readyDurable_tv S (phsNext hd h) none es
        refine ⟨⟨Ht, Hv⟩, Hhl', Hlead', ?_, by omega, by omega, ?_⟩
        · rcases Hsv1 with h' | ⟨h', h''⟩
          · rw [h']; exact Hc1
          · rw [h']; word
        · rcases Hsv1 with h' | ⟨h', h''⟩
          · rw [h']; omega
          · left; rw [h']; word
    | some lo =>
      ihave ⟨Hrest, %G7⟩ := readyRest_snap _ _ _ _ _ _ _ _ _ _ _ $$ Hrest
      simp only at G7
      iunfold readyRest at Hrest
      icases Hrest with ⟨#HesO, Hmsl, Hmsok, -, #Hhs, #Hss, %Hbnd, Hsnap, -⟩
      ihave #Hhs := hsOptC_hsOpt _ _ $$ Hhs
      ihave #Hes := readyEnts_entsRO _ _ _ $$ HesO
      iunfold readySnap at Hsnap
      icases Hsnap with ⟨%Hl, Hss4, #HcL, #Hcert, ⟨%k, %old, %Hk, Hlog, Hend⟩, #Hgiven, #HclS, -, -⟩
      obtain ⟨Hdlv, Hptr, Hce0, Hpre, Hlt, Hdlen, Hpos, H61, -, Hli⟩ := Hl
      subst Hce0
      ihave ⟨Hss4, %Hsw⟩ := persistent_entails_left (ownSnapS_wf _ _ _) $$ Hss4
      wp_apply wp_fits rdv.Entries' es DFrac.discard $$ [$Hpkg $Hes] as %b ⟨-, %Hfit⟩
      cases b
      · run_exit
      have Hfit' := Hfit rfl
      simp only [NodeDriverState.afterReady]
      wp_pures
      -- `lead`, from the `SoftState`
      wp_join iprop(∃ lead' : Bool, lead_ptr ↦ lead' ∗ rd_ptr ↦ rdv ∗
          ⌜lead' = true → roleAfter role ss = StateLeader⌝) at next with [lead rd] as ⟨%lead', lead, rd, %Hlead'⟩
      · cases ss with
        | none =>
          iunfold softStateIs at Hss
          icases Hss with %Hn
          try wp_auto
          wp_if_destruct
          rotate_left
          · exfalso; exact Hif Hn
          wp_join_done
          iexists lead
          iframe
          ipureintro
          intro hl
          simp only [roleAfter, Option.map_none, Option.getD_none]; exact Hsi.1 hl
        | some x =>
          obtain ⟨ld, rs⟩ := x
          ihave %Hnn := softStateIs_ne_null _ _ $$ Hss
          iunfold softStateIs at Hss
          icases Hss with ⟨-, #Hld, #Hrs⟩
          try wp_auto
          wp_if_destruct
          · exfalso; exact Hnn Hif
          · try wp_auto
            wp_join_done
            iexists _
            iframe
            ipureintro
            intro hl
            simp only [roleAfter, Option.map_some, Option.getD_some]
            have := (by simpa using hl : rs = (W64 2))
            rw [this]; rfl
      have Hne : lo.snap.Metadata'.Index' ≠ W64 0 := by intro h; rw [h] at Hpos; simp at Hpos
      have Hslen : (strip lo.dlv).length = uint.nat lo.snap.Metadata'.Index' := by
        unfold strip; rw [List.length_map]; exact Hdlen
      -- the snapshot: a quarter for the reads, a quarter for `ApplySnapshot`
      icases ownSnapS_split lo.ptr (DFrac.own (Qp.half (Qp.half 1))) (DFrac.own (Qp.half (Qp.half 1)))
        lo.snap $$ [Hss4] with ⟨Hs1, Hs2⟩
      · rw [← dfrac_own_half_half]; iexact Hss4
      ihave Hs1 := ownSnapS_M _ _ _ $$ Hs1
      try wp_auto
      rw [← Hptr]
      wp_apply wp_IsEmptySnap lo.ptr _ (some lo.snap) $$ [$HrP Hs1] as %b2 ⟨%Hb2, Hs1⟩
      · unfold snapOpt; iexact Hs1
      unfold snapOpt at Hb2
      subst Hb2
      ihave Hs1 : ownSnapM lo.ptr (DFrac.own (Qp.half (Qp.half 1))) lo.snap $$ [Hs1]
      · unfold snapOpt; iexact Hs1
      simp only [Option.elim, decide_eq_false Hne]
      -- the snapshot's facts: valid, its data the state of the delivered log
      imod kd_snap_recv γ vs lo.snap (strip lo.dlv) Hpos H61 Hslen $$ HkC HcL Hcert
        with ⟨#Hsv, %mL, #HcaL, %HmL⟩
      obtain ⟨HcsL, HszL, HdatL⟩ := HmL
      have HdatL' := HdatL
      obtain ⟨kvs, ops, Hdat, Hwk, Hwo, Hkv, Hans⟩ := HdatL
      -- `decodeState(rd.Snapshot.GetData())`
      try wp_auto
      rw [← Hptr]
      wp_apply wp_GetData.1 lo.ptr _ lo.snap $$ [$Hpb $Hs1] as %ds ⟨Hds, Hs1back⟩
      rw [Hdat, ← encState_eq]
      ihave %Hdsl := ownSlice_len $$ Hds
      wp_apply wp_decodeState ds _ kvs ops Hwk Hwo $$ [$Hpkg $Hds] as %mK %mA2 ⟨Hds, %K', %A', HK', HA', %HKA⟩
      have Hel : ((encMap kvs).length : Int) < 2 ^ 63 ∧ ((encMap ops).length : Int) < 2 ^ 63 := by
        obtain ⟨h1, -⟩ := Hdsl
        have h2 : ((encState kvs ops).length : Int) < 2 ^ 63 := by rw [h1]; word
        simp only [encState, List.length_append] at h2
        omega
      have HKfit' := MapFits_of_lookup kvs K' HKA.1 Hel.1
      have HAfit' := MapFits_of_lookup ops A' HKA.2 Hel.2
      ihave Hs1 := Hs1back $$ Hds
      try wp_auto
      wp_apply wp_IsEmptyHardState rdv.HardState' h $$ [$HrP $Hhs]
      try wp_auto
      simp only [Bool.not_false]
      have Hc0' : uint.nat hd.Commit' ≤ uint.nat (phsNext hd h).Commit' := G4
      -- `prev := hs`; `hs = rd.HardState` if it changed: `run`'s hard state, below the driver's next
      wp_join iprop(∃ (hsp' : Loc) (hl' : HardStateM), hs_ptr ↦ hsp' ∗ hsOpt hsp' hl' ∗
          ⌜KdHsLe hl' (phsNext hd h)⌝ ∗ rd_ptr ↦ rdv) with [hs rd]
      · -- unchanged
        have Hpe := phsNext_empty hd h (by simpa using Hif)
        iexists hsp, hl
        iframe
        isplitr
        · iexact HhsO
        ipureintro; rw [Hpe]; exact Hhl
      · have Hpe := phsNext_ne hd h (by simpa using Hif)
        try wp_auto
        try wp_join_done
        iexists rdv.HardState', h
        iframe
        isplitr
        · iexact Hhs
        ipureintro; rw [Hpe]; exact ⟨rfl, rfl, Nat.le_refl _⟩
      iintro ⟨%hsp', %hl', hs, #HhsO', %Hhl', rd⟩
      wp_auto
      -- `write`: a snapshot's batch is always written
      try wp_auto
      -- `split := splitAllowed(hs, prev)`: the term and vote kept
      wp_apply wp_splitAllowed hsp' hsp hl' hl $$ [$Hpkg $HhsO' $HhsO] as %sb %Hsb
      have Hsplit : sb = true → (phsNext hd h).Term' = S.term ∧ (phsNext hd h).Vote' = S.vote := by
        intro hsb; rw [Hsb] at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb
        exact ⟨by rw [← Hhl'.1, hsb.1, Hhl.1, Htie.1], by rw [← Hhl'.2.1, hsb.2, Hhl.2.1, Htie.2]⟩
      try wp_auto
      -- `first`: at role leader, the messages sent before the write one time in two
      wp_join (Q := fun v => iprop(⌜∃ fb : Bool, v = #fb ∧ (fb = true → lead' = true)⌝ ∗
          lead_ptr ↦ lead' ∗ sync_ptr ↦ true)) at (if: _ then _ else _) with [lead sync]
        as ⟨%Hfv, lead, sync⟩
      · cases lead'
        all_goals try wp_auto
        all_goals first
          | (iframe; ipureintro; exact ⟨false, rfl, fun h' => by cases h'⟩)
          | (wp_apply wp_oneIn (W64 2) (by decide) $$ [$Hpkg] as %b -
             iframe; ipureintro; exact ⟨b, rfl, fun _ => rfl⟩)
      obtain ⟨fb, rfl, Hfb⟩ := Hfv
      try wp_auto
      -- sent first: at role leader (`readyLeaderMsgs`)
      wp_join iprop((⌜fb = true⌝ ∨ (rdv.Messages' ↦* List.map QMsg.loc ms ∗
            [∗list] q ∈ ms, iprop(msgOut γ.r.cluster q.loc (readyDq q.st) q.st ∗ msgCredits γ.r.cluster kdRaftN q.st))) ∗
          r_ptr ↦ r ∗ rd_ptr ↦ rdv ∗ send_ptr ↦ f) at next with [Hmsl Hmsok Hlm r rd send]
        as ⟨Hmq, r, rd, send⟩
      · cases fb
        · try wp_auto
          wp_join_done
          iframe
          iright
          iframe
        · have Hl := Hfb rfl
          have Hrole := Hlead' Hl
          iunfold readyLeaderMsgs at Hlm
          ihave #Hmsgs := Hlm $$ %Hrole
          try wp_auto
          wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
          try wp_auto
          wp_bind (App (Val #f) _)
          iunfold sendSpec at Hsend
          iapply Hsend $$ [Hmsl Hmsok]
          · iframe Hpkg Hmsl
            iapply kd_readyMsgs_sent $$ [$Hmsok $Hmsgs]
          iintro !> -
          try wp_auto
          wp_join_done
          iframe
          ileft; ipureintro; rfl
      -- `dmu`: the phase idle at the driver's durable state, the image's hard state below the driver's
      irename Hfz => HfzD
      wp_apply (lc := 2) sync.Mutex.wp_Lock _ _ $$ [$Hdmu] as ⟨Hlocked, HI⟩
      iunfold kdDmuInv at HI
      iNamed HI
      icases Hlive with ⟨%S1, %o, %pz, Hwr, %HMok, #Hcert0, %Hfbd, Hph⟩
      ihave ⟨Hclaim, Hph, %Hidle⟩ := kd_claim_idle γ id n ρ.ph.ph S S1 M pz $$ [Hclaim Hph]
      · iframe Hclaim Hph
      obtain ⟨rfl, HS1, HSM⟩ := Hidle
      subst S1
      icases Hcm with ⟨%c0, Hcm, %Hmc⟩
      ihave %Hcmeq := ghostVar_agree ρ.ph.cm _ _ _ _ $$ Hcm Hcmh
      rw [Hcmeq] at Hmc
      ihave #Hst' : st.[KStorage, go!"img"] ↦□ ip $$ []
      · iexact Himg
      -- the hard state changed (the snapshot past the old commit index, within the new one)
      have Hch : (!decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)) = true := by
        cases hE : decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)
        · rfl
        · exfalso
          have hE' := of_decide_eq_true hE
          have h72 := G7.2; rw [phsNext_empty hd h hE'] at h72; have h71 := G7.1; omega
      have Hph1 : phsNext hd h = h := phsNext_ne hd h (fun hE => by simp [hE] at Hch)
      generalize Hst0 : (NodeDriverState.mk (kdStorIface st) D hd none ρ.key S role) = st0
      generalize Hst0' : (NodeDriverState.mk (kdStorIface st) (strip lo.dlv) (phsNext hd h) (some (es, some lo)) ρ.key (readyDurable S (phsNext hd h) (some lo) es) (roleAfter role ss)) = st0'
      have Hd0 : st0.durable = S := by rw [← Hst0]
      have Hd0' : st0'.durable = readyDurable S (phsNext hd h) (some lo) es := by rw [← Hst0']
      have Hh0' : st0'.handling = some (es, some lo) := by rw [← Hst0']
      have Hhs0' : st0'.hardState = phsNext hd h := by rw [← Hst0']
      ihave Hwr : kdWriter ρ.ph.fl ((KdWst.at WritePt.init).S st0 st0') o $$ [Hwr]
      · simp only [KdWst.S, NodeDriverState.cutState_init, Hd0]; iexact Hwr
      ihave Hw : kdWstR γ id n st0 st0' ms (KdWst.at WritePt.init) $$ [Henter]
      · iunfold kdWstR; iexact Henter
      -- `saveReady`: the snapshot, the hard state and the entries applied, the images to write
      ihave #Hinit := isInitialized_access $$ HrP
      iunfold isInitialized at Hinit
      iNamed Hinit
      iunfold errorsNewVar at ErrSnapOODNew
      icases ErrSnapOODNew with ⟨%eood, #Heood, -⟩
      ihave Hlog := kdStorLog_to st ρ.ms ρ.γs _ _ _ $$ Hrec Hlog
      ihave Hend := kdStorEnd_to st ρ.ms ρ.γs _ $$ Hrec Hend
      have Htrip : {{ iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
            memStorAt ρ.ms ρ.γs (kdJ γ.r.cluster ρ.key) none
              iprop((kdJ γ.r.cluster ρ.key).B (uint.nat lo.snap.Metadata'.Index') ∗
                (kdJ γ.r.cluster ρ.key).SV lo.snap ∗
                (kdJ γ.r.cluster ρ.key).DL (uint.nat lo.snap.Metadata'.Index')) ∗
            memLog ρ.γs k (DFrac.own 1) old ∗ memEnd ρ.γs (k + old.length) ∗
            snapArg lo.ptr (DFrac.own (Qp.half (Qp.half 1))) lo.snap ∗ memSnapLb ρ.γs 0 ∗
            globalAddr ErrSnapOutOfDate ↦□
              (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #eood)) }}
          (App (Val (ρ.ms @!! go.GoType.PointerType MemoryStorage.ty @!! go!"ApplySnapshot")) (Val #lo.ptr))
          {{ RET #interface.nil; ownSnapM lo.ptr (DFrac.own (Qp.half (Qp.half 1))) lo.snap ∗
            (memCompacted ρ.γs (uint.nat lo.snap.Metadata'.Index') ∗
              memLog ρ.γs (uint.nat lo.snap.Metadata'.Index') DFrac.discard [memDummy lo.snap] ∗
              memEnd ρ.γs (uint.nat lo.snap.Metadata'.Index' + 1)) }} := by
        iintro %Φ HP HΦ
        iapply wp_ApplySnapshot.1 ρ.ms ρ.γs (kdJ γ.r.cluster ρ.key) none k old lo.ptr _ lo.snap _ Hk
          (by word) $$ HP
        inext
        iintro ⟨Hs, Hc, Hd, He, -, -⟩
        iapply HΦ
        iframe
      -- the entries after the snapshot, on the `MemoryStorage` and the image
      have h1 : ∀ (j : Nat) (e : EntryM), es[j]? = some e →
          uint.nat e.Index' = (uint.nat lo.snap.Metadata'.Index' + 1) + j := by
        intro j e hj
        have := Hli j e hj
        simp only [snapId] at this
        word
      have h2 : uint.nat lo.snap.Metadata'.Index' + 1 + es.length ≤ 2 ^ 61 := by
        cases hes : es with
        | nil => simp only [List.length_nil, Nat.add_zero]; word
        | cons e0 rest =>
          have Hf := Hfit' e0 (by rw [hes]; rfl)
          have He0 := h1 0 e0 (by rw [hes]; rfl)
          rw [hes] at Hf
          simp only [List.length_cons] at Hf ⊢
          word
      ihave #HmsInv' := HmsInv
      iunfold memStorInvP at HmsInv'
      icases HmsInv' with ⟨#Hlock, -, -⟩
      ihave #HrecZ := Hrec
      iunfold kdStorRec at HrecZ
      icases HrecZ with ⟨-, -, %HszR⟩
      have HmaS : {{ iprop(((isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ memStorLock ρ.ms ρ.γs) ∗
              memCompacted (GF := GF) ρ.γs (uint.nat lo.snap.Metadata'.Index') ∗
              memLog ρ.γs (uint.nat lo.snap.Metadata'.Index') DFrac.discard [memDummy lo.snap] ∗
              memEnd ρ.γs (uint.nat lo.snap.Metadata'.Index' + 1)) ∗ entsPts rdv.Entries' DFrac.discard es) }}
          (App (Val (ρ.ms @!! go.GoType.PointerType MemoryStorage.ty @!! go!"Append")) (Val #rdv.Entries'))
          {{ RET #interface.nil; entsPts rdv.Entries' DFrac.discard es ∗
            (memCompacted ρ.γs (uint.nat lo.snap.Metadata'.Index') ∗
              memLog ρ.γs (uint.nat lo.snap.Metadata'.Index') DFrac.discard [memDummy lo.snap] ∗
              memLog ρ.γs (uint.nat lo.snap.Metadata'.Index' + 1) (DFrac.own 1) es ∗
              memEnd ρ.γs (uint.nat lo.snap.Metadata'.Index' + 1 + es.length)) }} := by
        iintro %Φ ⟨⟨⟨#HrP, #Hlock⟩, #Hc, #Hd, He⟩, Hes0⟩ HΦ
        ihave ⟨Hrange, Hkeep⟩ := snapAppend_pre ρ.γs (uint.nat lo.snap.Metadata'.Index' + 1) es $$ He
        ihave Hes0 : entsPtsZ ρ.γs.sz rdv.Entries' DFrac.discard es $$ [Hes0]
        · rw [HszR]; iapply entsPts_entsPtsZ $$ Hes0
        iapply wp_Append ρ.ms ρ.γs (uint.nat lo.snap.Metadata'.Index' + 1) [] es rdv.Entries' DFrac.discard
          h1 h2 $$ [Hrange Hes0]
        · iframe HrP Hlock Hrange Hes0
        inext
        iintro ⟨Hes0, Hm⟩
        ihave ⟨Hb, HendB⟩ := snapAppend_post ρ.γs _ es $$ [Hm Hkeep]
        · iframe Hm Hkeep
        iapply HΦ
        iframe Hc Hd Hb HendB
        iapply entsPtsZ_entsPts $$ Hes0
      have HtripS : {{ iprop((isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
            memStorAt ρ.ms ρ.γs (kdJ γ.r.cluster ρ.key) none
              iprop((kdJ γ.r.cluster ρ.key).B (uint.nat lo.snap.Metadata'.Index') ∗
                (kdJ γ.r.cluster ρ.key).SV lo.snap ∗
                (kdJ γ.r.cluster ρ.key).DL (uint.nat lo.snap.Metadata'.Index')) ∗
            memLog ρ.γs k (DFrac.own 1) old ∗ memEnd ρ.γs (k + old.length) ∗
            snapArg lo.ptr (DFrac.own (Qp.half (Qp.half 1))) lo.snap ∗ memSnapLb ρ.γs 0 ∗
            globalAddr ErrSnapOutOfDate ↦□
              (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #eood)) ∗
            memStorLock ρ.ms ρ.γs) }}
          (App (Val (ρ.ms @!! go.GoType.PointerType MemoryStorage.ty @!! go!"ApplySnapshot")) (Val #lo.ptr))
          {{ RET #interface.nil; ownSnapM lo.ptr (DFrac.own (Qp.half (Qp.half 1))) lo.snap ∗
            ((isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ memStorLock ρ.ms ρ.γs) ∗
              memCompacted ρ.γs (uint.nat lo.snap.Metadata'.Index') ∗
              memLog ρ.γs (uint.nat lo.snap.Metadata'.Index') DFrac.discard [memDummy lo.snap] ∗
              memEnd ρ.γs (uint.nat lo.snap.Metadata'.Index' + 1)) }} := by
        iintro %Φ ⟨⟨#HrP', HP⟩, #Hl⟩ HΦ
        iapply Htrip $$ [HP]
        · iframe HrP' HP
        inext
        iintro ⟨Hs, HR⟩
        iapply HΦ
        iframe Hs HR HrP' Hl
      have hb : uint.nat M.prev + 1 + M.ents.length + es.length < 2 ^ 63 := by
        obtain ⟨-, Hp61, Hlen, -⟩ := HMok; word
      try wp_auto
      rw [← Hptr]
      wp_apply wp_saveReady st ρ.ms ρ.γs ip M M.hs true lo.ptr (DFrac.own (Qp.half (Qp.half 1))) lo.snap
          (!decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)) rdv.HardState' h rdv.Entries'
          (uint.nat lo.snap.Metadata'.Index' + 1) es true sb sts _ _ _ _
          (fun _ => img_snap_fresh M hd lo.snap HMok Hmc G7.1) h1
          (fun _ => by simp [snapImg, imgApplySnapshot]) (fun _ _ => rfl) hb (fun _ => by omega)
          (fun _ => HtripS) (by simp only [↓reduceIte]; exact HmaS)
        $$ [$Hpkg $Hrec $Hst' $Himage $Hmeta $Hhs $Hes $Hstats $Heood Hlog Hend Hs2]
        as %imgs ⟨%bl, %Is, Hil, Hbig, %HRI, Himage, Hmeta, -, HR2⟩
      · iframe Hlog Hend HsnLb Hlock HrP
        isplitl []
        · iapply memStorAt_none_intro $$ HmsInv
          simp only [kdJ]
          iframe Hgiven Hsv HclS
          ipureintro; intro h; exact absurd h Hnsn
        unfold snapArg
        iright; iexact Hs2
      simp only [↓reduceIte] at HRI ⊢
      icases HR2 with ⟨Hs2, #HcpS, #Hdum, Hb, HendB⟩
      -- the images: what each holds (`plan_snap`), their snapshot the `Ready`'s
      have HsA : saveAfter M (some lo.snap) (!decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)) h
          (uint.nat lo.snap.Metadata'.Index' + 1) es =
          imgAppend (imgSetHardState (imgApplySnapshot M lo.snap) h) (uint.nat lo.snap.Metadata'.Index' + 1) es := by
        unfold saveAfter snapImg; rw [Hch]; rfl
      have HMc := Hmc
      obtain ⟨⟨HmT, HmV, HmC⟩, HmP, HmR⟩ := HMc
      have G71 := G7.1
      have G72 := G7.2
      rw [Hph1] at G72 G8 G4
      have HA := img_next_snap_ok M S h h.Term' h.Vote' h.Commit' lo.snap es Hsw Hpos H61 h1 G20 h2
        ⟨rfl, rfl⟩ (Nat.le_refl _) G72 (by simpa [readyDurable] using G8)
      rw [← HsA] at HA
      obtain ⟨AI, HAd⟩ : ∃ AI, saveAfter M (some lo.snap)
          (!decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)) h
          (uint.nat lo.snap.Metadata'.Index' + 1) es = AI := ⟨_, rfl⟩
      rw [HAd] at HA HsA ⊢
      have HAok : KdFileOk AI ∧ StorageHolds st0'.durable (kdContents (some AI)) := by
        rw [Hd0', Hph1]; simpa [readyDurable] using HA
      have HAprev : AI.prev = lo.snap.Metadata'.Index' := by rw [HsA, imgAppend_prev]; rfl
      have HAsnap : AI.snap = lo.snap := by rw [HsA, imgAppend_snap]; rfl
      have HAhs : AI.hs = h := by rw [HsA, imgAppend_hs]; rfl
      have Hplan : PlanFrom st0 st0' (KdWst.at WritePt.init) Is := by
        refine plan_snap st0 st0' M lo.snap _ h _ es sb Is HRI (by rw [HAd]; exact HAok) ?_
        intro hsb cs Hcs
        have Htv := Hsplit hsb
        rw [Hph1] at Htv
        rw [HAd]
        refine split_plan_snap st0 st0' M AI _ lo es cs Hh0' (by rw [Hhs0', Hd0, Hph1]; exact Htv)
          (by rw [Hd0]; exact HSM) Hsw Hpos H61 h1 G20 h2 (by omega) Hcs HAok ?_
        intro _
        have H3 := img_next_snap_ok M S M.hs h.Term' h.Vote' h.Commit' lo.snap es Hsw Hpos H61 h1 G20 h2
          ⟨by rw [Htv.1]; exact HSM.2.2.2.1, by rw [Htv.2]; exact HSM.2.2.2.2.1⟩ (by omega) G72
          (by simpa [readyDurable] using G8)
        rw [show imgSetHardState (imgApplySnapshot M lo.snap) M.hs = imgApplySnapshot M lo.snap from rfl] at H3
        have Hi3 : imgSetHardState AI M.hs =
            imgAppend (imgApplySnapshot M lo.snap) (uint.nat lo.snap.Metadata'.Index' + 1) es := by
          rw [HsA, imgSetHardState_imgAppend]; rfl
        rw [Hi3, Hd0', Hph1]
        simpa [readyDurable] using H3
      have Hsnaps := readyImgs_snap M (some lo.snap) _ h _ es true sb Is HRI
      have HMA : uint.nat M.hs.Commit' ≤ uint.nat AI.hs.Commit' := by rw [HAhs]; omega
      ihave #HcertA : kdSnapCert γ lo.snap $$ []
      · unfold kdSnapCert
        iright
        iframe Hsv
        iexists strip lo.dlv, mL
        iframe HcL HcaL
        ipureintro; exact ⟨Hslen, HdatL', HcsL, HszL⟩
      ihave %Hbl := BigSepL2.bigSepL2_length $$ Hbig
      ihave %Hill := ownSlice_len $$ Hil
      icases Hcpm with ⟨%qc, Hcpm⟩
      ihave #Hdur : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable
        $$ []
      · iPkgInit
      have Hsc := img_snap_le_c M hd HMok Hmc
      -- the writes, in order: each moves the batch as the plan says
      ihave IH : iprop(∃ (j : w64) (w : KdWst) (o' : Option StorFile) (bv : GoSlice),
          "i" ∷ i_ptr ↦ j ∗ "b" ∷ b_ptr ↦ bv ∗ "Hil" ∷ imgs ↦* bl ∗
          "Hbig" ∷ ([∗list] b;I ∈ bl.drop (sint.nat j);Is.drop (sint.nat j), b ↦* encStor I) ∗
          "Hw" ∷ kdWstR γ id n st0 st0' ms w ∗ "Hwr" ∷ kdWriter ρ.ph.fl (w.S st0 st0') o' ∗
          "Hrun" ∷ nodeRunning n γ.r.cluster kdRaftN (1 : Qp).half ∗
          "Hdh" ∷ DurFs.durHandle ρ.ph.fl.γd ρ.ph.fl.df ρ.ph.fl.fR ∗
          "Hcpm" ∷ Fs.osCallPerm (Fs.callKey ρ.ph.fl.fR ρ.ph.fl.df.d) qc ∗ "r" ∷ r_ptr ↦ r ∗
          "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.nat j ≤ Is.length ∧ PlanFrom st0 st0' w (Is.drop (sint.nat j)) ∧
            ∀ f, o' = some f → StorWf f ∧ uint.nat f.hs.Commit' ≤ uint.nat AI.hs.Commit' ∧
              uint.nat f.prev ≤ uint.nat AI.prev ∧
              uint.nat f.snap.Metadata'.Index' ≤ uint.nat AI.snap.Metadata'.Index'⌝)
        $$ [i b Hil Hbig Hw Hwr Hrun Hdh Hcpm r]
      · iexists W64 0, KdWst.at WritePt.init, o, _
        rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.drop_zero]
        iframe
        ipureintro
        refine ⟨by decide, by simp, Hplan, ?_⟩
        intro f hf
        obtain ⟨h0, h1', h2', h3'⟩ := Hfbd f hf
        exact ⟨h0, by omega, by rw [HAprev]; omega, by rw [HAsnap]; omega⟩
      wp_for IH
      wp_if_destruct
      · -- a write
        have Hjl : sint.nat j < Is.length := by rw [← Hbl, Hill.1]; word
        obtain ⟨I, HI⟩ : ∃ I, Is[sint.nat j]? = some I := ⟨_, List.getElem?_eq_getElem Hjl⟩
        obtain ⟨bI, HbI⟩ : ∃ bI, bl[sint.nat j]? = some bI := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have Hdi : Is.drop (sint.nat j) = I :: Is.drop (sint.nat j + 1) := by
          rw [List.drop_eq_getElem_cons Hjl]; congr; exact (List.getElem?_eq_some_iff.1 HI).2
        have Hdb : bl.drop (sint.nat j) = bI :: bl.drop (sint.nat j + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]; congr; exact (List.getElem?_eq_some_iff.1 HbI).2
        obtain ⟨Hj0, Hjle, Hpl, Hfo⟩ := Hj
        rw [Hdi] at Hpl
        obtain ⟨HIok, mv, w', Hstep, HIS, Hpl'⟩ := Hpl
        rw [Hdi, Hdb]
        icases Hbig with ⟨HbI, Hbig⟩
        try wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z imgs.len from ⟨Hj0, by omega⟩)]
        wp_apply wp_load_slice_index imgs (sint.Z j) bl (DFrac.own 1) bI Hj0 $$ [Hil] as Hil
        · iframe Hil; ipureintro; rw [show (sint.Z j).toNat = sint.nat j by word]; exact HbI
        try wp_auto
        ihave %HbIl := ownSlice_len $$ HbI
        wp_apply (lc := 3) wp_bytes_to_string bI (encStor I) (DFrac.own 1) $$ [$HbI] as -
        try wp_auto
        have Hdl : (encStor I).length < 2 ^ 63 := by have := HbIl.1; word
        rw [← Hdf.2]
        have HsnI : I.snap = lo.snap := Hsnaps I (List.mem_of_getElem? HI)
        wp_apply wp_kd_write wp_Write γ id n ρ.ph st0 st0' ms w w' mv (1 : Qp).half qc I o' Hstep HIok HIS
            Hdf.1 Hdl $$ Hdur Hos HosS Hdi Hdh Hcpm HfInv Harm Hwr Hlc1 Hlc2 Hlc3 Hrun [] Hw
        · rw [HsnI]; iexact HcertA
        iintro Hdh Hcpm Hwr Hrun Hw
        try wp_auto
        wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
        try wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, w', some I, bI
        have Hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
        rw [Hj1]
        iframe
        ipureintro
        refine ⟨by word, by omega, Hpl', ?_⟩
        intro f hf
        cases hf
        obtain ⟨HIp, HIh⟩ := readyImgs_shape M (some lo.snap) _ h _ es true sb Is HRI I (List.mem_of_getElem? HI)
        rw [HAd] at HIh
        refine ⟨HIok.1, ?_, by rw [HIp, HAprev]; exact Nat.le_refl _, by rw [HsnI, HAsnap]; exact Nat.le_refl _⟩
        rcases HIh with h' | h'
        · rw [h']; exact HMA
        · rw [h']; exact Nat.le_refl _
      -- the writes done: the batch entered
      obtain ⟨Hj0, Hjle, Hpl, Hfo⟩ := Hj
      have Hjn : sint.nat j = Is.length := by rw [← Hbl, Hill.1]; word
      rw [Hjn, List.drop_length] at Hpl
      have Hwd : w = KdWst.done := Hpl
      subst Hwd
      iunfold kdWstR at Hw
      try wp_auto
      -- `dmu` closed: the image after the `Ready`, the file written, the phase idle
      have Hfzi : fz ≤ uint.nat lo.snap.Metadata'.Index' := by rcases Hfzc with h' | h' <;> omega
      have HAc : KdImgC AI (phsNext hd h) := by
        rw [Hph1]
        refine ⟨⟨by rw [HAhs], by rw [HAhs], by rw [HAhs]; exact Nat.le_refl _⟩, by rw [HAprev]; exact G72, ?_⟩
        rw [HAprev, HAhs]; omega
      imod ghostVar_update_halves ((none : Option GName), st0'.durable) ρ.ph.ph _ _ $$ Hph Hclaim
        with ⟨Hph, Hclaim⟩
      ihave Hcm : ghostVar ρ.ph.cm (1 : Qp).half hd $$ [Hcm]
      · rw [← Hcmeq]; iexact Hcm
      imod ghostVar_update_halves (phsNext hd h) ρ.ph.cm _ _ $$ Hcm Hcmh with ⟨Hcm, Hcmh⟩
      imod mono_nat_own_update (uint.nat lo.snap.Metadata'.Index') Hfzi $$ Hic with ⟨Hic, #Hicl'⟩
      imod mono_nat_own_update (uint.nat lo.snap.Metadata'.Index') (by omega) $$ His with ⟨His, -⟩
      ihave Hmeta : memStorMeta ρ.ms ρ.γs AI.hs $$ [Hmeta]
      · rw [HAhs]; rw [Hch] at *; simp only [↓reduceIte]; iexact Hmeta
      ihave #Hfz3' : memLog ρ.γs (uint.nat AI.prev + 1) DFrac.discard
          (AI.ents.take (uint.nat lo.snap.Metadata'.Index' - uint.nat AI.prev)) $$ []
      · rw [HAprev, Nat.sub_self, List.take_zero]; iapply memLog_nil
      ihave His : monoNatAuthOwn ρ.ph.is 1 (uint.nat AI.snap.Metadata'.Index') $$ [His]
      · rw [HAsnap]; iexact His
      ihave #HcertAI : kdSnapCert γ AI.snap $$ []
      · rw [HAsnap]; iexact HcertA
      ihave Hwr : kdWriter ρ.ph.fl st0'.durable o' $$ [Hwr]
      · simp only [KdWst.S]; iexact Hwr
      wp_apply sync.Mutex.wp_Unlock _ _ $$ [$Hdmu $Hlocked Himage Hmeta Hic His Hcm Hdh Hcpm Hwr Hph]
      · inext
        iunfold kdDmuInv
        iexists ip, AI, uint.nat lo.snap.Metadata'.Index'
        iframe Himg Himage Hmeta Hic Hfz3' His Hdh
        isplitr
        · ipureintro; left; rw [HAhs]; exact G72
        isplitl [Hcm]
        · iexists phsNext hd h; iframe Hcm; ipureintro; exact HAc
        isplitl [Hcpm]
        · iexists qc; iexact Hcpm
        iexists st0'.durable, o', KdPhase.idle
        iframe Hwr HcertAI
        isplitr
        · ipureintro; exact HAok.1
        isplitr
        · ipureintro; exact Hfo
        simp only [kdPhaseInv]
        iframe Hph
        ipureintro; exact HAok.2
      try wp_auto
      subst Hst0 Hst0'
      iunfold kdBatchRes at Hw
      icases Hw with ⟨Hdrv, #Hmsgs⟩
      -- `r.install(rd.Snapshot.GetMetadata(), kv, ops)`
      have Hkv' : ∀ k, (K' !! k).getD [] = raft_kvreconf.kvFold (raft_kvreconf.logHist (strip lo.dlv)) k := by
        intro k; rw [HKA.1 k]; exact Hkv k
      have Hans' : raft_kvreconf.AppliedOk A' (raft_kvreconf.logHist (strip lo.dlv)) := by
        unfold raft_kvreconf.AppliedOk
        have : (fun d => A' !! d) = (fun o => List.lookup o ops) := funext HKA.2
        rw [this]; exact Hans
      try wp_auto
      rw [← Hptr]
      wp_apply wp_GetMetadata.1 lo.ptr _ lo.snap $$ [$Hpb $Hs1] as %pm ⟨Hpm, Hs1back⟩
      wp_apply wp_install γ vs dir id r n st sts sq ρ.ms ρ.γs ρ.ph ap _ csp m mA A pm _ lo.snap.Metadata'
          mK mA2 K' A' (strip lo.dlv) mL Hslen (by rw [Hslen]; word) Hkv' Hans' HKfit' HAfit' HcsL HszL
        $$ [$Hrep $Hown $Hpm $HK' $HA' $HcL $HcaL] as ⟨Hpm, %csp2, Hown⟩
      ihave Hs1 := Hs1back $$ Hpm
      -- `snapIndex = rd.Snapshot.GetMetadata().GetIndex()`, `rafted = snapIndex`
      try wp_auto
      rw [← Hptr]
      wp_apply wp_GetMetadata.1 lo.ptr _ lo.snap $$ [$Hpb $Hs1] as %pm2 ⟨Hpm2, Hs1back⟩
      wp_apply wp_MdGetIndex pm2 _ _ $$ [$Hpb $Hpm2] as Hpm2
      ihave Hs1 := Hs1back $$ Hpm2
      try wp_auto
      -- sent after the write
      wp_join iprop(r_ptr ↦ r ∗ rd_ptr ↦ rdv ∗ send_ptr ↦ f) at next with [Hmq r rd send]
        as ⟨r, rd, send⟩
      · cases fb
        · icases Hmq with (%h' | ⟨Hmsl, Hmsok⟩)
          · cases h'
          try wp_auto
          wp_bind (App (Val #f) _)
          iunfold sendSpec at Hsend
          iapply Hsend $$ [Hmsl Hmsok]
          · iframe Hpkg Hmsl
            iapply kd_readyMsgs_sent $$ [$Hmsok $Hmsgs]
          iintro !> -
          try wp_auto
          wp_join_done
        · try wp_auto
          wp_join_done
      -- the read states, noted
      icases Hrs with ⟨%rsts, #Hsts, #Hstsok⟩
      ihave Hvs := kd_readStatesPts_rsOk γ.r.cluster rdv.ReadStates' rsts $$ [Hsts Hstsok]
      · iframe Hsts Hstsok
      icases Hvs with ⟨%vls, #Hvls, #Hvlsok⟩
      try wp_auto
      wp_apply wp_slice_append $$ [$Hpv $Hpcap $Hvls] as %pv' ⟨Hpv, Hpcap, -⟩
      ihave #Hps' : iprop([∗list] v ∈ ps ++ vls, rsOk γ.r.cluster v) $$ []
      · iapply (BigSepL.bigSepL_append (Φ := fun _ v => rsOk (GF := GF) γ.r.cluster v)).2
        iframe Hps Hvlsok
      iclear Hps
      -- no committed entries
      iunfold committedEntriesAt at Hce
      icases entsPts_elim _ _ _ $$ Hce with ⟨%cls, #Hcel, #Hceb⟩
      ihave %Hcelen := ownSlice_len $$ Hcel
      ihave %Hcebl := entsBig_length $$ Hceb
      rw [raft_kvreconf.kvr_toEntries_length] at Hcebl
      try wp_auto
      ihave IH : iprop(∃ ev : Loc, "i" ∷ i_ptr ↦ W64 0 ∗ "e" ∷ e_ptr ↦ ev) $$ [i e]
      · iexists _; iframe
      wp_for IH
      wp_if_destruct
      · exfalso
        simp only [List.length_nil] at Hcebl
        have := Hcelen.1; word
      have Hidxeq : lo.snap.Metadata'.Index' = W64 ((strip lo.dlv).length : Int) := by rw [Hslen]; word
      ihave Hown : repOwn γ r (strip lo.dlv) (W64 (strip lo.dlv).length) csp2 mL mA2 A' $$ [Hown]
      · rw [← Hidxeq]; iexact Hown
      wp_apply wp_answer γ vs dir id r n st sts sq ρ.ms ρ.γs ρ.ph (strip lo.dlv) _ csp2 mL mA2 A' pv'
          (ps ++ vls) (DFrac.own 1) (by rw [Hslen]; word) $$ [$Hrep $Hown $Hpv $Hps']
        as %rest ⟨Hown, %ps', Hrest, Hcap2, #Hps2⟩
      -- `r.node.Advance()`: the node's configuration at the snapshot's
      ihave #HkC' := HkC
      iunfold kdCluster at HkC'
      icases HkC' with ⟨#Hic, -⟩
      ihave ⟨%v, Hcfg⟩ : iprop(∃ v : ConfigView, nodeConfig n γ.r.cluster kdRaftN v) $$ [Hview]
      · icases Hview with (⟨-, Hv⟩ | ⟨-, Hc, -⟩)
        · iunfold appNode at Hv
          icases Hv with ⟨%v, Hc, -, -, -⟩
          iexists v; iexact Hc
        · iexists _; iexact Hc
      ihave Hs := ownSnapM_combine lo.ptr _ _ lo.snap $$ [Hs1 Hs2]
      · iframe Hs1 Hs2
      ihave Hs : ownSnapM lo.ptr (DFrac.own (Qp.half 1)) lo.snap $$ [Hs]
      · rw [dfrac_own_half_half (Qp.half 1)]; iexact Hs
      ihave Hrcpt := kd_snapReceipt st ρ.ms ρ.γs lo es $$ Hrec Hs HcpS Hdum Hb HendB
      wp_apply wp_Advance n γ.r.cluster kdRaftN id _ es (some lo) v rfl
          (fun l' h => by cases h; exact Hdlen)
        $$ [$HrP $Hic $HisNode $Hdrv Hrcpt $Hcfg] as Hadv
      · simp only [advReceipt]
        iframe Hrcpt Hcert
      icases Hadv with (⟨Hdrv, #Hal', %m2, Hcfg, #Hca2, %Hcs2⟩ | ⟨#Hstop, -⟩)
      rotate_left
      · iexfalso
        iapply nodeRunning_stopped n γ.r.cluster kdRaftN _ $$ [$Hrun $Hstop]
      ihave #HcaL' : confAt γ.r.cluster (uint.nat lo.snap.Metadata'.Index') mL $$ []
      · rw [← Hslen]; iexact HcaL
      ihave %Hm := confAt_agree γ.r.cluster _ m2 mL $$ [$Hca2 $HcaL']
      subst Hm
      ihave ⟨Hdrv, #Hdl⟩ := nodeDriver_deliveredLogLb _ _ _ _ $$ Hdrv
      icases nodeDriver_nodeCommitLb _ _ _ _ $$ Hdrv with ⟨Hdrv, #HclD⟩
      ihave Hview := appNode_snap γ n (strip lo.dlv) _ m2 Hslen $$ [$Hcfg $Hdl]
      ihave #Hfz2 := kd_frozenTo_snap (GF := GF) ρ.γs (strip lo.dlv) _ Hslen
      ihave #HfzM := Hfz2
      iunfold raft_kvreconf.frozenTo at HfzM
      -- `snapIndex = r.request(snapIndex, oneIn(4), bound)`, `bound` raft's applied index or `0`
      try wp_auto
      wp_apply wp_oneIn (W64 4) (by decide) $$ [$Hpkg] as %b1 -
      wp_join iprop(∃ bnd : w64, bound_ptr ↦ bnd ∗ rafted_ptr ↦ lo.snap.Metadata'.Index' ∗
          ⌜bnd = W64 0 ∨ bnd = lo.snap.Metadata'.Index'⌝)
        at next with [bound rafted] as ⟨%bnd, bound, rafted, %Hbnd'⟩
      · wp_if_destruct
        · try wp_auto
          wp_join_done
          iexists _; iframe; ipureintro; first | (left; rfl) | (right; rfl)
        · wp_join_done
          iexists _; iframe; ipureintro; first | (left; rfl) | (right; rfl)
      try wp_auto
      wp_apply wp_oneIn (W64 4) (by decide) $$ [$Hpkg] as %b2 -
      have Hble : uint.nat bnd ≤ (strip lo.dlv).length := by
        rcases Hbnd' with h' | h'
        · rw [h']; simp
        · rw [h', Hslen]; exact Nat.le_refl _
      ihave Hicp : iprop(⌜(strip lo.dlv).length ≤ uint.nat lo.snap.Metadata'.Index'⌝ ∨
          monoNatLbOwn ρ.ph.ic (strip lo.dlv).length) $$ []
      · ileft; ipureintro; omega
      ihave Hbndp : iprop(⌜bnd = W64 0⌝ ∨ nodeAppliedLb γ.r.cluster ρ.key (uint.nat bnd)) $$ []
      · rcases Hbnd' with h' | h'
        · ileft; ipureintro; exact h'
        · iright; rw [h', ← Hslen]; iexact Hal'
      wp_apply wp_request γ vs dir id r n st sts sq ρ (strip lo.dlv) csp2 m2 mA2 A' (strip lo.dlv)
          (uint.nat lo.snap.Metadata'.Index') lo.snap.Metadata'.Index' bnd b2 (fun _ => List.prefix_refl _)
          (Nat.le_refl _) Hble
        $$ [$Hrr $Hown $HcpS $HfzM $Hdl $HclD Hicp Hbndp] as %ret ⟨Hown, %Hsv1⟩
      · iframe Hicp Hbndp
      have Hc2 : uint.nat lo.snap.Metadata'.Index' ≤ uint.nat ret := by
        rcases Hsv1 with h' | ⟨h', h''⟩
        · rw [h']; exact Nat.le_refl _
        · rw [h']; have : uint.nat (W64 ((strip lo.dlv).length : Int)) = (strip lo.dlv).length := by
            rw [Hslen]; word
          omega
      -- the loop's invariant, at the snapshot's log
      ihave #Hicl2 : monoNatLbOwn ρ.ph.ic (strip lo.dlv).length $$ []
      · rw [Hslen]; iexact Hicl'
      ihave Hview2 : iprop((⌜(strip lo.dlv).length = (strip lo.dlv).length⌝ ∗
          appNode γ n (strip lo.dlv) (strip lo.dlv).length m2) ∨
          (⌜(strip lo.dlv).length < (strip lo.dlv).length⌝ ∗
            nodeConfig n γ.r.cluster kdRaftN ⟨(strip lo.dlv).length, m2⟩ ∗
            deliveredLogLb n γ.r.cluster kdRaftN (strip lo.dlv))) $$ [Hview]
      · ileft; iframe Hview; ipureintro; rfl
      wp_for_post
      iframe
      unfold runInv
      iexists strip lo.dlv, phsNext hd h, readyDurable S (phsNext hd h) (some lo) es, roleAfter role ss,
        strip lo.dlv, csp2, mA2, m2, A', ret, lo.snap.Metadata'.Index', uint.nat lo.snap.Metadata'.Index',
        rest, ps', lead', hsp', hl'
      iframe
      iframe HcpS Hfz2 HhsO' Hps2 Hicl2
      ipureintro
      obtain ⟨Ht, Hv, -⟩ := readyDurable_tv S (phsNext hd h) (some lo) es
      exact ⟨⟨Ht, Hv⟩, Hhl', Hlead', Hc2, by omega, by omega, Or.inr (Nat.le_refl _)⟩
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `stopc` closed
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ρ.stopc, ρ.sc
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan $$ HstopB
    iapply broadcast_chan_receive _ _ _ _ _ $$ HstopB
    iintro ⟨-, -⟩
    run_exit
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end kvraft
end EtcdGrove
end Perennial

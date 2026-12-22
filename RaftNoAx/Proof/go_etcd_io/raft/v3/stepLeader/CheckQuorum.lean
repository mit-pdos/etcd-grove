-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/stepLeader/CheckQuorum.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`stepLeader`'s `MsgCheckQuorum` arm (2026-10-17, `CheckQuorum` on; Lean-first, no Rocq
counterpart):

    case pb.MsgCheckQuorum:
      if !r.trk.QuorumActive() {
        r.logger.Warningf("%x stepped down to follower since quorum is not active", r.id)
        r.becomeFollower(r.Term, None)
      }
      r.trk.Visit(func(id uint64, pr *tracker.Progress) {
        if id != r.id {
          pr.RecentActive = false
        }
      })
      return nil

`QuorumActive`'s answer is not tied to the abstract state, so both arms are covered: the leader
stays, or steps down at its term (the model's `Step.stepDown`). The `Visit` closure writes
`RecentActive` only (`Progress.active`, I-R, since 2026-12-13): the closure's invariant is that the
`Progress` values are the state's with some flags cleared (`PrvalsClr`).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.stepLeader.Rest
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.ProgressTracker__QuorumActive
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.ProgressTracker__Visit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__becomeFollower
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

variable (c : CfgM)

set_option maxHeartbeats 1600000 in
/-- **`MsgCheckQuorum`** -/
theorem stepLeader.wp_proofCheckQuorum
    (wp_QuorumActive : tracker.ProgressTracker.QuorumActive.spec (GF := GF) (hG := hG))
    (wp_Visit : tracker.ProgressTracker.Visit.spec (GF := GF) (hG := hG))
    (wp_becomeFollower : raft.becomeFollower.spec (GF := GF) (hG := hG))
    (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM) (ents : List EntryM)
    (ctx : List w8) (sn : Option SnapshotM) (rs : List Loc) (dq dqe : DFrac) (cap : Bool)
    (Hty : m.Type' = MsgCheckQuorum)
    (G G' : IProp GF) :
    -- (Q8 stage 1, slice 8; until then the premise `s.gh.tr = none`) the step-down's gate
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgPtsC ml dq dqe cap ⟨m, ents, sn, ctx, rs⟩ ∗
        "HG" ∷ G ∗
        "Hgate" ∷ (G -∗ HookGate s.gh.tr r (NodeEvOf (W64 2) id (becomeFollower s s.term (W64 0)) c) G') }}
      (App (App (Val #(functions stepLeader [])) (Val #r)) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        ownRaftPhysCV c c.voters r id s' ∗ ⌜err = interface.nil⌝ ∗
        ⌜LeaderNonpropResultC c id s m ents ctx s'⌝ ∗
        -- `G` if the quorum is active (the state is `s` but for cleared `active` flags, I-R), `G'`
        -- after the step-down
        ((⌜∃ pvs, PrvalsClr s.prvals pvs ∧ s' = { s with prvals := pvs }⌝ ∗ G) ∨ (⌜∃ pvs : GMap w64 Progress,
            s' = { becomeFollower s s.term (W64 0) with prvals := pvs }⌝ ∗ G')) }} := by
  wp_start as ⟨Hphys, Hm, HG, Hgate⟩
  wp_auto
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  simp only [Hty, MsgCheckQuorum]
  wp_auto
  -- `r.trk.QuorumActive()`
  icases ownRaftPhysC_tracker_same c r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
  wp_apply wp_QuorumActive c _ tv _ $$ [$Htrkf $Htrk] as %b %tv' %act ⟨Htrkf, Htrk, -, -⟩
  ihave Hphys := Hback $$ Htrkf Htrk
  -- the `if !QuorumActive()`, joined at the state it leaves: `s`, or the step-down's
  wp_join iprop(∃ (s1 : NState),
      "Hphys" ∷ ownRaftPhysCV c c.voters r id s1 ∗
      "HGs" ∷ ((⌜s1 = s⌝ ∗ G) ∨ (⌜∃ pvs : GMap w64 Progress,
                 s1 = { becomeFollower s s.term (W64 0) with prvals := pvs }⌝ ∗ G')) ∗
      "r" ∷ r_ptr ↦ r) at next
    with [Hphys r HG Hgate] as HR
  · cases b
    · wp_auto
      wp_apply raft.wp_load_idC $$ Hphys as Hphys
      wp_raft_logC
      wp_apply raft.wp_load_TermC $$ Hphys as Hphys
      ispecialize Hgate $$ HG
      wp_apply wp_becomeFollower c r id s s.term (W64 0) G' (Int.le_refl _) (fun _ => rfl)
        $$ [$Hphys $Hgate] as %pvs ⟨Hphys, HG⟩
      wp_join_done
      iexists _
      iframe Hphys r
      iright
      iframe HG
      ipureintro
      exact ⟨pvs, rfl⟩
    · wp_auto
      wp_join_done
      iexists s
      iframe Hphys r
      ileft
      iframe HG
      ipureintro
      rfl
  iNamed HR
  try wp_auto
  -- `r.trk.Visit(...)`: the closure clears every other peer's `RecentActive` (I-R: `active`,
  -- 2026-12-13), which leaves every other field as it was (`PrvalsClr`)
  icases ownRaftPhysC_shared c r id s1 $$ Hphys with ⟨%lok, #Hfid, -, -, Hphys⟩
  icases ownRaftPhysC_prvals_ok c r id s1 $$ Hphys with ⟨%Hok1, -, Hphys⟩
  icases ownRaftPhysC_tracker_prvals c r id s1 $$ Hphys with ⟨%tv1, Htrkf, Htrk, #Hf2, Hback⟩
  wp_apply wp_Visit c _ tv1 ⟨s1.votes, s1.progress, s1.prvals⟩ _
      (fun _ pvsx => iprop(r_ptr ↦ r ∗ ⌜PrvalsClr s1.prvals pvsx⌝))
    $$ [$Htrkf $Htrk $r]
    as ⟨%tvfin, %pvsfin, Htrkf, Htrk, r, %Hpvs⟩
  · isplitr
    · ipureintro; exact PrvalsClr.refl _
    imodintro
    unfold visitClosureC
    iintro %i %pr %tv0 %pvs0 %p %D
    wp_start as ⟨%Hicfg, %Hpri, %Hpvi, %HmaxI, Htrkf, Hpr, Hprback, r, %Hpvs0⟩
    wp_auto
    wp_if_destruct
    · -- the leader itself: nothing
      ihave Htrk := Hprback $$ %p Hpr %rfl
      rw [GMap.insert_id _ _ _ Hpvi]
      iapply HΦ
      iexists tv0, pvs0
      iframe Htrkf Htrk r
      ipureintro; exact Hpvs0
    · -- another peer: `pr.RecentActive = false`
      iunfold ownProgress at Hpr
      icases Hpr with ⟨%pv, Hpr⟩
      iNamed Hpr
      wp_auto
      ihave Htrk := Hprback $$ %{ p with active := false } [Hpv Hinfl] %rfl
      · iapply ownProgress_intro pr _ { p with active := false } $$ Hpv Hinfl
        ipureintro
        obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, -⟩ := (progressAbs_Some _ _ _).1 Habs
        exact (progressAbs_Some _ _ _).2 ⟨H1, H2, H3, H4, H5, H6, H7, H8, rfl⟩
      iapply HΦ
      iexists tv0, _
      iframe Htrkf Htrk r
      ipureintro; exact Hpvs0.insert i p Hpvi
  ihave Hphys := Hback $$ %tvfin %pvsfin Htrkf Htrk %(Hok1.clr Hpvs) [Hf2]
  · iapply prAkW_clr s1 pvsfin Hpvs $$ Hf2
  icases HGs with (⟨%Hs1, HG⟩ | ⟨%Hs1, HG⟩)
  · subst Hs1
    iapply HΦ
    iframe Hphys
    isplitr [HG]
    · ipureintro; rfl
    isplitr [HG]
    · ipureintro
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Hty, ?_⟩))))))
      exact ⟨pvsfin, .inl ⟨Hpvs.matched, rfl⟩⟩
    ileft
    iframe HG
    ipureintro
    exact ⟨pvsfin, Hpvs, rfl⟩
  · obtain ⟨pvs, rfl⟩ := Hs1
    iapply HΦ
    iframe Hphys
    isplitr [HG]
    · ipureintro; rfl
    isplitr [HG]
    · ipureintro
      refine (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Hty, ?_⟩))))))
      exact ⟨pvsfin, .inr rfl⟩
    iright
    iframe HG
    ipureintro
    exact ⟨pvsfin, rfl⟩

end proof

end EtcdGrove
end Perennial

-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/raft__switchToConfig.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of election_proof/proof_raft__switchToConfig.v; the leader case (2026-10-13,
reconfiguration stage D) and any configuration with a removed or demoted leader (2026-10-13,
stage A2) are Lean-first.

raft v3.7 (stage R4): `r.trk.ConfState()` returns a `*pb.ConfState` (`csPts`, owned, handed to
the caller); the leader's `len(cs.Voters)` opens it for the field load and folds it back.
-/
module

public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__switchToConfig
public import RaftNoAx.Spec.go_etcd_io.raft.v3.traceConfChangeEvent
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.ProgressTracker__ConfState
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__maybeCommit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__bcastAppend
public import RaftNoAx.Spec.go_etcd_io.raft.v3.tracker.ProgressTracker__Visit
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__maybeSendAppend
public import RaftNoAx.Spec.go_etcd_io.raft.v3.quorum.JointConfig__IDs
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__abortLeaderTransfer
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__becomeFollower
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntraced
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedSend
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedApplyCC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A learner of a configuration is no voter of it (`CfgInv`). -/
private theorem learner_not_voter (c : CfgM) (f : GMap w64 Bool) (H : CfgInv ⟨c, f⟩)
    (k : w64) (hl : k ∈ c.learners) : k ∉ c.voters := by
  obtain ⟨h1, h2, -⟩ := H.2.2.1 k hl
  intro hv
  unfold CfgM.voters at hv
  rcases (GMap.elem_of_union _ _ _).1 hv with h | h
  · exact h2 h
  · exact h1 h

/-- (step 4) The new configuration's halves are small (its progress map's bound). -/
private theorem ownConfigC_sizeOk (c : CfgM) (cfgv : tracker.Config) (prsm : Loc) (prs : GMap w64 Loc)
    (pvs : GMap w64 Progress) :
    ownConfigC (GF := GF) c cfgv prsm prs pvs ⊢ ⌜CfgSizeOk c⌝ ∗ ownConfigC c cfgv prsm prs pvs := by
  iintro Hnew
  iunfold ownConfigC at Hnew
  iNamed Hnew
  isplitr
  · ipureintro
    constructor
    · have := size_le_of_sub_dom c.incoming prs (by rw [Hdom]; exact incoming_sub_ids c)
      omega
    · have := size_le_of_sub_dom c.outgoing prs (by rw [Hdom]; exact outgoing_sub_ids c)
      omega
  iunfold ownConfigC
  iframe Hcfg Hprsm Hprogs
  ipureintro; exact ⟨Hinv, Hdom, Hflags, Hsize⟩

/-- (step 5) **`switchToConfig`'s hook, both modes, the line's fire the caller's**: untraced the nil
logger and `Q`; traced, the `ApplyConfChange` line fired with raft's state lent read-only from the open
struct: the core, the `trk` field (still the old tracker) and the old configuration's maps and size. -/
private theorem wp_switch_hook (wp_traceConfChangeEvent : traceConfChangeEvent.spec (GF := GF) (hG := hG))
    (c c0 : CfgM) (r : Loc) (id : w64) (s : NState) (tv0 : tracker.ProgressTracker)
    (cfgv : tracker.Config) (prsm : Loc) (prs : GMap w64 Loc) (pvs : GMap w64 Progress)
    (tl : GoInterface) (Q : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ r.[raft, go!"traceLogger"] ↦□ tl ∗
        ownRaftCore r id s ∗ r.[raft, go!"trk"] ↦ tv0 ∗ ownConfigC c cfgv prsm prs pvs ∗
        trOwn s.gh.tr iprop(ownCfgCC tv0.Config' (DFrac.own 1) c0 ∗ ⌜CfgSizeOk c0⌝) ∗
        TraceFire s.gh.tr tl (CCEvOf id s c0 c) Q }}
      (App (App (Val #(functions traceConfChangeEvent [])) (Val #cfgv)) (Val #r))
    {{ RET #(); ownRaftCore r id s ∗ r.[raft, go!"trk"] ↦ tv0 ∗ ownConfigC c cfgv prsm prs pvs ∗ Q }} := by
  iintro %Φ ⟨#Hpkg, #Htl, Hcore, Htrkf, Hnew, Hold, Hfire⟩ HΦ
  cases htr : s.gh.tr with
  | none =>
    iapply wp_traceConfChangeEvent cfgv r tl none _ _ iprop(emp) $$ [$Hpkg $Htl $Hfire]
    · iapply trOwn_none_intro
    inext
    iintro ⟨-, HQ⟩
    iapply HΦ
    iframe
  | some γd =>
    icases (trOwn_some γd _).1 $$ Hold with ⟨Hold, %Hsz⟩
    iapply wp_traceConfChangeEvent cfgv r tl (some γd) _ _
        iprop(ownRaftReadT c0 r id s tv0 ∗ ownConfigC c cfgv prsm prs pvs)
      $$ [$Hpkg $Htl $Hfire Hcore Htrkf Hold Hnew]
    · iapply (trOwn_some γd _).2
      iexists c0, c, id, s, prsm, prs, pvs, ownRaftReadT c0 r id s tv0
      iframe Hnew
      isplitl [Hcore Htrkf Hold]
      · iunfold ownRaftReadT; iframe; ipureintro; exact Hsz
      isplitr
      · iapply raftReadLend_frame; iapply raftReadLend_readT
      isplitr
      · ipureintro; exact fun _ h => h
      iintro H; iexact H
    inext
    iintro ⟨HR, HQ⟩
    icases (trOwn_some γd _).1 $$ HR with ⟨Hrd, Hnew⟩
    iunfold ownRaftReadT at Hrd
    icases Hrd with ⟨Hcore, Htrkf, -, -⟩
    iapply HΦ
    iframe

/-- The body. After the install (`r.trk.Config = cfg; r.trk.Progress = trk`) the struct is at
`c` with `Hvoter` at `c.voters ∪ {[id]}` (the wand the caller hands in) until the role is
known to fit `c`: a leader that stays a voter, a candidate (a voter, by the premise) and a
follower are moved to `c.voters` (`ownRaftPhysCV_widen`); a removed or demoted leader steps
down first (`becomeFollower`, on the struct at `c.voters ∪ {[id]}`). -/
theorem raft.switchToConfig.wp_proof
    (wp_traceConfChangeEvent : traceConfChangeEvent.spec (GF := GF) (hG := hG))
    (wp_ProgressTracker_ConfState : tracker.ProgressTracker.ConfState.spec (GF := GF) (hG := hG))
    (wp_raft_maybeCommit : raft.maybeCommit.spec (GF := GF) (hG := hG))
    (wp_raft_bcastAppend : raft.bcastAppend.spec (GF := GF) (hG := hG))
    (wp_ProgressTracker_Visit : tracker.ProgressTracker.Visit.spec (GF := GF) (hG := hG))
    (wp_raft_maybeSendAppend : raft.maybeSendAppend.spec (GF := GF) (hG := hG))
    (wp_JointConfig_IDs : quorum.JointConfig.IDs.spec (GF := GF) (hG := hG))
    (wp_raft_abortLeaderTransfer : raft.abortLeaderTransfer.spec (GF := GF) (hG := hG))
    (wp_raft_becomeFollower : raft.becomeFollower.spec (GF := GF) (hG := hG)) :
    raft.switchToConfig.spec (GF := GF) (hG := hG) := by
  have wp_raft_maybeCommit := raft.maybeCommit.untraced wp_raft_maybeCommit
  have wp_raft_becomeFollower := raft.becomeFollower.untraced wp_raft_becomeFollower
  -- (Q8 stage 1, slice 6) the untraced instance (`TracedUntracedSend.lean`)
  have wp_raft_maybeSendAppend := raft.maybeSendAppend.untraced wp_raft_maybeSendAppend
  have wp_raft_bcastAppend := raft.bcastAppend.untraced wp_raft_bcastAppend
  intro c r id s tv0 cfgv prsm prs pvs tl c0 Q Hlead Hltz Hsfl Hcand Hpok Hpact Htrg
  wp_start as H
  iNamed H
  wp_auto
  -- (2026-11-12, trace-check step 5) the hook, both modes, its fire the caller's
  wp_apply (wp_switch_hook wp_traceConfChangeEvent c c0 r id s tv0 cfgv prsm prs pvs tl Q)
    $$ [$Htl $Hcore $Htrkf $Hnew $Hold $Hfire] as ⟨Hcore, Htrkf, Hnew, Hcap⟩
  -- `Q` set aside: the post without it
  ihave HΦ : ▷ (∀ (cs : Loc) (xs os ls lns : List w64) (s' : NState),
      ownRaftPhysCV c c.voters r id s' ∗
      csPts cs (DFrac.own 1) (ConfStateM.mk xs ls os lns c.autoLeave) true ∗
      ⌜xs ≡ₚ elements c.incoming ∧ os ≡ₚ elements c.outgoing ∧ ls ≡ₚ elements c.learners ∧
        lns ≡ₚ elements c.learnersNext⌝ ∗
      ⌜SwitchOkC c id { s with progress := prs, prvals := pvs, isLearner := learnerOfC c id } s'⌝ -∗
      Φ #cs) $$ [HΦ Hcap]
  · inext
    iintro %cs %xs %os %ls %lns %s' ⟨Hp, Hc, %Hperm, %Hsw⟩
    iapply HΦ
    iframe Hp Hc
    isplitr
    · ipureintro; exact Hperm
    isplitr
    · ipureintro; exact Hsw
    iexact Hcap
  have HtrL : s.role = .leader → s.gh.tr = none := fun hl => by
    cases h : s.gh.tr with
    | none => rfl
    | some _ =>
      have := Htrg (by rw [h]; simp)
      rw [hl] at this; cases this
  -- `r.trk.Config = cfg; r.trk.Progress = trk`: the one change of configuration
  icases typedPointsto_not_null_dup _ _ _ $$ Htrkf with ⟨Htrkf, %Hnn⟩
  iStructNamed Htrkf
  ihave Htrkf : r.[raft, go!"trk"] ↦
      ({ tv0 with Config' := cfgv, Progress' := prsm } : tracker.ProgressTracker)
      $$ [Votes MaxInflight MaxInflightBytes Config Progress]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Htrk := ownTrackerC_reconfig c tv0 s.votes cfgv prsm prs pvs Hmi $$ Hvotes Hnew
  ihave Hphys := Hback $$ %_ %prs %pvs Hcore Htrkf Htrk %(show PrvalsOk { s with progress := prs, prvals := pvs } from Hpok)
    Hf2new %Hpact
  -- from here on the state is `s0`, and `s1` once `r.isLearner` is stored
  generalize Hs0 : ({ s with progress := prs, prvals := pvs } : NState) = s0
  have Hrole0 : s0.role = s.role := by rw [← Hs0]
  have Hprs0 : s0.progress = prs := by rw [← Hs0]
  have Hsdr0 : s0.sdr = s.sdr := by rw [← Hs0]
  -- the log line: `r.id`, `r.trk.Config`
  wp_apply raft.wp_load_idC $$ Hphys as Hphys
  icases ownRaftPhysC_tracker_same c r id _ $$ Hphys with ⟨%tv1, Htrkf, Htrk, Hback⟩
  wp_auto
  ihave Hphys := Hback $$ %tv1 Htrkf Htrk
  wp_raft_logC
  -- `cs := r.trk.ConfState()`
  icases ownRaftPhysC_tracker_same c r id _ $$ Hphys with ⟨%tv2, Htrkf, Htrk, Hback⟩
  wp_apply wp_ProgressTracker_ConfState $$ [$Htrkf $Htrk]
    as %cs %xs %os %ls %lns ⟨Htrkf, Htrk, Hcs, %Hcs0⟩
  ihave Hphys := Hback $$ %tv2 Htrkf Htrk
  -- `pr, ok := r.trk.Progress[r.id]`
  wp_apply raft.wp_load_idC $$ Hphys as Hphys
  icases ownRaftPhysC_tracker_same c r id _ $$ Hphys with ⟨%tv3, Htrkf, Htrk, Hback⟩
  icases ownTrackerC_progress_map c _ _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
  icases ownTrackerC_pure c _ _ $$ Htrk with ⟨%Hpure, Htrk⟩
  obtain ⟨Hinv, -, Hfl, -, -⟩ := Hpure
  simp only at Hdom Hinv Hfl
  wp_auto
  wp_apply wp_map_lookup2 $$ Hprs as -
  dsimp only
  -- `r.isLearner = ok && pr.IsLearner`: whether the node is a learner of `c`
  have HL : ∀ pr, s0.progress !! id = some pr → id ∉ c.voters → id ∈ c.learners := by
    intro pr hpr hv
    have hk : id ∈ c.ids := by rw [← Hdom, GMap.elem_of_dom]; exact ⟨pr, hpr⟩
    unfold CfgM.ids at hk
    rcases (GMap.elem_of_union _ _ _).1 hk with h | h
    · exact absurd h hv
    · exact h
  by_cases Hl : s.role = .leader
  · have Htr := HtrL Hl
    by_cases Hin : id ∈ c.voters
    · ------------------------------------------------------------------
      -- a leader that stays a voter
      obtain ⟨pr, Hlk⟩ : ∃ pr, s0.progress !! id = some pr := by
        rw [← GMap.elem_of_dom, Hdom]
        exact (GMap.elem_of_subseteq _ _).1 (voters_sub_ids c) _ Hin
      rw [Hlk]
      simp only [Option.getD_some, Option.isSome_some]
      wp_auto
      icases ownTrackerC_lookup_same c _ _ id pr Hlk $$ Htrk with ⟨%p, %Hpv, Hpr, Hprback⟩
      iNamed Hpr
      have Hnl : id ∉ c.learners := fun h => learner_not_voter c _ Hinv id h Hin
      have Hnolearner : pv.IsLearner' = false := by
        rw [((progressAbs_Some _ _ _).1 Habs).1, Hfl id p Hpv]
        exact decide_eq_false Hnl
      wp_auto
      rw [Hnolearner]
      ihave Htrk := Hprback $$ [Hpv Hinfl]
      · iapply ownProgress_intro $$ Hpv Hinfl
        ipureintro; exact Habs
      ihave Hphys := Hback $$ %tv3 Htrkf Htrk
      wp_apply raft.wp_store_isLearnerC $$ Hphys as Hphys
      have HLf : learnerOfC c id = false := decide_eq_false Hnl
      ihave Hphys := ownRaftPhysC_eq c r id _ { s0 with isLearner := learnerOfC c id }
        (by rw [HLf]) $$ Hphys
      -- the node fits `c`: `Hvoter` at `c.voters`
      ihave Hphys := ownRaftPhysCV_widen c c.voters r id _ (fun _ _ _ => Hin) $$ Hphys
      wp_apply raft.wp_load_isLearnerC $$ Hphys as Hphys
      generalize Hs1 : ({ s0 with isLearner := learnerOfC c id } : NState) = s1
      have Htr1 : s1.gh.tr = none := by rw [← Hs1, ← Hs0]; exact Htr
      have Hs1l : s1.isLearner = false := by rw [← Hs1]; exact HLf
      rw [Hs1l]
      have Hrole1 : s1.role = s.role := by rw [← Hs1, ← Hs0]
      have Hl1 : s1.role = .leader := by rw [Hrole1]; exact Hl
      have Hsf1 : s1.stepfn = stepFuncOf .leader := by rw [← Hs1, ← Hs0]; exact Hsfl Hl
      have Ht1 : s1.term = s.term := by rw [← Hs1, ← Hs0]
      have Hst : stateW64 s1.role = W64 2 := by rw [Hl1]; rfl
      wp_auto
      wp_apply raft.wp_load_stateC $$ Hphys as Hphys
      rw [Hst]
      wp_auto
      iNamed Hcs
      ihave %Hxlen := ownSlice_len $$ Hv
      wp_auto
      ihave Hcs : csPts cs (DFrac.own 1) (ConfStateM.mk xs ls os lns c.autoLeave) true
        $$ [HV Hv HL Hl HO Ho HN Hn HA]
      · iunfold csPts
        iexists sv, sl, so, sn, pa
        iframe
        iframe cA Hpb
        ipureintro; exact ⟨Hnn, Hal⟩
      -- `len(cs.Voters) == 0` (no incoming voter): nothing more
      wp_if_destruct
      · iapply HΦ $$ %cs %xs %os %ls %lns %s1
        iframe Hphys Hcs
        ipureintro
        refine ⟨Hcs0, ?_⟩
        have e : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c id } : NState)
            = s1 := by rw [← Hs1, ← Hs0]
        rw [e]
        unfold SwitchOkC
        rw [ite_eq_left Hl1, ite_eq_left Hin]
        exact ⟨s1.logst.committed, [], s1.prvals, s1.lt, .inl rfl, fun m hm => by simp at hm, rfl,
          by cases s1; simp [sendMsgs]⟩
      try wp_auto
      -- `if r.maybeCommit() { r.bcastAppend() } else { r.trk.Visit(...maybeSendAppend...) }`
      wp_apply wp_raft_maybeCommit c r id s1 Hl1 (by rw [← Hs1, ← Hs0]; exact Htr) $$ [$Hphys] as %b %N ⟨Hphys, %HN⟩
      -- after the broadcast, the state is `s2` with sends `ms` and values `pvs2`
      wp_join iprop(∃ (ms : List Msg) (pvs2 : GMap w64 Progress),
          "Hphys" ∷ ownRaftPhysCV c c.voters r id
            { sendMsgs { s1 with logst := { s1.logst with committed :=
                if b then N else s1.logst.committed } } ms with prvals := pvs2 } ∗
          "%Hms" ∷ ⌜ReplSends id { s1 with logst := { s1.logst with committed :=
                if b then N else s1.logst.committed } } ms⌝ ∗
          "%Hmm" ∷ ⌜prvalsMatch pvs2 = prvalsMatch s1.prvals⌝ ∗
          "r" ∷ r_ptr ↦ r ∗ "cs" ∷ cs_ptr ↦ cs) at next
        with [Hphys r cs] as HR
      · cases b
        · -- no commit: probe every peer
          simp only [Bool.false_eq_true, ↓reduceIte]
          wp_auto
          have Hs1c : ({ s1 with logst := { s1.logst with committed := s1.logst.committed } } : NState)
              = s1 := by cases s1; rfl
          icases ownRaftPhysC_prvals_ok c r id s1 $$ Hphys with ⟨%Hok0, -, Hphys⟩
          icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv, Htrkf, Htrk, #Hf2, %Hact0, Hrest⟩
          wp_apply wp_ProgressTracker_Visit c _ tv ⟨s1.votes, s1.progress, s1.prvals⟩ _
              (fun _ pvsx => iprop(∃ (ms : List Msg),
                "rp" ∷ r_ptr ↦ r ∗
                "%Hms" ∷ ⌜ReplSends id s1 ms⌝ ∗
                "%Hmm" ∷ ⌜prvalsMatch pvsx = prvalsMatch s1.prvals⌝ ∗
                "%Hok" ∷ ⌜PrvalsOk { sendMsgs s1 ms with prvals := pvsx }⌝ ∗
                -- (2026-12-01, T2 (A)) F2
                "#Hf2" ∷ prAkW { sendMsgs s1 ms with prvals := pvsx } ∗
                "%Hact" ∷ ⌜PrActOk id { sendMsgs s1 ms with prvals := pvsx }⌝ ∗
                "Hrest" ∷ (∀ tvx pvsx', r.[raft, go!"trk"] ↦ tvx -∗
                    ownTrackerC c tvx ⟨s1.votes, s1.progress, pvsx'⟩ -∗
                    ⌜PrvalsOk { sendMsgs s1 ms with prvals := pvsx' }⌝ -∗
                    prAkW { sendMsgs s1 ms with prvals := pvsx' } -∗
                    ⌜PrActOk id { sendMsgs s1 ms with prvals := pvsx' }⌝ -∗
                    ownRaftPhysCV c c.voters r id { sendMsgs s1 ms with prvals := pvsx' })))
            $$ [$Htrkf $Htrk r Hrest]
          · isplitl [r Hrest]
            · iexists []
              simp only [named]
              iframe r
              isplitr
              · ipureintro; intro m Hm; simp at Hm
              isplitr
              · ipureintro; trivial
              isplitr
              · ipureintro; exact Hok0.of_fields rfl rfl rfl
              isplitr
              · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2
                all_goals rfl
              isplitr
              · ipureintro; exact Hact0.of_fields rfl rfl rfl rfl
              iintro %tvx %pvsx Hf Ht %Hok' #Hf2x %Hactx
              ihave #Hf2x : prAkW (GF := GF) { s1 with prvals := pvsx } $$ []
              · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2x
                all_goals rfl
              ihave Hphys := Hrest $$ %tvx %pvsx Hf Ht %(Hok'.of_fields rfl rfl rfl) Hf2x %(Hactx.of_fields rfl rfl rfl rfl)
              iapply ownRaftPhysC_eq c r id _ _ (by cases s1; simp [sendMsgs]) $$ Hphys
            -- the closure
            imodintro
            unfold visitClosureC
            iintro %i %pr0 %tv0' %pvs0 %p0 %D
            wp_start as ⟨%Hicfg, %Hpri, %Hpvi, %HmaxI, Htrkf, Hpr, Hback0, HI⟩
            iNamed HI
            ihave Htrk := Hback0 $$ %p0 Hpr %rfl
            ihave #Hf2i : prAkW (GF := GF) { sendMsgs s1 ms with prvals := <[i := p0]> pvs0 } $$ []
            · rw [GMap.insert_id _ _ _ Hpvi]; iexact Hf2
            ihave Hphys := Hrest $$ Htrkf Htrk %(by rw [GMap.insert_id _ _ _ Hpvi]; exact Hok) Hf2i %(by rw [GMap.insert_id _ _ _ Hpvi]; exact Hact)
            wp_auto
            wp_apply raft.wp_load_idC $$ Hphys as Hphys
            by_cases Hii : i = id
            · -- the leader itself: nothing is sent
              rw [decide_eq_true Hii]
              wp_auto
              icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv1', Htrkf, Htrk, -, -, Hrest⟩
              ihave Htrk := ownTrackerC_cast c tv1' _ ⟨s1.votes, s1.progress, <[i := p0]> pvs0⟩ ?_
                $$ Htrk
              · rfl
              iapply HΦ
              iexists tv1', _
              iframe Htrkf Htrk
              iexists ms
              simp only [named]
              iframe rp
              isplitr
              · ipureintro; exact Hms
              isplitr
              · ipureintro; rw [GMap.insert_id _ _ _ Hpvi]; exact Hmm
              isplitr
              · ipureintro; rw [GMap.insert_id _ _ _ Hpvi]; exact Hok
              isplitr
              · iexact Hf2i
              isplitr
              · ipureintro; rw [GMap.insert_id _ _ _ Hpvi]; exact Hact
              iintro %tvx %pvsx Hf Ht %Hok' #Hf2x %Hactx
              ihave Hphys := Hrest $$ %tvx %pvsx Hf [Ht] %Hok' Hf2x %Hactx
              · iapply ownTrackerC_cast c tvx ⟨s1.votes, s1.progress, pvsx⟩ _ ?_ $$ Ht
                rfl
              iapply ownRaftPhysC_eq c r id _ _ (by cases s1; rfl) $$ Hphys
            · -- a peer: `maybeSendAppend(id, false)`
              rw [decide_eq_false Hii]
              wp_auto
              wp_apply wp_raft_maybeSendAppend _ _ _ _ i false Hii (by exact Hicfg) (by exact Hl1) (by exact Hsf1)
                (by first | (simp only [sendMsgs]; rw [Ht1]; exact Hltz Hl) | (rw [Ht1]; exact Hltz Hl) | simp_all)
                (by tr_none) $$ [$Hphys]
                as %b' %ms' %pvs' ⟨Hphys, %Hms', %Hmm'⟩
              try wp_auto
              icases ownRaftPhysC_prvals_ok c r id _ $$ Hphys with ⟨%Hok', -, Hphys⟩
              icases ownRaftPhysC_tracker_prvals $$ Hphys with ⟨%tv1', Htrkf, Htrk, #Hf2', %Hact', Hrest⟩
              ihave Htrk := ownTrackerC_cast c tv1' _ ⟨s1.votes, s1.progress, pvs'⟩ ?_ $$ Htrk
              · rfl
              iapply HΦ
              iexists tv1', _
              iframe Htrkf Htrk
              iexists ms ++ ms'
              simp only [named]
              iframe rp
              isplitr
              · ipureintro
                exact replSends_app id s1 ms ms' Hms ((replSends_send_prvals id s1 ms _ ms').1 Hms')
              isplitr
              · ipureintro; simp only at Hmm'; rw [Hmm', GMap.insert_id _ _ _ Hpvi]; exact Hmm
              isplitr
              · ipureintro; exact Hok'.of_fields rfl rfl rfl
              isplitr
              · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2'
                all_goals rfl
              isplitr
              · ipureintro; exact Hact'.of_fields rfl rfl rfl rfl
              iintro %tvx %pvsx Hf Ht %Hok'' #Hf2x %Hactx
              ihave Hrest' := Hrest $$ %tvx %pvsx Hf [Ht] %(Hok''.of_fields rfl rfl rfl)
              · iapply ownTrackerC_cast c tvx ⟨s1.votes, s1.progress, pvsx⟩ _ ?_ $$ Ht
                rfl
              ihave Hphys := Hrest' $$ [Hf2x] %(Hactx.of_fields rfl rfl rfl rfl)
              · iapply prAkW_congr _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $$ Hf2x
                all_goals rfl
              iapply ownRaftPhysC_eq c r id _ _
                (by cases s1; simp [sendMsgs, List.append_assoc]) $$ Hphys
          iintro ⟨%tvfin, %pvsfin, Htrkf, Htrk, HI⟩
          iNamed HI
          ihave Hphys := Hrest $$ %tvfin %pvsfin Htrkf Htrk %Hok Hf2 %Hact
          wp_auto
          wp_join_done
          iexists ms, pvsfin
          simp only [Hs1c]
          iframe
          ipureintro
          exact ⟨Hms, Hmm⟩
        · -- a commit: broadcast
          simp only [↓reduceIte]
          wp_auto
          wp_apply wp_raft_bcastAppend c r id _ (by exact Hl1) (by exact Hsf1)
            (by first | (simp only [sendMsgs]; rw [Ht1]; exact Hltz Hl) | (rw [Ht1]; exact Hltz Hl) | simp_all) (by tr_none) $$ [$Hphys]
            as %ms %pvs2 ⟨Hphys, %Hms, %Hmm⟩
          wp_join_done
          iexists ms, pvs2
          simp only
          iframe
          ipureintro
          exact ⟨Hms, Hmm⟩
      iNamed HR
      -- the final state, before the transfer check
      generalize Hs3 : ({ sendMsgs { s1 with logst := { s1.logst with committed :=
          if b then N else s1.logst.committed } } ms with prvals := pvs2 } : NState) = s3
      -- `if _, tOK := r.trk.Config.Voters.IDs()[r.leadTransferee]; !tOK && r.leadTransferee != 0`
      wp_auto
      wp_apply raft.wp_load_leadTransfereeC $$ Hphys as Hphys
      icases ownRaftPhysC_tracker_same c r id _ $$ Hphys with ⟨%tv4, Htrkf, Htrk, Hback⟩
      try wp_auto
      wp_apply (quorum.JointConfig.IDs.spec_trackerC wp_JointConfig_IDs) $$ [$Htrkf $Htrk]
        as %mref ⟨Htrkf, Htrk, Hidm⟩
      ihave Hphys := Hback $$ %tv4 Htrkf Htrk
      wp_apply wp_map_lookup2 $$ Hidm as -
      try dsimp only
      have Hc : (if b then N else s1.logst.committed) = s1.logst.committed ∨
          CommitOkC c (toPState s1) (if b then N else s1.logst.committed) := by
        cases b
        · left; rfl
        · right; exact HN rfl
      have Hres : ∀ lt', LeaderSwitchC c id s1 { s3 with lt := lt' } := by
        intro lt'
        refine ⟨_, ms, pvs2, lt', Hc, Hms, Hmm, ?_⟩
        rw [← Hs3]
      wp_join iprop(∃ (s' : NState),
          "Hphys" ∷ ownRaftPhysCV c c.voters r id s' ∗ "%Hs'" ∷ ⌜LeaderSwitchC c id s1 s'⌝ ∗
          "r" ∷ r_ptr ↦ r ∗ "cs" ∷ cs_ptr ↦ cs) at next
        with [Hphys r cs] as HR2
      · have Hkeep : LeaderSwitchC c id s1 s3 := by
          have := Hres s3.lt
          rwa [show ({ s3 with lt := s3.lt } : NState) = s3 by cases s3; rfl] at this
        wp_if_destruct
        all_goals first
          | (wp_join_done
             iexists s3
             iframe
             ipureintro; exact Hkeep)
          | (wp_apply raft.wp_load_leadTransfereeC $$ Hphys as Hphys
             wp_if_destruct
             all_goals first
               | (wp_apply wp_raft_abortLeaderTransfer $$ [$Hphys] as Hphys
                  wp_join_done
                  iexists _
                  iframe
                  ipureintro; exact Hres _)
               | (wp_join_done
                  iexists s3
                  iframe
                  ipureintro; exact Hkeep))
      iNamed HR2
      wp_auto
      iapply HΦ $$ %cs %xs %os %ls %lns %s'
      iframe Hphys Hcs
      ipureintro
      subst Hs0 Hs1
      refine ⟨Hcs0, ?_⟩
      unfold SwitchOkC
      rw [ite_eq_left Hl1, ite_eq_left Hin]
      exact Hs'
    · ------------------------------------------------------------------
      -- a leader removed or demoted: it steps down with `stepDownOnRemoval`, else (2026-10-25, T-M
      -- M2c) it stays leader, outside `c`
      have Hst : stateW64 s0.role = W64 2 := by rw [Hrole0, Hl]; rfl
      -- `r.isLearner = ok && pr.IsLearner`, then `(!ok || r.isLearner) && r.state == Leader`
      cases Hlk : s0.progress !! id with
      | some pr =>
        simp only [Option.getD_some, Option.isSome_some]
        try wp_auto
        icases ownTrackerC_lookup_same c _ _ id pr Hlk $$ Htrk with ⟨%p, %Hpv, Hpr, Hprback⟩
        iNamed Hpr
        have Hlr : id ∈ c.learners := HL pr Hlk Hin
        have Hlearner : pv.IsLearner' = true := by
          rw [((progressAbs_Some _ _ _).1 Habs).1, Hfl id p Hpv]
          exact decide_eq_true Hlr
        try wp_auto
        rw [Hlearner]
        ihave Htrk := Hprback $$ [Hpv Hinfl]
        · iapply ownProgress_intro $$ Hpv Hinfl
          ipureintro; exact Habs
        ihave Hphys := Hback $$ %tv3 Htrkf Htrk
        wp_apply raft.wp_store_isLearnerC $$ Hphys as Hphys
        try wp_auto
        wp_apply raft.wp_load_isLearnerC $$ Hphys as Hphys
        try dsimp only
        try wp_auto
        wp_apply raft.wp_load_stateC $$ Hphys as Hphys
        try dsimp only
        rw [Hst]
        try wp_auto
        have HLL : learnerOfC c id = true := decide_eq_true Hlr
        generalize Hs1 : ({ s0 with isLearner := true } : NState) = s1
        have Hl1 : s1.role = .leader := by rw [← Hs1]; exact Hrole0.trans Hl
        have He : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c id } : NState)
            = s1 := by rw [← Hs1, ← Hs0, HLL]
        wp_apply raft.wp_load_stepDownOnRemovalC $$ Hphys as Hphys
        cases Hsdr1 : s1.sdr
        · -- (2026-10-25, T-M M2c) no `StepDownOnRemoval`: it returns, still leader, outside `c`
          try wp_auto
          ihave Hphys := ownRaftPhysCV_widen c c.voters r id _ (fun _ _ hl => absurd Hl1 hl)
            $$ Hphys
          iapply HΦ $$ %cs %xs %os %ls %lns %s1
          iframe Hphys Hcs
          ipureintro
          refine ⟨Hcs0, ?_⟩
          rw [He]
          unfold SwitchOkC
          rw [ite_eq_left Hl1, ite_eq_right Hin, Hsdr1]
          rfl
        try wp_auto
        wp_apply raft.wp_load_TermC $$ Hphys as Hphys
        wp_apply wp_raft_becomeFollower c r id _ _ (W64 0) (Int.le_refl _) (by rw [← He]; exact Htr) $$ [$Hphys]
          as %pvs' Hphys
        ihave Hphys := ownRaftPhysCV_widen c c.voters r id _
          (fun _ h => absurd (show PRole.follower = PRole.follower from rfl) h) $$ Hphys
        try wp_auto
        iapply HΦ $$ %cs %xs %os %ls %lns %_
        iframe Hphys Hcs
        ipureintro
        refine ⟨Hcs0, ?_⟩
        have e : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c id } : NState)
            = s1 := by rw [← Hs1, ← Hs0, HLL]
        rw [e]
        unfold SwitchOkC
        rw [ite_eq_left Hl1, ite_eq_right Hin, Hsdr1]
        exact ⟨pvs', rfl⟩
      | none =>
        simp only [Option.getD_none, Option.isSome_none]
        try wp_auto
        ihave Hphys := Hback $$ %tv3 Htrkf Htrk
        wp_apply raft.wp_store_isLearnerC $$ Hphys as Hphys
        try wp_auto
        wp_apply raft.wp_load_stateC $$ Hphys as Hphys
        try dsimp only
        rw [Hst]
        try wp_auto
        have HLL : learnerOfC c id = false := by
          unfold learnerOfC
          apply decide_eq_false
          intro h
          have hk : id ∈ domSet s0.progress := by
            rw [Hdom]; exact (GMap.elem_of_subseteq _ _).1 (learners_sub_ids c) _ h
          rw [GMap.elem_of_dom] at hk
          obtain ⟨x, hx⟩ := hk
          rw [Hlk] at hx; cases hx
        generalize Hs1 : ({ s0 with isLearner := false } : NState) = s1
        have Hl1 : s1.role = .leader := by rw [← Hs1]; exact Hrole0.trans Hl
        have He : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c id } : NState)
            = s1 := by rw [← Hs1, ← Hs0, HLL]
        wp_apply raft.wp_load_stepDownOnRemovalC $$ Hphys as Hphys
        cases Hsdr1 : s1.sdr
        · -- (2026-10-25, T-M M2c) no `StepDownOnRemoval`: it returns, still leader, outside `c`
          try wp_auto
          ihave Hphys := ownRaftPhysCV_widen c c.voters r id _ (fun _ _ hl => absurd Hl1 hl)
            $$ Hphys
          iapply HΦ $$ %cs %xs %os %ls %lns %s1
          iframe Hphys Hcs
          ipureintro
          refine ⟨Hcs0, ?_⟩
          rw [He]
          unfold SwitchOkC
          rw [ite_eq_left Hl1, ite_eq_right Hin, Hsdr1]
          rfl
        try wp_auto
        wp_apply raft.wp_load_TermC $$ Hphys as Hphys
        wp_apply wp_raft_becomeFollower c r id _ _ (W64 0) (Int.le_refl _) (by rw [← He]; exact Htr) $$ [$Hphys]
          as %pvs' Hphys
        ihave Hphys := ownRaftPhysCV_widen c c.voters r id _
          (fun _ h => absurd (show PRole.follower = PRole.follower from rfl) h) $$ Hphys
        try wp_auto
        iapply HΦ $$ %cs %xs %os %ls %lns %_
        iframe Hphys Hcs
        ipureintro
        refine ⟨Hcs0, ?_⟩
        have e : ({ s with progress := prs, prvals := pvs, isLearner := learnerOfC c id } : NState)
            = s1 := by rw [← Hs1, ← Hs0, HLL]
        rw [e]
        unfold SwitchOkC
        rw [ite_eq_left Hl1, ite_eq_right Hin, Hsdr1]
        exact ⟨pvs', rfl⟩
  · ------------------------------------------------------------------
    -- a non-leader: done. It fits `c`: a candidate is a voter by the premise.
    have Hfit : s.role ≠ .follower → s.role ≠ .leader → id ∈ c.voters := by
      intro hf _
      apply Hcand
      cases h : s.role
      · exact absurd h hf
      · exact .inl rfl
      · exact absurd h Hl
      · exact .inr rfl
    have Hns : stateW64 s0.role ≠ W64 2 := by
      rw [Hrole0]
      cases h : s.role <;> simp_all [stateW64, StateFollower, StateCandidate, StatePreCandidate]
    have HSw : SwitchOkC c id { s0 with isLearner := learnerOfC c id }
        { s0 with isLearner := learnerOfC c id } := by
      unfold SwitchOkC; rw [ite_eq_right (by show s0.role ≠ _; rw [Hrole0]; exact Hl)]
    ihave Hphys := Hback $$ %tv3 Htrkf Htrk
    ihave Hphys := ownRaftPhysCV_widen c c.voters r id _
      (fun _ h hl => Hfit (by rw [← Hrole0]; exact h) (by rw [← Hrole0]; exact hl)) $$ Hphys
    icases ownRaftPhysC_tracker_same c r id _ $$ Hphys with ⟨%tv3', Htrkf, Htrk, Hback⟩
    cases Hlk : s0.progress !! id with
    | some pr =>
      simp only [Option.getD_some, Option.isSome_some]
      wp_auto
      icases ownTrackerC_lookup_same c _ _ id pr Hlk $$ Htrk with ⟨%p, %Hpv, Hpr, Hprback⟩
      iNamed Hpr
      have Hnolearner : pv.IsLearner' = learnerOfC c id := by
        rw [((progressAbs_Some _ _ _).1 Habs).1, Hfl id p Hpv]
        rfl
      wp_auto
      rw [Hnolearner]
      ihave Htrk := Hprback $$ [Hpv Hinfl]
      · iapply ownProgress_intro $$ Hpv Hinfl
        ipureintro; exact Habs
      ihave Hphys := Hback $$ %tv3' Htrkf Htrk
      wp_apply raft.wp_store_isLearnerC $$ Hphys as Hphys
      wp_apply raft.wp_load_isLearnerC $$ Hphys as Hphys
      try dsimp only
      cases HL' : learnerOfC c id
      · wp_auto
        wp_apply raft.wp_load_stateC $$ Hphys as Hphys
        try dsimp only
        rw [decide_eq_false Hns]
        wp_auto
        iapply HΦ $$ %cs %xs %os %ls %lns %_
        rw [HL'] at HSw
        iframe
        ipureintro
        subst Hs0
        exact ⟨Hcs0, HSw⟩
      · wp_auto
        wp_apply raft.wp_load_stateC $$ Hphys as Hphys
        try dsimp only
        rw [decide_eq_false Hns]
        wp_auto
        wp_apply raft.wp_load_stateC $$ Hphys as Hphys
        try dsimp only
        rw [decide_eq_false Hns]
        wp_auto
        iapply HΦ $$ %cs %xs %os %ls %lns %_
        rw [HL'] at HSw
        iframe
        ipureintro
        subst Hs0
        exact ⟨Hcs0, HSw⟩
    | none =>
      simp only [Option.getD_none, Option.isSome_none]
      wp_auto
      ihave Hphys := Hback $$ %tv3' Htrkf Htrk
      wp_apply raft.wp_store_isLearnerC $$ Hphys as Hphys
      have HLf : learnerOfC c id = false := by
        unfold learnerOfC
        apply decide_eq_false
        intro h
        have hk : id ∈ domSet s0.progress := by
          rw [Hdom]; exact (GMap.elem_of_subseteq _ _).1 (learners_sub_ids c) _ h
        rw [GMap.elem_of_dom] at hk
        obtain ⟨x, hx⟩ := hk
        rw [Hlk] at hx; cases hx
      rw [HLf] at HSw
      -- `!ok` is `true`: the `||` does not load `r.isLearner`, and `r.state` is loaded by
      -- both `if`s
      wp_apply raft.wp_load_stateC $$ Hphys as Hphys
      try dsimp only
      rw [decide_eq_false Hns]
      wp_auto
      wp_apply raft.wp_load_stateC $$ Hphys as Hphys
      try dsimp only
      rw [decide_eq_false Hns]
      wp_auto
      iapply HΦ $$ %cs %xs %os %ls %lns %_
      iframe
      ipureintro
      subst Hs0
      refine ⟨Hcs0, ?_⟩
      rw [HLf]
      exact HSw

end proof

end EtcdGrove
end Perennial

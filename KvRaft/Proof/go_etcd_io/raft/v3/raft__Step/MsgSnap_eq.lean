-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raft__Step/MsgSnap_eq.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raft__Step_helpers/proof_raft__Step_MsgSnap_eq.v.

One term case of `Step`'s `MsgSnap` branch (the current term: `r.step(m)` by role), in
its own file so that it checks in parallel with the others; `MsgSnap.lean` combines
them. A leader is excluded by a premise (the dispatch refutes a second leader of the
term, `isLeader_unique`). Proof structure, not specification: no `Module Type`, no
`Parameter`; only files in this directory may import it.

Lean notes:
* The branch lemmas take the callee specs (Rocq's functor argument `P : STEP_POSTULATES`)
  as their first argument `_P : raft.Step.Postulates`, and Rocq's section variable `c`
  as their second.
* Rocq's `Local Ltac recv_elem` (closes `∀ m' ∈ recv, m' = a` for `recv` built from
  `[]` and `[a]`) is not ported.
* Rocq's `Local Ltac wp_load_step` (binds the load of `r.step` in function position and
  applies `raft.wp_load_stepC` to `"Hphys"`) is not ported.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.repl_lemmas
public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.ReplLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section branches
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

namespace StepProof

set_option maxHeartbeats 1000000 in
theorem raft.Step.wp_proofMsgSnapEq {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (_Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc)
    (ents : List EntryM) (R : StepG GF) (scfg : CSLists) (sv : SnapshotM)
    -- (2026-10-19, D21 M3) not in the no-snapshot mode (`raft.restore`'s premise)
    (Hnsf : s.gh.ns = false) :
    m.Type' = MsgSnap →
    m.To' = id →
    m.Term' ≠ W64 0 →
    m.From' ≠ W64 0 →
    m.From' ≠ id →
    NStateWf s →
    SnapScopeIf id sv scfg →
    -- (stage R4) the snapshot the message holds, and its `ConfState`'s lists
    sn = some sv →
    scfg = sv.Metadata'.ConfState'.lists →
    -- this file: the current term
    m.Term' = s.term →
    -- not a leader: the sender leads this term (`isLeader_unique`)
    s.role ≠ .leader →
    -- a follower's vote tally is empty (`FollowerVotesOk`)
    (s.role = .follower → s.votes = ∅) →
    s.gh.tr = none →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (D22 S-b′3, 2026-10-20) the snapshot certified in the storage's registry
        "#Hcert" ∷ ksnCert s.gh.sn (snapTrip sv sv.Metadata'.ConfState'.lists) ∗
        -- (2026-11-10, Q8 stage 1 slice 11) the caller's resource and `Step`'s gates
        "HG" ∷ R.G ∗ "Hgates" ∷ stepGates c r id s m ents sn ctx rs R nc }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState) (c' : CfgM), RET #err;
        "Hphys" ∷ ownRaftPhysCV c' c'.voters r id s' ∗
        -- (2026-10-28, stage U0) the configuration kept (from stage B7 the snapshot's after a restore)
        "%Hc'" ∷ ⌜c' = c⌝ ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜∃ recv, (∀ m' ∈ recv, m' = absSnap m sv scfg) ∧
            StepCDS c c' (snapCfg sv scfg) (scfg.Has id) id B (snapId sv) s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        -- (2026-10-19, D21 M3) the no-snapshot mode kept
        "%Hng" ∷ ⌜s'.gh = s.gh⌝ ∗
        -- (2026-10-20, D22 S-c) what is kept of the state, and the term (the node's)
        "%Hsf" ∷ ⌜SnapStep m s s' ∧ SnapLogStep sv m s s'⌝ ∗
        "HG" ∷ stepOut R s'.outbox }} := by
  intro Hty Hto Hterm Hfnz Hfid Hwf Hscope Hsn Hscl Hteq Hnl Hvotes Htr
  wp_start as H
  iNamed H
  icases msgPtsC_nn _ _ _ _ _ $$ Hm with ⟨%Hnn, Hm⟩
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  have Hrns : s.gh.tr ≠ none → mtypeOf m.Type' ≠ some .snap := fun h => absurd Htr h
  wp_recv_gate Hrns
  try wp_auto
  wp_get _Q
  rw [decide_eq_false Hterm]
  wp_auto
  wp_drive _Q
  rw [decide_eq_false (show ¬ uint.Z s.term < uint.Z m.Term' by rw [Hteq]; omega)]
  wp_auto
  wp_drive _Q
  rw [decide_eq_false (show ¬ uint.Z m.Term' < uint.Z s.term by rw [Hteq]; omega)]
  wp_auto
  -- the type switch: none of its cases, so `r.step(m)`
  wp_drive _Q
  -- the preamble did not step down (the current term)
  have hnbf : ¬ PreBF m s := PreBF.of_le (by rw [Hteq]; exact Int.le_refl _)
  imod preGate_nobf c r id s m _ _ (.inr (by rw [Hteq]; exact Int.le_refl _)) hnbf $$ Hgpre HG with HG
  wp_apply raft.wp_load_stepC $$ Hphys as Hphys
  rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
  cases Hrole : s.role
  · -- Follower: `stepFollower`'s arm, with `r.lead = m.From`
    simp only [stepFuncOf]
    have Hvs := Hvotes Hrole
    ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
    · rw [Hsn]
      iapply rcvSrc_snap; iexact Hcert
    gates_fol
    wp_apply _P.stepFollower c scfg r id s ml m ents sn rs sv ctx R.G1 R.GE
        (.inr (.inr (.inr (.inr (.inr (.inl Hty))))))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne)) (fun _ => Hteq ▸ Hterm)
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by exfalso; rcases Hc with Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne))
        (fun _ => ⟨Hsn, Hscl, Hscope, Hrole, Hvs, Hfid, Hnsf, Htr⟩)
      (by notfwd_tac) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [$Hphys Hm $Hsrc0 $HG $Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
    ihave HG := stepOut_or R _ _ $$ HGo
    obtain ⟨Hc1, rfl, Hhs⟩ := followerStepResult_snap _ _ _ _ _ _ _ _ Hty Hres
    subst c1
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s1 %c
    iframe Hphys HG
    ipureintro
    refine ⟨rfl, nstateWf_handle_snap (t := { s with lead := m.From' }) _ _ _ _ Hwf Hhs,
      ⟨[absSnap m sv scfg], ?_, ?_⟩, rfl, by rw [HandleSnapResult.ns Hhs]; try simp [becomeFollower, resetTo, resetTo0],
      SnapStep.of_handle (t := { s with lead := m.From' }) rfl rfl rfl (Int.le_refl _)
        (Int.le_max_left _ _) Hrole Hhs, SnapLogStep.of_handle Hhs rfl Hteq.symm⟩
    · intro m' Hm'
      exact List.mem_singleton.mp Hm'
    · exact stepCDS_handle_snap c id s _ m sv scfg s1
        (adopt_follower s m.From' Hrole Hvs) rfl (by rw [Hrole]; decide) Hrole Hto Hteq Hfid Hhs
  · -- Candidate: `becomeFollower(r.Term, m.From)`, then `handleSnapshot`
    simp only [stepFuncOf]
    ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
    · rw [Hsn]
      iapply rcvSrc_snap; iexact Hcert
    gates_cand
    wp_apply _P.stepCandidate c scfg r id s ml m ents sn rs sv ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 0
        (.inr (.inr (.inr (.inr (.inr (.inl Hty)))))) (fun _ => ⟨Hteq, Hterm⟩) (.inl Hrole)
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ => ⟨Hsn, Hscl, Hscope, Hfid, Hnsf, Htr⟩)
      Hgok.1 Hgok.2.2.1 Hgok.2.1 $$ [$Hphys $Hrc00 Hm $Hsrc0 $HG $Hcg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
    ihave HG := stepOut_or R _ _ $$ HGo
    obtain ⟨Hc1, rfl, pvs, Hhs⟩ := candidateStepResult_snap _ _ _ _ _ _ _ _ Hty Hres
    subst c1
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s1 %c
    iframe Hphys HG
    ipureintro
    refine ⟨rfl, nstateWf_handle_snap _ _ _ _ _ ?_ Hhs,
      ⟨[absSnap m sv scfg], ?_, ?_⟩, rfl, by rw [HandleSnapResult.ns Hhs]; try simp [becomeFollower, resetTo, resetTo0],
      SnapStep.of_handle (t := { becomeFollower s s.term m.From' with prvals := pvs })
        (by simp [becomeFollower, resetTo, resetTo0]) rfl
        (by simp [becomeFollower, resetTo, resetTo0])
        (by simp [becomeFollower, resetTo, resetTo0])
        (by simp only [becomeFollower, resetTo, resetTo0]; omega) rfl Hhs,
      SnapLogStep.of_handle Hhs (by simp [becomeFollower, resetTo, resetTo0])
        (by simp only [becomeFollower, resetTo, resetTo0]; exact Hteq.symm)⟩
    · exact ⟨rfl, rfl⟩
    · intro m' Hm'
      exact List.mem_singleton.mp Hm'
    · exact stepCDS_handle_snap c id s _ m sv scfg s1
        (adopt_candidate s m.From' pvs (by rw [Hrole]; decide))
        (by simp [becomeFollower, resetTo, resetTo0]) (by rw [Hrole]; decide)
        (by simp [becomeFollower]) Hto Hteq Hfid Hhs
  · -- Leader: excluded
    exact absurd Hrole Hnl
  · -- PreCandidate (2026-10-04), as a candidate: `becomeFollower(r.Term, m.From)`, then
    -- `handleSnapshot`
    simp only [stepFuncOf]
    ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
    · rw [Hsn]
      iapply rcvSrc_snap; iexact Hcert
    gates_cand
    wp_apply _P.stepCandidate c scfg r id s ml m ents sn rs sv ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 0
        (.inr (.inr (.inr (.inr (.inr (.inl Hty)))))) (fun _ => ⟨Hteq, Hterm⟩) (.inr Hrole)
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ => ⟨Hsn, Hscl, Hscope, Hfid, Hnsf, Htr⟩)
      Hgok.1 Hgok.2.2.1 Hgok.2.1 $$ [$Hphys $Hrc00 Hm $Hsrc0 $HG $Hcg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
    ihave HG := stepOut_or R _ _ $$ HGo
    obtain ⟨Hc1, rfl, pvs, Hhs⟩ := candidateStepResult_snap _ _ _ _ _ _ _ _ Hty Hres
    subst c1
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s1 %c
    iframe Hphys HG
    ipureintro
    refine ⟨rfl, nstateWf_handle_snap _ _ _ _ _ ?_ Hhs,
      ⟨[absSnap m sv scfg], ?_, ?_⟩, rfl, by rw [HandleSnapResult.ns Hhs]; try simp [becomeFollower, resetTo, resetTo0],
      SnapStep.of_handle (t := { becomeFollower s s.term m.From' with prvals := pvs })
        (by simp [becomeFollower, resetTo, resetTo0]) rfl
        (by simp [becomeFollower, resetTo, resetTo0])
        (by simp [becomeFollower, resetTo, resetTo0])
        (by simp only [becomeFollower, resetTo, resetTo0]; omega) rfl Hhs,
      SnapLogStep.of_handle Hhs (by simp [becomeFollower, resetTo, resetTo0])
        (by simp only [becomeFollower, resetTo, resetTo0]; exact Hteq.symm)⟩
    · exact ⟨rfl, rfl⟩
    · intro m' Hm'
      exact List.mem_singleton.mp Hm'
    · exact stepCDS_handle_snap c id s _ m sv scfg s1
        (adopt_candidate s m.From' pvs (by rw [Hrole]; decide))
        (by simp [becomeFollower, resetTo, resetTo0]) (by rw [Hrole]; decide)
        (by simp [becomeFollower]) Hto Hteq Hfid Hhs

end StepProof

end branches

end EtcdGrove
end Perennial

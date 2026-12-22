-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raft__Step/MsgSnap_gt.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raft__Step_helpers/proof_raft__Step_MsgSnap_gt.v.

One term case of `Step`'s `MsgSnap` branch (the incoming term is higher:
`becomeFollower(m.Term, m.From)`, then `stepFollower`'s `MsgSnap` arm), in its own file
so that it checks in parallel with the others; `MsgSnap.lean` combines them. Proof
structure, not specification: no `Module Type`, no `Parameter`; only files in this
directory may import it.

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
theorem raft.Step.wp_proofMsgSnapGt {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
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
    -- this file: the incoming term is higher
    uint.Z s.term < uint.Z m.Term' →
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
        -- (2026-10-20, D22 S-c) what is kept of the state, and the term (the message's)
        "%Hsf" ∷ ⌜SnapStep m s s' ∧ SnapLogStep sv m s s'⌝ ∗
        "HG" ∷ stepOut R s'.outbox }} := by
  intro Hty Hto Hterm Hfnz Hfid Hwf Hscope Hsn Hscl Hgt Htr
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
  rw [decide_eq_true Hgt]
  wp_auto
  -- (Type == MsgVote) || (Type == MsgPreVote): both false; the switch on MsgPreVote /
  -- MsgPreVoteResp: neither
  wp_drive _Q
  -- "received a message with higher term"
  wp_drive _Q
  wp_raft_logC
  -- MsgApp || MsgHeartbeat || MsgSnap: the third holds
  wp_drive _Q
  -- becomeFollower(m.Term, m.From): a leader's message
  bf_gate
  wp_apply _P.becomeFollower c r id s m.Term' _ (R.G1 s.outbox) (Int.le_of_lt Hgt) (fun _ => rfl) $$ [$Hphys $Hgb]
    as %pvs ⟨Hphys, HG⟩
  phys_idx HG
  wp_drive _Q
  wp_apply raft.wp_load_stepC $$ Hphys as Hphys
  rw [show ({ becomeFollower s m.Term' m.From' with prvals := pvs } : NState).stepfn
      = functions stepFollower [] from rfl]
  ihave #Hsrc0 : rcvSrc (GF := GF) ({ becomeFollower s m.Term' m.From' with prvals := pvs } : NState).gh.sn m.Type' sn $$ []
  · rw [Hsn, show ({ becomeFollower s m.Term' m.From' with prvals := pvs } : NState).gh.sn = s.gh.sn by simp [becomeFollower, resetTo, resetTo0]]
    iapply rcvSrc_snap; iexact Hcert
  gates_fol
  wp_apply _P.stepFollower c scfg r id
      ({ becomeFollower s m.Term' m.From' with prvals := pvs } : NState) ml m ents sn rs sv ctx R.G1 R.GE
      (.inr (.inr (.inr (.inr (.inr (.inl Hty))))))
      (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne)) (by intro _; simp only [becomeFollower, resetTo, resetTo0]; exact Hterm)
      (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
      (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
      (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
      (fun Hc => by exfalso; rcases Hc with Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne))
      (fun _ => ⟨Hsn, Hscl, Hscope, rfl, rfl, Hfid, Hnsf, Htr⟩)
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
  refine ⟨rfl, nstateWf_handle_snap _ _ _ _ _ ?_ Hhs, ?_, rfl,
    by rw [HandleSnapResult.ns Hhs]; try simp [becomeFollower, resetTo, resetTo0],
    SnapStep.of_handle (t := { becomeFollower s m.Term' m.From' with prvals := pvs })
      (by simp [becomeFollower, resetTo, resetTo0]) rfl
      (by simp [becomeFollower, resetTo, resetTo0])
      (by simp only [becomeFollower, resetTo, resetTo0]; omega)
      (by simp only [becomeFollower, resetTo, resetTo0]; omega) rfl Hhs,
    SnapLogStep.of_handle Hhs (by simp [becomeFollower, resetTo, resetTo0])
      (by simp [becomeFollower, resetTo, resetTo0])⟩
  · exact ⟨rfl, rfl⟩
  refine ⟨[absSnap m sv scfg] ++ [absSnap m sv scfg], ?_, ?_⟩
  · intro m' Hm'
    simp only [List.mem_append, List.mem_singleton, or_self] at Hm'
    exact Hm'
  · -- the step-down (a frame step), then `handleSnapshot` on the follower
    have e : toPState ({ becomeFollower s m.Term' m.From' with prvals := pvs } : NState) =
        pbecomeFollower (toPState s) m.Term' m.From' := by
      rw [toPState_prvals_nl _ _ (by simp [becomeFollower]), toPState_becomeFollower]
    have Hcf := stepCF_higher_term_snap c id (toPState s) m sv scfg Hgt Hto Hfid
    rw [← e] at Hcf
    refine StepCDS.trans_frame Hcf ⟨by simp [becomeFollower, resetTo, resetTo0],
      by simp [becomeFollower, resetTo, resetTo0], fun h => by simp [becomeFollower] at h⟩
      (by rw [e]; exact ⟨rfl, rfl⟩) (by rw [e]; rfl) ?_
      (fun hb => ⟨by simp [becomeFollower], by simpa [becomeFollower, resetTo, resetTo0] using hb.2⟩)
    exact stepCDS_handle_snap c id _ _ m sv scfg s1
      (adopt_follower _ m.From' rfl rfl) rfl (by simp [becomeFollower]) rfl Hto
      (by simp [toPState, becomeFollower, resetTo, resetTo0]) Hfid Hhs

end StepProof

end branches

end EtcdGrove
end Perennial

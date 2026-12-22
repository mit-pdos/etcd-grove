-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raft__Step/MsgAppResp_eq.lean` (etc/copy-part.py; rerun it, do not edit).
/- Port of election_proof/proof_raft__Step_helpers/proof_raft__Step_MsgAppResp_eq.v.

The current-term case of `Step`'s `MsgAppResp` branch, in its own file so that it
checks in parallel with the other term cases -- see `MsgAppResp.lean`, which combines
them. Proof structure, not specification: no `Module Type`, no `Parameter`; only files
in this directory may import it.

Lean notes:
* The branch lemma takes the callee specs (Rocq's functor argument
  `P : STEP_POSTULATES`) as its first argument `_P : raft.Step.Postulates`, and Rocq's
  section variable `c` as its second.
* Rocq's `Local Ltac`s `recv_elem`, `wp_load_step`, `ne_ty` are not ported
  (proof-side helpers; the proof porter may write Lean macros or inline them).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.resp_lemmas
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
/-- `MsgAppResp` at `m.Term = r.Term`: the preamble does nothing and the type switch's
default arm runs `r.step(m)`. `stepFollower` and `stepCandidate` have no arm for it
(`StepC.refl`); `stepLeader` is the replication path, whose `LeaderStepResult` becomes
`StepC.appResp`/`StepC.commit`/`StepC.sendApps` (`leader_appresp_step`). -/
theorem raft.Step.wp_proofMsgAppRespEq {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (_Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc)
    (ents : List EntryM) (R : StepG GF)
    (Hlrd : s.role = .leader → RdOk c.voters s.rd ∧ s.term ≠ W64 0)
    -- (2026-10-16, stage R8a, D11) at a leader an accepted acknowledgement of its term is within
    -- its log: `Step` has it from the message's ghost witness (`ackIn`)
    (Hack : s.role = .leader → m.Term' = s.term →
      (m.Reject' = false → uint.Z m.Index' ≤ uint.Z (logLast s.logst)) ∧
      -- (2026-10-19, D21 M3) a rejection in the no-snapshot mode (`stepLeader.spec`'s premise)
      (m.Reject' = true → s.gh.ns = true →
        2 ≤ uint.Z m.Index' ∧ 1 ≤ uint.Z m.RejectHint' ∧ uint.Z m.RejectHint' ≤ uint.Z m.Index' ∧
        (∀ t0, plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) (W64 1) = some t0 →
          uint.Z t0 ≤ 1)))
    -- (2026-11-12, trace-check implementation step 3) no transferee at a traced node
    -- (`raft.Step.spec`'s premise, `stepLeader.spec`'s)
    (Hltr : m.Type' = MsgAppResp → s.gh.tr ≠ none → s.lt = W64 0)
    -- (antithesis parity B1, option (b)) a transferee acknowledging the last index recorded in
    -- `NGhost.xt` (`raft.Step` records it before the step; `stepLeader`'s premise)
    (Hxta : s.role = .leader → m.Term' = s.term → m.Reject' = false → m.From' = s.lt →
      m.Index' = logLast s.logst → (s.gh.xt !! (m.From', s.term)).isSome)
    -- (2026-11-30, #66 tier 2, T2 stage 2) a rejection or a non-zero acceptance recorded in
    -- `NGhost.ak` (`raft.Step` records it before the step; `stepLeader`'s premise)
    (Hak : s.role = .leader → m.Term' = s.term → m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) →
      (s.gh.ak !! (m.From', s.term)).isSome)
    -- (2026-12-13, W02 `hBF` stage 3) the sender recorded (`raft.Step.spec`'s `PeRec`; `stepLeader`'s premise)
    (Hpe : PeRec id m s) :
    m.Type' = MsgAppResp →
    m.To' = id →
    m.Term' ≠ W64 0 →
    m.Term' = s.term →
    m.From' ≠ W64 0 →
    (m.Reject' = true → m.From' ≠ id) →
    NStateWf s →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgIn ml DFrac.discard ⟨m, ents, sn, ctx, rs⟩ ∗
        -- (2026-11-10, Q8 stage 1 slice 11) the caller's resource and `Step`'s gates
        "HG" ∷ R.G ∗ "Hgates" ∷ stepGates c r id s m ents sn ctx rs R nc }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s' ∗
        -- (Q8 stage 1 slice 13) the end state on the path (`StepEndG`, `LemmasStepGates.lean`)
        "%Hend" ∷ ⌜StepEndG c id m ents ctx s s'⌝ ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜∃ recv, (∀ m' ∈ recv, m' = absMsg .appResp m ents) ∧
            StepCD c id B m s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        "%Hframe" ∷ ⌜NetFrame s s'⌝ ∗
        "%Hterm" ∷ ⌜TermStep m s s'⌝ ∗
        -- (2026-11-11, slice 30c, plan Q30 (a)) guarded: on an accepted response that reaches
        -- `maybeCommit` the step ends past its gate (`stepLeader.spec`'s guard)
        "HG" ∷ stepOutG c m s R s'.outbox }} := by
  intro Hty Hto Hterm Hteq Hfnz Hrej Hwf
  have Hty3 : m.Type' = MsgBeat ∨ m.Type' = MsgAppResp ∨ m.Type' = MsgHeartbeatResp ∨
    m.Type' = MsgCheckQuorum :=
    .inr (.inl Hty)
  wp_start as H
  iNamed H
  icases msgPtsC_nn _ _ _ _ _ $$ Hm with ⟨%Hnn, Hm⟩
  wp_auto
  rw [decide_eq_false Hnn]
  wp_auto
  wp_recv_gate_ns
  try wp_auto
  wp_get _Q
  rw [decide_eq_false Hterm]
  wp_auto
  wp_drive _Q
  rw [decide_eq_false (show ¬ (uint.Z s.term < uint.Z m.Term') by rw [Hteq]; omega)]
  wp_auto
  wp_drive _Q
  rw [decide_eq_false (show ¬ (uint.Z m.Term' < uint.Z s.term) by rw [Hteq]; omega)]
  wp_auto
  -- the type switch: none of its four cases, so `r.step(m)`
  wp_drive _Q
  -- the preamble did not step down (the current term)
  have hnbf : ¬ PreBF m s := PreBF.of_le (by rw [Hteq]; exact Int.le_refl _)
  imod preGate_nobf c r id s m _ _ (.inr (by rw [Hteq]; exact Int.le_refl _)) hnbf $$ Hgpre HG with HG
  wp_apply raft.wp_load_stepC $$ Hphys as Hphys
  rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
  have Hsnap0 : ∀ (P : IProp GF), ⊢ (⌜m.Type' = MsgSnap⌝ -∗ P : IProp GF) := fun P => by
    iintro %Hc; exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne)
  cases Hrole : s.role
  · -- Follower: no `MsgAppResp` arm
    simp only [stepFuncOf]
    ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
    · iapply rcvSrc_ne; notsnap_tac
    gates_fol
    wp_apply _P.stepFollower c ∅ r id s ml m ents sn rs (zero_val _) ctx R.G1 R.GE
        (.inr (.inr (.inr (.inr (.inl Hty3)))))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne)) (by intro Hc; first | (exfalso; rcases Hc with Hc | Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne)) | (exfalso; rcases Hc with Hc | Hc | Hc <;> simp_all [MsgApp, MsgHeartbeat, MsgSnap]) | simp_all [becomeFollower, resetTo, resetTo0])
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by exfalso; rcases Hc with Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
      (by notfwd_tac) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [$Hphys Hm $Hsrc0 $HG $Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
    ihave HG := stepOut_or R _ _ $$ HGo
    ihave HG := stepOutG_of_not c m s R (CandHooked.of_ne (by rw [Hty]; w32_ne))
      (fun h => absurd (Hrole.symm.trans h.2.2.2.1) (by decide)) $$ HG
    obtain ⟨rfl, rfl, Hs1⟩ := followerStepResult_noop _ _ _ _ _ _ _ _ Hty3 Hres
    rw [Hs1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s
    iframe Hphys HG
    ipureintro
    exact ⟨by end_nobf, Hwf, ⟨[], fun _ Hin => absurd Hin List.not_mem_nil, StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl,
      keep_frame rfl rfl rfl rfl rfl⟩
  · -- Candidate: no `MsgAppResp` arm either
    simp only [stepFuncOf]
    ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
    · iapply rcvSrc_ne; notsnap_tac
    gates_cand
    wp_apply _P.stepCandidate c ∅ r id s ml m ents sn rs (zero_val _) ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 0
        (.inr (.inr (.inr (.inr (.inl Hty3)))))
        (fun _ => ⟨Hteq, Hterm⟩)
        (.inl Hrole)
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
      Hgok.1 Hgok.2.2.1 Hgok.2.1 $$ [$Hphys $Hrc00 Hm $Hsrc0 $HG $Hcg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
    ihave HG := stepOut_or R _ _ $$ HGo
    ihave HG := stepOutG_of_not c m s R (CandHooked.of_ne (by rw [Hty]; w32_ne))
      (fun h => absurd (Hrole.symm.trans h.2.2.2.1) (by decide)) $$ HG
    obtain ⟨rfl, rfl, Hs1⟩ := candidateStepResult_noop _ _ _ _ _ _ _ _ Hty3 Hres
    rw [Hs1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s
    iframe Hphys HG
    ipureintro
    exact ⟨by end_nobf, Hwf, ⟨[], fun _ Hin => absurd Hin List.not_mem_nil, StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl,
      keep_frame rfl rfl rfl rfl rfl⟩
  · -- Leader: the replication path
    simp only [stepFuncOf]
    imod (preceipt_zero (GF := GF)) with #Hrc00
    icases ownRaftPhysC_dom c r id s $$ Hphys with ⟨%Hpc, Hphys⟩
    gates_lead
    wp_apply _P.stepLeader c r id s ml m ents sn ctx rs 0 R.G1 R.GE R.Gp1 R.Gp2 R.Gc (.inr (.inr (.inr (.inl Hty)))) Hrole (by rw [Hwf.1, Hrole]) (by intro Hc; exfalso; first | (rcases Hc with Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne)) | (rcases Hc with Hc | Hc <;> simp_all [MsgBeat, MsgTransferLeader]))
        (fun _ => Hfnz)
        (fun Hc => by
          rcases Hc with Hc | ⟨-, Hc⟩
          · exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne)
          · exact Hrej Hc)
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ => Hlrd Hrole)
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ => Hack Hrole Hteq)
      (by p3_tac) Hgok.2.1 Hgok.2.2.2.1 Hgok.2.2.2.2 (by xtr_tac) (by ltr_tac) (by xs_tac) (by xtx_tac) (by xta_tac) (by aka_tac) (by pe_tac) $$ [$Hphys $Hrc00 Hm $HG $Hlg] as %err %s' %dropped ⟨Hphys, -, %Hres, Herrn, HGo⟩
    · isplitl [Hm]
      · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
      · iintro %Hc; exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne)
    ihave HG := stepOutG_leader c m s R _ _ _ _ (CandHooked.of_ne (by rw [Hty]; w32_ne))
      (fun h4 hl => h4.2.2 ⟨hl.1, hl.2.1, hl.2.2.2.2⟩) $$ HGo
    obtain ⟨rfl, Hwf', ⟨recv, Hrecv, Hstep⟩, Hft⟩ :=
      leader_appresp_step (B := B) c id s m ents ents dropped s' Hrole Hty Hto Hteq Hwf Hpc Hres
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s'
    iframe Hphys HG
    ipureintro
    exact ⟨by end_nobf, Hwf', ⟨recv, Hrecv, Hstep⟩, rfl, Hft⟩
  · -- PreCandidate (2026-10-04), as a candidate: no `MsgAppResp` arm either
    simp only [stepFuncOf]
    ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
    · iapply rcvSrc_ne; notsnap_tac
    gates_cand
    wp_apply _P.stepCandidate c ∅ r id s ml m ents sn rs (zero_val _) ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 0
        (.inr (.inr (.inr (.inr (.inl Hty3)))))
        (fun _ => ⟨Hteq, Hterm⟩)
        (.inr Hrole)
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun _ Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
      Hgok.1 Hgok.2.2.1 Hgok.2.1 $$ [$Hphys $Hrc00 Hm $Hsrc0 $HG $Hcg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
    ihave HG := stepOut_or R _ _ $$ HGo
    ihave HG := stepOutG_of_not c m s R (CandHooked.of_ne (by rw [Hty]; w32_ne))
      (fun h => absurd (Hrole.symm.trans h.2.2.2.1) (by decide)) $$ HG
    obtain ⟨rfl, rfl, Hs1⟩ := candidateStepResult_noop _ _ _ _ _ _ _ _ Hty3 Hres
    rw [Hs1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil %s
    iframe Hphys HG
    ipureintro
    exact ⟨by end_nobf, Hwf, ⟨[], fun _ Hin => absurd Hin List.not_mem_nil, StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl,
      keep_frame rfl rfl rfl rfl rfl⟩

end StepProof

end branches

end EtcdGrove
end Perennial

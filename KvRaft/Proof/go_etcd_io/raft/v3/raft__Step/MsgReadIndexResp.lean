-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/raft__Step/MsgReadIndexResp.lean` (etc/copy-part.py; rerun it, do not edit).
/- `Step`'s `MsgReadIndexResp` branch (2026-10-13, no Rocq counterpart): a leader's answer
to a request this node forwarded, carrying the request's entry (its context) and the read
index.

- `m.Term > r.Term`: the preamble steps down (`becomeFollower(m.Term, None)`, the type is
  not `fromLeader`), then `stepFollower` records a `ReadState` (`StepCF.higherTerm`,
  `StepCF.readState`);
- `m.Term < r.Term`: logged and dropped (`StepC.refl`);
- `m.Term = r.Term`: a follower records a `ReadState` (`StepCF.readState`); a candidate
  and a leader ignore it (`StepC.refl`).

Proof structure, not specification: only `Proof/raft__Step.lean` may import this module.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.raft__Step.MsgReadIndex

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

theorem followerStepResult_readIndexResp (c : CfgM) {scfg : CSLists} {c' : CfgM} (id : w64) (s : NState) (m : MessageM)
    (e : EntryM) (sv : SnapshotM) (dropped : Bool) (s' : NState)
    (cl : List w8) (Hty : m.Type' = MsgReadIndexResp)
    (H : FollowerStepResultC c scfg id s m [e] sv dropped s' c' cl) :
    c = c' ∧ dropped = false ∧ s' = addReadState s m.Index' e.Data' := by
  unfold FollowerStepResultC at H
  refine ⟨(FollowerStepResultC.cfg (by nonsnap Hty) H).symm, ?_⟩
  replace H := H.2
  simp only [Hty, MsgVoteResp, MsgProp, MsgApp, MsgHeartbeat, MsgBeat, MsgAppResp,
    MsgHeartbeatResp,MsgCheckQuorum, MsgSnap, MsgPreVoteResp, MsgReadIndex, MsgReadIndexResp, W32] at H
  simpa using H

theorem toPState_addReadState (s : NState) (i : w64) (d : List w8) (Hr : s.role ≠ .leader) :
    toPState (addReadState s i d) =
      { toPState s with rd := { (toPState s).rd with
          states := (toPState s).rd.states ++ [⟨i, d⟩] } } := by
  simp [addReadState, toPState, Hr, rdNL]
  try exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem raft.Step.wp_proofMsgReadIndexResp {nc : Bool} (_P : raft.Step.Postulates (GF := GF) (hG := hG))
    (_Q : raft.Step.ReplPbPostulates (GF := GF) (hG := hG))
    (c : CfgM) (r : Loc) (id : w64) (s : NState) (ml : Loc) (m : MessageM)
    (sn : Option SnapshotM) (ctx : List w8) (rs : List Loc)
    (e : EntryM) (R : StepG GF) :
    m.Type' = MsgReadIndexResp →
    m.To' = id →
    m.Term' ≠ W64 0 →
    m.From' ≠ id →
    NStateWf s →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s ∗
        "Hm" ∷ msgIn ml DFrac.discard ⟨m, [e], sn, ctx, rs⟩ ∗
        -- (2026-11-10, Q8 stage 1 slice 11) the caller's resource and `Step`'s gates
        "HG" ∷ R.G ∗ "Hgates" ∷ stepGates c r id s m [e] sn ctx rs R nc }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface) (s' : NState), RET #err;
        "Hphys" ∷ ownRaftPhysCV c c.voters r id s' ∗
        -- (#33 parity B1) the end state on the path (`StepEndG`): the role's step function's result
        "%Hend" ∷ ⌜StepEndG c id m [e] ctx s s'⌝ ∗
        "%Hwf'" ∷ ⌜NStateWf s'⌝ ∗
        "%Hrefines" ∷ ⌜∃ recv, (∀ m' ∈ recv, m' = absMsg .readIndexResp m [e] ctx) ∧
            StepCD c id B m s recv s'⌝ ∗
        "%Herr" ∷ ⌜err = interface.nil⌝ ∗
        "%Hframe" ∷ ⌜NetFrame s s'⌝ ∗
        "%Hterm" ∷ ⌜TermStep m s s'⌝ ∗
        "HG" ∷ stepOut R s'.outbox }} := by
  intro Hty Hto Hterm Hfid Hwf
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
  have Hsnap0 : ∀ (P : IProp GF), ⊢ (⌜m.Type' = MsgSnap⌝ -∗ P : IProp GF) := fun P => by
    iintro %Hc; exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne)
  have Hfl : fromLeader MsgType.readIndexResp = false := rfl
  have hnh : m.Type' ≠ MsgHup := by rw [Hty]; w32_ne
  have hnv : m.Type' ≠ MsgVote := by rw [Hty]; w32_ne
  by_cases Hgt : uint.Z s.term < uint.Z m.Term'
  · -- a step-down, then a follower's `ReadState`
    rw [decide_eq_true Hgt]
    wp_auto
    have hbf : PreBF m s := ⟨Hgt, by rw [Hty]; w32_ne, fun h => absurd h.1 (by rw [Hty]; w32_ne)⟩
    have hlead : preLead m = W64 0 := by
      unfold preLead
      rw [if_neg]
      rintro (h | h | h) <;> rw [Hty] at h <;> exact absurd h (by w32_ne)
    wp_drive _Q
    wp_raft_logC
    wp_drive _Q
    bf_gate
    wp_apply _P.becomeFollower c r id s m.Term' _ (R.G1 s.outbox) (by exact Int.le_of_lt Hgt) (fun _ => rfl) $$ [$Hphys $Hgb]
      as %pvs ⟨Hphys, HG⟩
    phys_idx HG
    wp_drive _Q
    wp_apply raft.wp_load_stepC $$ Hphys as Hphys
    rw [show ({ becomeFollower s m.Term' (W64 0) with prvals := pvs } : NState).stepfn =
      stepFuncOf .follower from rfl]
    simp only [stepFuncOf]
    ihave #Hsrc0 : rcvSrc (GF := GF) ({ becomeFollower s m.Term' (W64 0) with prvals := pvs } : NState).gh.sn m.Type' sn $$ []
    · iapply rcvSrc_ne; notsnap_tac
    gates_fol
    wp_apply _P.stepFollower c ∅ r id { becomeFollower s m.Term' (W64 0) with prvals := pvs }
        ml m [e] sn rs (zero_val _) ctx R.G1 R.GE
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl Hty)))))))))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne)) (by intro Hc; first | (exfalso; rcases Hc with Hc | Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne)) | (exfalso; rcases Hc with Hc | Hc | Hc <;> simp_all [MsgApp, MsgHeartbeat, MsgSnap]) | simp_all [becomeFollower, resetTo, resetTo0])
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        (fun Hc => by exfalso; rcases Hc with Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne))
        (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
      (by notfwd_tac) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [$Hphys Hm $Hsrc0 $HG $Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
    · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
    ihave HG := stepOut_or R _ _ $$ HGo
    have Hres0 := Hres
    obtain ⟨rfl, rfl, rfl⟩ := followerStepResult_readIndexResp _ _ _ _ _ _ _ _ _ Hty Hres
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Herrn with %Herrn
    subst Herrn
    wp_auto
    try phys_out
    iapply HΦ $$ %interface.nil
      %(addReadState { becomeFollower s m.Term' (W64 0) with prvals := pvs } m.Index' e.Data')
    iframe Hphys HG
    ipureintro
    have Hfr := stepdown_frame (m := m) (s := s)
      (s' := addReadState { becomeFollower s m.Term' (W64 0) with prvals := pvs } m.Index' e.Data')
      (by rw [Hty]; w32_ne) (Int.le_of_lt Hgt) rfl rfl rfl rfl rfl
    refine ⟨StepEndG.fn_bf hbf hlead hnh hnv pvs (StepFnEnd.follower rfl Hres0), ⟨rfl, rfl⟩, ⟨[absMsg .readIndexResp m [e] ctx] ++ [absMsg .readIndexResp m [e] ctx],
      by simp, StepCD.frame ?_ (by rframe)⟩, rfl, Hfr.1, Hfr.2⟩
    rw [toPState_addReadState _ _ _ (by simp [becomeFollower]),
      toPState_prvals_nl (becomeFollower s m.Term' (W64 0)) pvs (by simp [becomeFollower]),
      toPState_becomeFollower]
    have Hst := StepCF.higherTerm (c := c) (id := id) (absMsg .readIndexResp m [e] ctx)
      (toPState s) Hgt Hto (fun h => by simp [absMsg, absMsgFrom, Hfl] at h)
    rw [show (if fromLeader (absMsg .readIndexResp m [e] ctx).ty then
        (absMsg .readIndexResp m [e] ctx).src else W64 0) = W64 0 by
      simp [absMsg, absMsgFrom, Hfl]] at Hst
    refine .trans _ _ _ _ _ Hst ?_
    exact StepCF.readState (absMsg .readIndexResp m [e] ctx) _ e rfl rfl
  · rw [decide_eq_false Hgt]
    wp_auto
    wp_drive _Q
    by_cases Hlt : uint.Z m.Term' < uint.Z s.term
    · -- stale: dropped
      rw [decide_eq_true Hlt]
      wp_auto
      -- `(r.checkQuorum || r.preVote) && (MsgHeartbeat || MsgApp)` is false whichever way the
      -- flags go: the condition is joined at `false` (`wp_join`), so the rest of the arm is
      -- verified once, not once per flag case
      wp_join (v := #false) at (If (If _ (Val #true) _) _ (Val #false)) with [Hphys r m Hm HG]
      · wp_drive _Q
        cq_split _Q
        -- where the type test ran, its last disjunct (`MsgApp`) is the value left
        all_goals first
          | wp_join_done
          | (isplitr
             · ipureintro; rw [decide_eq_false (by w32_ne)]
             iframe)
      try wp_auto
      wp_drive _Q
      wp_raft_logC
      ihave HG := stepOut_G0 R $$ HG
      try phys_out
      iapply HΦ $$ %interface.nil %s
      iframe Hphys HG
      ipureintro
      exact ⟨StepEndG.stale ⟨Hterm, Hlt⟩ (.inl rfl), Hwf, ⟨[], fun _ Hin => absurd Hin List.not_mem_nil, StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl,
        NetFrame.refl _, TermStep.refl _ _⟩
    · -- the current term
      have Hteq : m.Term' = s.term := by word
      rw [decide_eq_false Hlt]
      wp_auto
      wp_drive _Q
      -- the preamble did not step down (the current term)
      have hnbf : ¬ PreBF m s := PreBF.of_le (by rw [Hteq]; exact Int.le_refl _)
      have hns : ¬ StaleMsg s m := notStale_of_le (by rw [Hteq]; exact Int.le_refl _)
      imod preGate_nobf c r id s m _ _ (.inr (by rw [Hteq]; exact Int.le_refl _)) hnbf $$ Hgpre HG with HG
      wp_apply raft.wp_load_stepC $$ Hphys as Hphys
      rw [show s.stepfn = stepFuncOf s.role from Hwf.1]
      cases Hrole : s.role
      · -- Follower: a `ReadState`
        simp only [stepFuncOf]
        ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
        · iapply rcvSrc_ne; notsnap_tac
        gates_fol
        wp_apply _P.stepFollower c ∅ r id s ml m [e] sn rs (zero_val _) ctx R.G1 R.GE
            (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl Hty)))))))))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne)) (by intro Hc; first | (exfalso; rcases Hc with Hc | Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne)) | (exfalso; rcases Hc with Hc | Hc | Hc <;> simp_all [MsgApp, MsgHeartbeat, MsgSnap]) | simp_all [becomeFollower, resetTo, resetTo0])
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by exfalso; rcases Hc with Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
          (by notfwd_tac) Hgok.1 Hgok.2.1 (by xtr_tac) (by xs_tac) (by first | (intro h; simp [becomeFollower, resetTo, resetTo0] at h; done) | (intro h; rw [Hrole] at h; cases h) | (intro h; simp_all)) $$ [$Hphys Hm $Hsrc0 $HG $Hfg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
        · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
        ihave HG := stepOut_or R _ _ $$ HGo
        have Hend := StepEndG.fn_nobf (ctx := ctx) hnbf hns hnh hnv (StepFnEnd.follower Hrole Hres)
        obtain ⟨rfl, rfl, rfl⟩ := followerStepResult_readIndexResp _ _ _ _ _ _ _ _ _ Hty Hres
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Herrn with %Herrn
        subst Herrn
        wp_auto
        try phys_out
        iapply HΦ $$ %interface.nil %(addReadState s m.Index' e.Data')
        iframe Hphys HG
        ipureintro
        refine ⟨Hend, Hwf, ⟨[absMsg .readIndexResp m [e] ctx], by simp, StepCD.frame ?_ (by rframe)⟩, rfl,
          NetFrame.of_logst rfl, TermStep.of_term rfl (fun _ => Int.le_refl _)⟩
        rw [toPState_addReadState _ _ _ (by rw [Hrole]; decide)]
        exact StepCF.readState (absMsg .readIndexResp m [e] ctx) _ e rfl rfl
      · -- Candidate: ignored
        simp only [stepFuncOf]
        ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
        · iapply rcvSrc_ne; notsnap_tac
        gates_cand
        wp_apply _P.stepCandidate c ∅ r id s ml m [e] sn rs (zero_val _) ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 0
            (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl Hty)))))))))
            (fun Hc => by
              exfalso; rw [Hty] at Hc
              rcases Hc with Hc | Hc | Hc | Hc <;> exact absurd Hc (by w32_ne))
            (.inl Hrole)
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun _ Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
          Hgok.1 Hgok.2.2.1 Hgok.2.1 $$ [$Hphys $Hrc00 Hm $Hsrc0 $HG $Hcg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
        · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
        ihave HG := stepOut_or R _ _ $$ HGo
        have Hend := StepEndG.fn_nobf (ctx := ctx) hnbf hns hnh hnv (StepFnEnd.candidate (.inl Hrole) Hres)
        obtain ⟨rfl, rfl, Hs1⟩ := candidateStepResult_readIndex _ _ _ _ _ _ _ _ _ (.inr Hty) Hres
        subst s1
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Herrn with %Herrn
        subst Herrn
        wp_auto
        try phys_out
        iapply HΦ $$ %interface.nil %s
        iframe Hphys HG
        ipureintro
        exact ⟨Hend, Hwf, ⟨[], by simp, StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl, NetFrame.refl _, TermStep.refl _ _⟩
      · -- Leader: ignored (neither switch has it)
        simp only [stepFuncOf]
        imod (preceipt_zero (GF := GF)) with #Hrc00
        gates_lead
        wp_apply _P.stepLeader c r id s ml m [e] sn ctx rs 0 R.G1 R.GE R.Gp1 R.Gp2 R.Gc
            (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl Hty))))))))))
            Hrole (by rw [Hwf.1, Hrole]) (by intro Hc; exfalso; first | (rcases Hc with Hc | Hc <;> rw [Hty] at Hc <;> exact absurd Hc (by w32_ne)) | (rcases Hc with Hc | Hc <;> simp_all [MsgBeat, MsgTransferLeader]))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by
              exfalso; rw [Hty] at Hc
              rcases Hc with Hc | ⟨Hc, -⟩ <;> exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by exfalso; rw [Hty] at Hc; rcases Hc with Hc | Hc | Hc <;> exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
          (by p3_tac) Hgok.2.1 Hgok.2.2.2.1 Hgok.2.2.2.2 (by xtr_tac) (by ltr_tac) (by xs_tac) (by xtx_tac) (by xta_tac) (by aka_tac) (by pe_tac) $$ [$Hphys $Hrc00 Hm $HG $Hlg] as %err %s' %dropped ⟨Hphys, -, %Hres, Herrn, HGo⟩
        · isplitl [Hm]
          · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
          · iintro %Hc; exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne)
        ihave HG := stepOut_leader R _ _ _ _ $$ HGo
        have Hend := StepEndG.fn_nobf (ctx := ctx) hnbf hns hnh hnv (StepFnEnd.leader Hrole Hres)
        unfold LeaderStepResultC at Hres
        rw [ite_eq_right (by rw [Hty]; w32_ne)] at Hres
        obtain ⟨rfl, Hres⟩ := Hres
        unfold LeaderNonpropResultC at Hres
        rcases Hres with ⟨-, Hs'⟩ | ⟨Hc, -⟩ | ⟨Hc, -⟩ | ⟨Hc, -⟩ | ⟨Hc, -⟩ | ⟨Hc6, -⟩ | ⟨Hc7, -⟩
        rotate_right
        · exfalso; first | (rw [Hty] at Hc7; exact absurd Hc7 (by w32_ne)) | (rcases Hty with h' | h' <;> rw [h'] at Hc7 <;> exact absurd Hc7 (by w32_ne)) | exact absurd Hc7 (by w32_ne)
        rotate_right
        · exfalso
          rcases Hc6 with h6 | h6 | h6 | h6 | h6 <;> rw [Hty] at h6 <;> exact absurd h6 (by w32_ne)
        all_goals try (exfalso; rw [Hty] at Hc; exact absurd Hc (by w32_ne))
        subst s'
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Herrn with %Herrn
        subst Herrn
        wp_auto
        try phys_out
        iapply HΦ $$ %interface.nil %s
        iframe Hphys HG
        ipureintro
        exact ⟨Hend, Hwf, ⟨[], by simp, StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl, NetFrame.refl _, TermStep.refl _ _⟩
      · -- PreCandidate: ignored
        simp only [stepFuncOf]
        ihave #Hsrc0 : rcvSrc (GF := GF) s.gh.sn m.Type' sn $$ []
        · iapply rcvSrc_ne; notsnap_tac
        gates_cand
        wp_apply _P.stepCandidate c ∅ r id s ml m [e] sn rs (zero_val _) ctx R.G1 R.GE R.Gf R.Gb1 R.Gb2 0
            (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl Hty)))))))))
            (fun Hc => by
              exfalso; rw [Hty] at Hc
              rcases Hc with Hc | Hc | Hc | Hc <;> exact absurd Hc (by w32_ne))
            (.inr Hrole)
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun _ Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
            (fun Hc => by rw [Hty] at Hc; exact absurd Hc (by w32_ne))
          Hgok.1 Hgok.2.2.1 Hgok.2.1 $$ [$Hphys $Hrc00 Hm $Hsrc0 $HG $Hcg] as %err %s1 %dropped %c1 ⟨Hphys, %Hres, Herrn, HGo⟩
        · iapply msgIn_nonprop (by rw [Hty]; w32_ne) $$ Hm
        ihave HG := stepOut_or R _ _ $$ HGo
        have Hend := StepEndG.fn_nobf (ctx := ctx) hnbf hns hnh hnv (StepFnEnd.candidate (.inr Hrole) Hres)
        obtain ⟨rfl, rfl, Hs1⟩ := candidateStepResult_readIndex _ _ _ _ _ _ _ _ _ (.inr Hty) Hres
        subst s1
        simp only [Bool.false_eq_true, ↓reduceIte]
        icases Herrn with %Herrn
        subst Herrn
        wp_auto
        try phys_out
        iapply HΦ $$ %interface.nil %s
        iframe Hphys HG
        ipureintro
        exact ⟨Hend, Hwf, ⟨[], by simp, StepCD.frame (.refl _) (RFrame.refl _)⟩, rfl, NetFrame.refl _, TermStep.refl _ _⟩

end StepProof

end branches

end EtcdGrove
end Perennial

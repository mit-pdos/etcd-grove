-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RawNode__StepAbs.lean` (etc/copy-part.py; rerun it, do not edit).
/-
#33 S4 (P-raft-3), `notes/antithesis-rawnode-design.md` §2.2, §2.7. **`RawNode.Step`, the
strengthened triple** (`RawNode.Step.absSpec`, `RawNodeAbsSpecs.lean`); the old spec is its corollary
(`RawNode.Step.spec_of_abs`, `RawNodeSpecOfAbs.lean`). The proof is `RawNode__Step.lean`'s, over
`ownRawNodeAt`:
- the two guards: in the scope neither returns early, a network type not being local (`IsLocalMsg`'s
  exact answer, `antStep_not_local`) and the sender, one of the static configuration's voters, having
  a `Progress` (`ownTrackerC_getD_nn`);
- `raft.Step` in the scope at the no-snapshot flag (`raft.Step.untracedNs`, `RaftStepNoSnap.lean`),
  whose post gives `StepEnd`, read through `toPState` as `RecvEnd` (`recvEnd_of_stepEnd_net`,
  `StepEndIp.lean`) at the harness's configuration (`RecvEnd.of_halves`), the in-progress boundary
  (`ipEnd_of_stepEnd`), and the scope kept (`RnScopeBasic.keep`: the read-index requests, `recvEnd_rd_pend`;
  no `MsgSnap` queued); outside it untraced as before (`raft.Step.untraced`), a `MsgSnap` too.

A sibling of the function's proof file, which `RawNode__Step.lean` applies.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.AkFrame
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetType
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetFrom
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsLocalMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsResponseMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsLocalMsgTarget
-- `Step.commit_mono`
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasP3bXw
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedRaftStep
public import RaftNoAx.Proof.go_etcd_io.raft.v3.RaftStepNoSnap
public import RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeAtScope
public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepEndIp
public import RaftNoAx.Proof.go_etcd_io.raft.v3.StepEndRole

@[expose] public section

-- Build speed: the unused-variables linter cost 3.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section pure
variable {k : NodeK}
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- No type of the harness's network is local (`IsLocalMsg`'s table). -/
theorem antStep_not_local {t : w32} (h : t ∈ antStepTypes) : t ∉ localMsgTypes := by
  unfold antStepTypes at h
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- No type of the harness's network is a snapshot. -/
theorem antStep_ne_snap {t : w32} (h : t ∈ antStepTypes) : t ≠ MsgSnap := by
  unfold antStepTypes at h
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every type of the harness's network is stamped. -/
theorem antStep_stamped {t : w32} (h : t ∈ antStepTypes) : ¬ UnstampedType t := by
  unfold antStepTypes at h
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  unfold UnstampedType
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every type of the harness's network has a protocol type. -/
theorem antStep_disj {t : w32} (h : t ∈ antStepTypes) :
    t = MsgApp ∨ t = MsgAppResp ∨ t = MsgVote ∨ t = MsgVoteResp ∨ t = MsgHeartbeat ∨
      t = MsgHeartbeatResp := by
  unfold antStepTypes at h
  simpa only [List.mem_cons, List.not_mem_nil, _root_.or_false] using h

theorem absMsg_ty_eq (ty : MsgType) (m : MessageM) (ents : List EntryM) (ctx : List w8) :
    (absMsg ty m ents ctx).ty = ty := by
  simp [absMsg, absMsgFrom, Msg.mkV]

theorem antStep_mtype {t : w32} (h : t ∈ antStepTypes) : ∃ ty, mtypeOf t = some ty := by
  unfold antStepTypes at h
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- A message of the harness's network types has no transfer reading. -/
theorem antStep_xmsg_none {st : MsgSt} (h : st.msg.Type' ∈ antStepTypes) : xmsgOf st = none := by
  unfold xmsgOf
  unfold antStepTypes at h
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
  rcases h with e | e | e | e | e | e <;>
    simp [e, MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp, MsgTimeoutNow,
      MsgTransferLeader]

-- (antithesis parity) `handleEnd_rd_pend`, `recvEnd_rd_pend`: `RawNodeAtScope.lean`'s

/-- (#44, antithesis forwarding) A normal entry is no conf change. -/
theorem noConfEnt_of_normal {e : EntryM} (h : e.Type' = EntryNormal) : ¬ IsConfEnt e := by
  have h' : ¬ (W32 0 = W32 1 ∨ W32 0 = W32 2) := by decide
  unfold IsConfEnt
  rw [h]
  exact h'

end pure

section ghost
variable {k : NodeK}
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- A tracked id's `Progress` pointer is not `nil` (under `P`, the id tracked): the lookup
`r.trk.Progress[i]` with its zero default. -/
theorem ownTrackerC_getD_nn (c : CfgM) (tv : tracker.ProgressTracker) (t : Trk) (i : w64)
    (P : Prop) (Hi : P → i ∈ c.ids) (Hdom : domSet t.prs = c.ids) :
    ownTrackerC (GF := GF) c tv t ⊢
      ⌜P → (t.prs !! i).getD (zero_val Loc) ≠ null⌝ ∗ ownTrackerC c tv t := by
  by_cases hp : P
  · obtain ⟨pr, Hpr⟩ : ∃ pr, t.prs !! i = some pr := by
      rw [← GMap.elem_of_dom, Hdom]; exact Hi hp
    iintro H
    icases ownTrackerC_lookup_same c tv t i pr Hpr $$ H with ⟨%p, %Hv, Hp, Hback⟩
    iunfold ownProgress at Hp
    icases Hp with ⟨%pv, Hpv, Hinfl, %Habs⟩
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hpv
    isplitr
    · ipureintro; intro _; rw [Hpr]; exact Hnn
    iapply Hback
    iunfold ownProgress
    iexists pv
    simp only [named]
    iframe Hpv Hinfl
    ipureintro; exact Habs
  · iintro H; iframe H; ipureintro; intro h; exact absurd h hp

/-- A `MsgApp`'s batch well formed after its `(LogTerm, Index)` (`AppPayloadOk`). -/
theorem isMessage_app_wf (γ : RaftNames) (m : MessageM) (ents : List EntryM) (ctx : List w8) :
    isMessage (GF := GF) γ (absMsg .app m ents ctx) ⊢
      ⌜PlogWf (entryID.mk m.LogTerm' m.Index') ents⌝ := by
  rw [isMessage_absMsg_ctx γ .app m ents ctx ⟨by decide, by decide⟩]
  unfold isMessage absMsg absMsgFrom
  iintro ⟨%Hpay, -⟩
  ipureintro; exact Hpay.1

end ghost

section proof
variable {k : NodeK}
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option hygiene false in
/-- A message `RawNode.Step` does not step: load the error it returns and refold
`ownRawNodeAt` unchanged (but for the pending-snapshot flag the postcondition raises for a
`MsgSnap`); in the scope this path is not taken (`scope_absurd`). -/
local macro "early_return" e:term : tactic => `(tactic| (
  try wp_auto
  ihave Hsc := rnScopeAt_keepOpt sc rs
    { rs with term := rs.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s s
    (fun _ _ H => H) rfl (hx := fun _ _ _ H => H) $$ Hsc
  iapply HΦ $$ %$e %rs.term %ps %ip
  isplitl
  · iapply ownRawNodeAt_intro γ rn id
      { rs with term := rs.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } ps qs ip sc
      s cf fp rnv sv hprev steps Hwf Hin Hasync Hdlen Hunp
      (fun h => Hsnap ⟨Hps' h.1, h.2⟩) Hstok Htrm Hstor Hpvoff
      Hrs_out Hrs_unst Hrs_clb Hrnfl
      (Hloan.step rs.term rfl (fun _ => ⟨.inl rfl, rfl, rfl, rfl, rfl, Int.le_refl _⟩)
        ⟨.inl rfl, Int.le_refl _⟩)
      Hsdt Hrole Hphs Hps Hip Hgtr Hglq
      $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist
        Hledger [Hdur] Hrntr Hsc Hdd
    · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) $$ Hdur
  isplitr
  · ipureintro
    refine ⟨Int.le_refl _, by rw [Htrm, Hpvoff.2.1]; exact Hpvoff.2.2.1, fun _ => ?_⟩
    split <;> omega
  ipureintro
  intro md hmd
  first
  | exact absurd (of_decide_eq_true Hb1.symm) (netTypesK_not_local (Hscp md hmd).1)
  -- (antithesis parity B1) a sender with no `Progress` (at non-voters on): the state unchanged
  | exact .inl ⟨rfl, rfl⟩))

set_option hygiene false in
/-- A premise of `raft.Step` about a type `RawNode.Step` does not take: vacuous. -/
local macro "not_net" : tactic => `(tactic| (intro h; first
  | (obtain h | h := h <;> (first | exact h.elim | (rw [h] at Hty; simp [netStepTypes,
  MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgHup,
  MsgPreVote, MsgPreVoteResp, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
  MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hty)))
  | (first | exact h.elim | (rw [h] at Hty; simp [netStepTypes,
  MsgApp, MsgAppResp, MsgVote, MsgVoteResp, MsgHeartbeat, MsgHeartbeatResp,MsgCheckQuorum, MsgHup,
  MsgPreVote, MsgPreVoteResp, MsgSnap, MsgBeat, MsgProp, MsgStorageAppendResp,
  MsgStorageApplyResp, MsgReadIndex, MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hty))))

set_option hygiene false in
/-- `raft.Step`'s message, credit and snapshot clause (the frame of both instances). -/
local macro "step_frame" : tactic => `(tactic| (
    simp only [HnP, ↓reduceIte, named]
    isplitr
    · iexact Hxfer
    isplitr
    · iexact Hf3
    isplitl [Hm Hmb]
    · isplitl [Hm Hmb]
      · ihave Hm := Hmb $$ Hm
        unfold msgInC
        iexists cm
        iframe Hm
        ipureintro
        refine ⟨Hcmod, Hccs, fun hs ht => ?_⟩
        have hs' : s.gh.sn.sz = true := by simp only [Bool.and_eq_true] at hs; exact hs.1
        rw [Hszl] at hs'
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs'
        exact Hcsz b hb ht
      isplitr
      · iempintro
      isplitr
      · ipureintro; not_net
      isplitr
      · ipureintro; intro _; exact Hok.resps
      isplitr
      · ipureintro; not_net
      imodintro
      iintro %ty %Hty' %Hne
      iapply Hmsg $$ %ty %Hty' %Hne
    isplitl [Hcred]
    · iexact Hcred))

set_option hygiene false in
/-- After `raft.Step` (either instance, the end state in the scope as `Hx`): `ownRawNodeAt` at the
end state; a snapshot's restore outside the scope, any other message's frame. -/
local macro "step_tail" : tactic => `(tactic| (
      icases ownRaftPhysC_sn _ rnv.raft' id s' $$ Hphys with ⟨%Hsn1, Hphys⟩
      have Hc := Href.commit_mono
      have Hmtc' : uint.Z m.Term' ≤ uint.Z s.gh.tc := by rw [← Hpvoff.2.1]; exact Hmtc
      have Htc0 := Hpvoff.2.2.1
      by_cases Hs : m.Type' = MsgSnap
      · -- a snapshot: outside the scope
        obtain rfl : sc = none := by
          cases sc with
          | none => rfl
          | some md => exact absurd Hs (netTypesK_ne_snap (Hscp md rfl).1)
        obtain ⟨⟨Ha, Hu, Hsd, Hsg, Hpre, Hgh, Hfl', Hap', Ht1, Ht2, Hpcs⟩, Hsl⟩ := Hsfr Hs
        have e2 := Hcc (fun h => by rw [Hs] at h; simp [MsgSnap, MsgStorageAppendResp] at h); subst c'
        icases ownRaftPhysC_inprogress_pos cf rnv.raft' id s' $$ Hphys with ⟨%Hip1, Hphys⟩
        icases Hsnap' $$ %Hs with ⟨%sv0, %scfg0, %Hp0, #Hm0, -, #Hloc0⟩
        obtain ⟨Hsn0, Hcl0, -⟩ := Hp0
        have Hsl0 := Hsl sv0 Hsn0
        ihave #Hincoming := restoredSnapSource_of_message γ id m sv0 scfg0
          (Hok.2.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr Hs))))) $$ Hm0
        ihave #Hhist' := restoredSnapHistory_step γ id Hsl0 $$ Hhist Hincoming
        imod restoreLedger_step γ id rs.sn scfg0
          (Hok.2.2.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr Hs))))) Href.voteLe.1 Hsl0 Href.commit_mono Href.snapQueue $$ Hledger Hm0 with Hledger'
        ihave #Hsloc' : snapLocOk γ id s'.logst.snap $$ []
        · rcases Hsl0 with ⟨-, h2, -, -⟩ | ⟨-, -, h2, -, hcm, hnm, -⟩
          · rw [h2]; iexact Hsloc
          · rw [h2]; iapply (snapLocOk_some γ id (snapId sv0)).2
            -- (2026-11-26, #33 parity B1) past the bootstrap log (`isMessage_snap_bootTerm`)
            ihave %Hl2 := isMessage_snap_bootTerm γ (absSnap m sv0 scfg0) rfl $$ [Hm0]
            · iapply isMessageC_isMessage γ _ $$ Hm0
            isplitr
            · isplitr
              · rw [show (snapId sv0).index' = sv0.Metadata'.Index' from rfl]; iexact Hloc0
              ipureintro; show _ < uint.Z sv0.Metadata'.Index'
              refine Int.lt_of_not_ge fun Hge => hnm ?_
              show plogTermAt s.logst.prev (s.logst.sents ++ s.logst.uents) sv0.Metadata'.Index' =
                some sv0.Metadata'.Term'
              rw [Hbt0 _ hcm (by omega)]; exact Hl2 Hge
            iexact Hincoming
        obtain ⟨fp', ds', Hmd, Hfp'⟩ := RNMode.stepOut_snap Href Hs
        ihave Hghost : ownStepGhost γ (rs.mode.toG ⟨rs.capplied, gc, fp', ds'⟩) cf id s' $$ [Hghost]
        · rw [← Hmd]; iexact Hghost
        have HnT : m.Type' ≠ MsgTimeoutNow := by rw [Hs]; simp [MsgSnap, MsgTimeoutNow]
        have Ht3' : m.Type' ≠ MsgPreVoteResp → uint.Z s'.term ≤ max (uint.Z s.term) (uint.Z m.Term') +
            (if m.Type' = MsgTimeoutNow then 1 else 0) := by
          intro _; rw [ite_eq_right HnT]; omega
        have Hle : uint.Z s'.term ≤ uint.Z s.gh.tc := by
          have := Int.max_le.2 ⟨Htc0, Hmtc'⟩; omega
        ihave #HG2 := isMessage_snap_leadFull γ m sv0 scfg0 $$ [Hm0]
        · iapply isMessageC_isMessage γ _ $$ Hm0
        ihave #Hstr' : ackInv γ
            { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s' $$ []
        · iapply ackInv_snap γ rfl Hstok Ht1 Hsd Hsl0 Hrel Hpr.1 $$ Hstrecs HG2
        have Hsdt' : SdtTie rs s' := Hsdt.snap Hdag Hsl0
        iclear Hrntr Hsc
        ihave Hrntr := rnTrace_none (GF := GF) γ rnv.raft' id cf rs.delivered s'
          (by rw [Hgh]; exact Hgtr.trans HtrG)
        ihave Hsc : rnScopeAt (GF := GF) γ id none
            { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s' $$ []
        · unfold rnScopeAt; iempintro
        wp_auto
        -- (session bp6) a boot-pending node stays one (`RoleUp`; a pending snapshot is `BootFol`'s)
        icases ownRawNode_bootPendR γ rs gc fp' ds' cf rnv.raft' id s'
            (fun hd hb => BootPendR.pre_step ((Hcftie hd).2.2 hb) rfl Hpcs.2.2 Hc) $$ Hphys Hghost
          with ⟨%Hbpd, Hphys, Hghost⟩
        iapply HΦ $$ %err %s'.term
          %(toRState { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } fp' s' gc)
          %(uint.nat s'.logst.inprogress - 1)
        isplitl
        · iapply ownRawNodeAt_intro γ rn id
              { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) }
              (toRState { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } fp' s' gc)
              qs (uint.nat s'.logst.inprogress - 1) none s' cf fp'
              rnv sv hprev steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbpd hd hb) Hwf' Hin
              Hasync (by rw [Ha]; exact Hdlen) (by rw [Hu]; exact Hunp)
              (fun h => by have h1 := h.1; simp [Hs] at h1)
              (stepsOk_mono_st s s' _ Ht1 Hsd Hc Ha (tc_le_of_gh Hgh) Hstok) rfl
              (by rw [Hsg]; exact ⟨Hstor.1, by rw [Hsn1.2, Hgh, ← Hns0.2]; exact Hstor.2⟩)
              ((Hpvoff.step rfl rfl Hpre Hgh Hle Hpcs (by not_net)).fp_pc Hfp')
              (by rw [Hgh]; exact Hrs_out) (by rw [Hgh]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc)
              (RNFl.keep Hrnfl Hfl' (by rw [Hap']; exact Int.le_refl _) Ha)
              (Hloan.step s'.term Hgh (fun _ => ⟨by
                  rcases Hsl0 with ⟨-, h2, -, -⟩ | ⟨-, -, h2, -, h3, -⟩
                  · exact .inl h2
                  · exact .inr ⟨_, h2, h3, by simp [Hs]⟩, Hfl', Hsd, Hu, Ha, Hc⟩)
                  ⟨by
                    rcases Hsl0 with ⟨-, h2, -, -⟩ | ⟨-, -, h2, -, h3, -⟩
                    · exact .inl h2
                    · refine .inr ⟨_, h2, h3, ?_⟩
                      have := uint_Z_nonneg s.logst.applying; rw [Hdlen]; omega, Hc⟩)
              Hsdt' Hrole
              (Hphs.snapStep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hsl0
                (fun l hl => (Hloan.2.2.1 l hl).2.2.1)) rfl (by omega)
              (by rw [Hgh]; exact Hgtr) (by rw [Hgh]; exact Hglq)
              $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc'
                Hhist' Hledger' [Hdur] Hrntr Hsc Hdd
          · -- (2026-12-01, #66 T3b) the restore's drop witness (`durTie_snap`)
            ihave #HGc := isMessage_snap_cert γ m sv0 scfg0 $$ [Hm0]
            · iapply isMessageC_isMessage γ _ $$ Hm0
            have Hto : m.To' = id := NetMsgOk.to_app_snap Hok (.inr Hs)
            ihave #Hf3s : snapF3 (GF := GF) γ id m sv0 $$ []
            · unfold snapF3
              rw [← Hto, ← msgF3_absSnap γ m sv0 sv0.Metadata'.ConfState'.lists]
              iapply Hf3 $$ %(absSnap m sv0 sv0.Metadata'.ConfState'.lists)
                %(Or.inr (Or.inr ⟨sv0, by rw [Hs]; exact mtypeOf_MsgSnap, Hsn0, rfl⟩))
            iapply durTie_snap γ (rs := rs) (rs' := { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) }) (s := s) (by rfl) (by rfl) Hsd Ht1 Hsl0 Hpr
              (snapCond_sip Hloan Hgh0.1.2.1) Hspv (fun l hl => (Hloan.2.2.1 l hl).2.2.1)
              Hphs.durTV.1 $$ Hdur HGc Hf3s
        isplitr
        · ipureintro
          rw [Htrm]
          exact ⟨Ht1, by rw [Hpvoff.2.1]; exact Hle, Ht3'⟩
        ipureintro; intro md h; cases h
      have e1 := Href.keep (by not_net) Hs (fun h => absurd h (by not_net)); subst e1
      have e2 := Hcc (fun h => absurd h (by not_net)); subst c'
      icases ownRaftPhysC_inprogress_pos cf rnv.raft' id s' $$ Hphys with ⟨%Hip1, Hphys⟩
      icases ownRaftPhysC_cq cf rnv.raft' id s' $$ Hphys with ⟨#Hcq1, Hphys⟩
      icombine Hcq0 Hcq1 gives %Hcqe
      have Hcq' : s'.cq = s.cq := by first | exact Hcqe.symm | exact Hcqe
      icases ownRaftPhysC_sdr cf rnv.raft' id s' $$ Hphys with ⟨#Hsd1, Hphys⟩
      icombine Hsd0 Hsd1 gives %Hsde
      have Hsdr' : s'.sdr = s.sdr := by first | exact Hsde.symm | exact Hsde
      have HfrX : NetFrame s { s' with gh := s.gh } ∧ s'.gh = { s.gh with xw := s'.gh.xw, xt := s'.gh.xt, xs := s'.gh.xs, xsrc := s'.gh.xsrc, ak := s'.gh.ak } := by
        by_cases hx : m.Type' = MsgTransferLeader ∨ (m.Type' = MsgAppResp ∧ m.From' ≠ id ∧ s.lt ≠ W64 0)
        · exact ⟨(Hxwf hx).1, (Hxwf hx).2.1⟩
        · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩, a8, -⟩ :=
            Hfr Hs (by not_net) (fun h => hx (.inl h)) (fun h => absurd h (by not_net))
              (fun h1 h2 => Classical.byContradiction fun h3 => hx (.inr ⟨h1, h2, h3⟩))
          exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, rfl, a9, a10⟩, by rw [a8]⟩
      obtain ⟨⟨Ha, Hsn, Hu, Hpv, Hsd, Hsg, Hpre, -, Hfl', Hap'⟩, Hgx⟩ := HfrX
      simp only at Ha Hsn Hu Hpv Hsd Hsg Hpre Hfl' Hap'
      have Hsneq : s'.gh.sn = s.gh.sn := by rw [Hgx]
      have Htceq : s'.gh.tc = s.gh.tc := by rw [Hgx]
      obtain ⟨Ht1, -, Ht3, Hip4, Ht5, Hpcs⟩ := Htm Hs
      have Ht3' : m.Type' ≠ MsgPreVoteResp → uint.Z s'.term ≤ max (uint.Z s.term) (uint.Z m.Term') +
          (if m.Type' = MsgTimeoutNow then 1 else 0) := by
        intro hpr
        by_cases h : m.Type' = MsgTimeoutNow
        · rw [ite_eq_left h]; exact Ht5 h
        · rw [ite_eq_right h]; have := Ht3 (by not_net) hpr h; omega
      have Hle : uint.Z s'.term ≤ uint.Z s.gh.tc := by
        by_cases hpr : m.Type' = MsgPreVoteResp
        · rcases (Hresp.2 hpr).1 with h | ⟨hp, h⟩
          · have := Int.max_le.2 ⟨Htc0, Hmtc'⟩; omega
          · have := Hpvoff.2.2.2.1 hp; omega
        · have h1 := Ht3' hpr
          by_cases h : m.Type' = MsgTimeoutNow
          · rw [ite_eq_left h] at h1
            have := Htn h; rw [Hpvoff.2.1, Htrm] at this; omega
          · rw [ite_eq_right h] at h1
            have := Int.max_le.2 ⟨Htc0, Hmtc'⟩; omega
      have Hstok' : StepsOk s' rs.steps :=
        stepsOk_mono_le s s' _ Ht1 ⟨Hpv, logStoreRec_stored Hsd⟩ Hc Ha (Int.le_of_eq (congrArg _ Htceq.symm)) Hstok
      ihave #Hstr' : ackInv γ
          { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s' $$ []
      · by_cases Happ : m.Type' = MsgApp
        · ihave #Hm' := Hmsg $$ %MsgType.app %(by rw [Happ]; exact mtypeOf_MsgApp) %(by decide)
          rw [isMessage_absMsg_ctx γ .app m ents ctx (And.intro (by decide) (by decide))]
          ihave #Hents := isMessage_app_leadFull γ m ents $$ Hm'
          iapply ackInv_app γ rfl Hstok Ht1 Hpv Hsn (logStoreRec_stored Hsd) (Htrc.1 Happ) Hrel Hpr.1
            $$ Hstrecs Hents
        · iapply ackInv_keep γ rfl Hstok Ht1 Hpv Hsn (logStoreRec_stored Hsd) (Hip4 Happ) $$ Hstrecs
      ihave #Hhist' := restoredSnapHistory_keep γ id Hsd $$ Hhist
      ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
        (by first | exact Href.voteLe.1 | exact Hcv.1.voteLe.1 | exact Hvr.1 | omega)
        (logStoreRec_ksn Hsd) (by first | exact Href.commit_mono | exact Hcv.commit | exact Hc) (by first | exact Href.snapQueue | exact Hcv.queue | exact Hcv.1.snapQueue) $$ Hledger
      ihave #Hsloc' : snapLocOk γ id s'.logst.snap $$ []
      · rw [Hsn]; iexact Hsloc
      -- in the scope: the exact effect, the in-progress boundary, the scope kept
      icases ownRaftPhysC_trkDoms cf rnv.raft' id s' $$ Hphys with ⟨%Hdom1, Hphys⟩
      icases ownStepGhost_leadNz γ _ cf id s' $$ Hghost with ⟨%Hlt', Hghost⟩
      have HX : ∀ md, sc = some md → ∀ x, xmsgOf ⟨m, ents, sn, ctx, rsp⟩ = some x →
          (x.ty = .timeoutNow ∧ TimeoutNowEndR id (toRState rs fp s gc) x
            (toRState { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } fp s' gc)) ∨
          (x.ty = .transferLeader ∧ TransferRecvEndR id (toRState rs fp s gc) x
            (toRState { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } fp s' gc)) := by
        intro md h x hx
        rw [Hgcs md h]
        obtain ⟨Hl, -⟩ := Hlift md h
        have Hcfe := (HCf md h).2.2
        unfold xmsgOf at hx
        by_cases e1 : m.Type' = MsgTimeoutNow
        · rw [if_pos e1] at hx
          obtain rfl := Option.some.inj hx
          exact .inl ⟨rfl, timeoutNowEndR_of_stepEnd Hl Hcfe e1
            (Hok.timeoutNow_term e1) rfl (Hx md h).2 Hsn ⟨rfl, rfl⟩
            (Hx md h).1⟩
        · rw [if_neg e1] at hx
          by_cases e2 : m.Type' = MsgTransferLeader
          · rw [if_pos e2] at hx
            obtain rfl := Option.some.inj hx
            exact .inr ⟨rfl, transferRecvEndR_of_stepEnd (fun _ => Hcfe) e2 Hdom0.2 (Hx md h).2 rfl rfl (Hx md h).1⟩
          · rw [if_neg e2] at hx; cases hx
      have Hlifted : ∀ md, sc = some md →
          (∀ ty, mtypeOf m.Type' = some ty → ∀ Adm,
            RecvEndR Adm rs.k id (toRState rs fp s gc) (absMsg ty m ents ctx)
              (toRState { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } fp s' gc)) ∧
          uint.nat s'.logst.inprogress - 1 = min ip (lcpLen (toPState s).log (toPState s').log) ∧
          (md.reads = false → s'.rd.pend = s.rd.pend ∧ (toPState s').rd.ro.pending = []) ∧
          ((toPState s').lead = (toPState s).lead ∨ (toPState s').lead = W64 0 ∨
            (toPState s').lead = m.From' ∨ ((toPState s').lead = id ∧ (toPState s').role = .leader)) := by
        intro md h
        rw [Hgcs md h]
        obtain ⟨Hl, -⟩ := Hlift md h
        obtain ⟨hnk, hst, -⟩ := Hscp md h
        obtain ⟨Hs0, -, -, -⟩ := Hscope md h
        have Hcfe := (HCf md h).2.2
        have hq := preCand_noQuorum_of (hsc0 md h).2.1 Hs0 Hcfe Hpre0
        have h0r : m.Type' = MsgReadIndex → m.Term' = W64 0 := fun e => Hok.readIndex_term e
        have HR := recvEnd_of_stepEnd_netK Hl hq hnk (fun hu => (Hok.2.1 hu).2.1) h0r
          (noSnapSent_of_noSnapL (Hx md h).2) (Hx md h).1
        have Hbk := (bkLog_of_stepEnd_netK Hl hnk (Hx md h).2 (Hx md h).1).1
        -- a message of no protocol reading: its transfer reading's end
        have HXn : mtypeOf m.Type' = none →
            (toPState s').rd.pend = (toPState s).rd.pend ∧
            ((toPState s).rd.ro.pending = [] → (toPState s').rd.ro.pending = []) ∧
            ((toPState s').lead = (toPState s).lead ∨ (toPState s').lead = W64 0) := by
          intro hmt
          have hxs : ∃ x, xmsgOf ⟨m, ents, sn, ctx, rsp⟩ = some x := by
            unfold xmsgOf
            rcases netTypesK_untyped hnk hmt with e | e
            · by_cases e1 : m.Type' = MsgTimeoutNow
              · rw [if_pos e1]; exact ⟨_, rfl⟩
              · rw [if_neg e1, if_pos e]; exact ⟨_, rfl⟩
            · rw [if_pos e]; exact ⟨_, rfl⟩
          obtain ⟨x, hx⟩ := hxs
          rcases HX md h x hx with ⟨-, H⟩ | ⟨-, H⟩
          · exact H.rd_lead
          · exact H.rd_lead
        refine ⟨fun ty hty Adm => recvEndR_of_bk (by rw [Hcfe]; exact HR ty hty) Hbk Hsn Hpv ⟨rfl, rfl⟩
            (by rw [absMsg_ty_eq]; exact (netTypesK_mtype hnk hty).1), ?_, fun hr => ?_, ?_⟩
        · have hlo : 1 ≤ uint.Z s.logst.inprogress := by
            have h1 := Hipf.1.1; have := uint_Z_nonneg s.logst.prev.index'; omega
          have hhi : uint.Z s.logst.inprogress ≤ ((s.logst.sents ++ s.logst.uents).length : Int) + 1 := by
            have h1 := Hipf.1.2; rw [Hp0 md h] at h1; rw [List.length_append]; push_cast; omega
          have := ipEnd_of_stepEnd_netK Hl hnk (Hx md h).2 Hwfa (Hp0 md h) hlo hhi (Hx md h).1
          rw [Hip, Nat.add_sub_cancel] at this
          exact this
        · obtain ⟨hpd, hp⟩ := Hs0.2.2.2.1 hr
          have hp' := (roEmpty_iff s).1 hp
          have hnr := (stepTypes_off hst).1 hr
          rw [← toPState_rd_pend s', ← toPState_rd_pend s]
          cases hmt : mtypeOf m.Type' with
          | some ty =>
            obtain ⟨r1, r2⟩ := netTypesK_mtype_rd hnk hmt hnr.1 hnr.2
            obtain ⟨p1, p2⟩ := netTypesK_mtype hnk hmt
            exact recvEnd_rd_nr (k := rs.k) (by rw [absMsg_ty_eq]; exact ⟨r1, r2, p1, p2⟩) (HR ty hmt)
              (by rw [toPState_rd_pend]; exact hpd) hp'
          | none =>
            obtain ⟨e1, e2, -⟩ := HXn hmt
            exact ⟨e1, e2 hp'⟩
        · cases hmt : mtypeOf m.Type' with
          | some ty =>
            have := recvEnd_lead (k := rs.k) (by rw [absMsg_ty_eq]; exact netTypesK_mtype hnk hmt) (HR ty hmt)
            rw [absMsg_src_eq] at this
            exact this
          | none =>
            rcases (HXn hmt).2.2 with e | e
            · exact .inl e
            · exact .inr (.inl e)
      have HroleF : ∀ md, sc = some md → RoleFn cf id s s' := fun md h =>
        roleFn_of_stepEnd (Hscp md h).1 Hdom0.2 (Hx md h).2 (Hx md h).1
      have Hxs : ∀ md, sc = some md → md.transfer = false → s'.gh.xs = s.gh.xs := fun md h ht => by
        have hx : m.Type' ≠ MsgTransferLeader := ((stepTypes_off (Hscp md h).2.1).2 ht).1
        obtain ⟨-, a8, -⟩ :=
          Hfr Hs (by not_net) hx (fun h => absurd h (by not_net)) (fun _ _ => Hlt0 md h ht)
        rw [a8]
      ihave Hsc := rnScopeAt_keepOpt sc rs
        { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } s s'
        (fun md h Hs0 => RnScope.step (hsc0 md h).2.1 Hs0 (Hscope md h).2.1 (HCf md h).1 (HCf md h).2.1
          (HCf md h).2.2 ⟨rfl, rfl, rfl⟩ Hpre Hcq'
          (fun hr => ⟨((Hlifted md h).2.2.1 hr).1, fun _ => ((Hlifted md h).2.2.1 hr).2⟩)
          (fun _ => ⟨Hpv, Hsn, (Hx md h).2⟩) (Hxs md h) (HroleF md h) Hdom0 Hdom1)
        Hsg (hfl := ⟨Hpre, Hcq', Hsdr'⟩)
        (hx := fun md h _ HX0 => by
          obtain ⟨hl0, hw0, ht0, hs0⟩ := HX0
          refine ⟨fun hnv => ?_, fun p hp => ?_, Hlt', fun f hf => ?_⟩
          · rcases (Hlifted md h).2.2.2 with e | e | e | ⟨e, hr⟩
            · rw [e]; exact hl0 hnv
            · exact .inl e
            · rw [e]; exact .inr ((Hscp md h).2.2.1 hnv)
            · rw [e]; right
              refine id_mem_of_roleFn (hsc0 md h).2.1 (Hscope md h).1 (Hscope md h).2.1 (HCf md h).1
                (HCf md h).2.1 (HroleF md h).2 Hdom0 (fun hf => ?_)
              rw [toPState_role, hf] at hr; cases hr
          · by_cases hx : m.Type' = MsgTransferLeader ∨ (m.Type' = MsgAppResp ∧ m.From' ≠ id ∧ s.lt ≠ W64 0)
            · obtain ⟨-, -, -, Hgrow, -⟩ := Hxwf hx
              rcases Hgrow p hp with hp' | ⟨rfl, hr, hl0'⟩
              · exact hw0 _ hp'
              · -- the forward's record: the follower's known leader, at its term (past `0`)
                have hld : (toPState s).lead = s.lead := toPState_lead_nonpre s (by rw [hr]; decide)
                refine ⟨fun hnv => ?_, ht0 (by rw [hld]; exact hl0')⟩
                rcases hl0 hnv with h' | h'
                · exact absurd (hld.symm.trans h') hl0'
                · rw [hld] at h'; exact h'
            · obtain ⟨-, a8, -⟩ :=
                Hfr Hs (by not_net) (fun h => hx (.inl h)) (fun h => absurd h (by not_net))
                  (fun h1 h2 => Classical.byContradiction fun h3 => hx (.inr ⟨h1, h2, h3⟩))
              rw [a8] at hp; exact hw0 p hp
          · -- (antithesis parity B1, transfer source) a sender recorded only of a transfer request,
            -- the request's own (`%Hxwframe`), which the scope's premise names
            by_cases hx : m.Type' = MsgTransferLeader ∨ (m.Type' = MsgAppResp ∧ m.From' ≠ id ∧ s.lt ≠ W64 0)
            · obtain ⟨-, -, -, -, Hsg, -⟩ := Hxwf hx
              rcases Hsg f hf with hf' | ⟨hty, rfl⟩
              · exact hs0 _ hf'
              · exact (Hscp md h).2.2.2 hty
            · obtain ⟨-, a8, -⟩ :=
                Hfr Hs (by not_net) (fun h => hx (.inl h)) (fun h => absurd h (by not_net))
                  (fun h1 h2 => Classical.byContradiction fun h3 => hx (.inr ⟨h1, h2, h3⟩))
              rw [a8] at hf; exact hs0 f hf) $$ Hsc
      iclear Hrntr
      ihave Hrntr := rnTrace_none (GF := GF) γ rnv.raft' id cf rs.delivered s'
        (by rw [Hgx]; exact Hgtr.trans HtrG)
      wp_auto
      -- (session bp6) a boot-pending node stays one (`RoleUp`)
      icases ownRawNode_bootPendR γ rs gc fp _ cf rnv.raft' id s'
          (fun hd hb => BootPendR.pre_step ((Hcftie hd).2.2 hb) rfl Hpcs.2.2 Hc) $$ Hphys Hghost
        with ⟨%Hbpd, Hphys, Hghost⟩
      iapply HΦ $$ %err %s'.term
        %(toRState { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } fp s' gc)
        %(uint.nat s'.logst.inprogress - 1)
      isplitl
      · iapply ownRawNodeAt_intro γ rn id
            { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) }
            (toRState { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } fp s' gc)
            qs (uint.nat s'.logst.inprogress - 1) sc s' cf fp
            rnv sv hprev steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbpd hd hb) Hwf' Hin
            Hasync (by rw [Ha]; exact Hdlen) (by rw [Hu]; exact Hunp)
            (fun h => by rw [Hsn]; exact Hsnap ⟨Hps' h.1, h.2⟩)
            Hstok' rfl (by rw [Hsg]; exact ⟨Hstor.1, by rw [Hsn1.2, Hsneq, ← Hns0.2]; exact Hstor.2⟩)
            (Hpvoff.step_gxw rfl rfl Hpre Hgx Hle Hpcs (by not_net))
            (by rw [Hgx]; exact Hrs_out) (by rw [Hgx]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc)
            (RNFl.keep Hrnfl Hfl' Hap' Ha)
            (Hloan.step_gxw s'.term Hgx (fun _ => ⟨.inl Hsn, Hfl', logStoreRec_stored Hsd, Hu, Ha, Hc⟩) ⟨Hsn, Hc⟩)
            (Hsdt.ofRec Hsn Hsd) Hrole
            (Hphs.keep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hsn (ip_of_step Hip4 Htrc))
            rfl (by omega)
            (by rw [Hgx]; exact Hgtr) (by rw [Hgx]; exact Hglq)
            $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc'
              Hhist' Hledger' [Hdur] Hrntr Hsc Hdd
        · -- (2026-12-01, #66 T3b) a truncation's drop witness (`durTie_app`)
          by_cases Happ : m.Type' = MsgApp
          · ihave #Hm' := Hmsg $$ %MsgType.app %(by rw [Happ]; exact mtypeOf_MsgApp) %(by decide)
            rw [isMessage_absMsg_ctx γ .app m ents ctx (And.intro (by decide) (by decide))]
            ihave #Hents := isMessage_app_leadFull γ m ents $$ Hm'
            have Hto : m.To' = id := NetMsgOk.to_app_snap Hok (.inl Happ)
            ihave #Hf3a : appF3 (GF := GF) γ id m ents $$ []
            · unfold appF3
              rw [← Hto, ← msgF3_absApp γ m ents ctx]
              iapply Hf3 $$ %(absMsg .app m ents ctx)
                %(Or.inr (Or.inl ⟨.app, by rw [Happ]; exact mtypeOf_MsgApp, by decide, rfl⟩))
            iapply durTie_app γ (rs := rs) (rs' := { rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) }) (s := s) (by rfl) (by rfl) Hsn Hpv (logStoreRec_stored Hsd) Ht1
              (Htrc.1 Happ) Hpr (snapCond_sip Hloan Hgh0.1.2.1) Hphs.durTV.1 $$ Hdur Hents Hf3a
          · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hsn Hpv (logStoreRec_stored Hsd)
              Ht1 (Hip4 Happ) (Htrc.2 Happ Hs) $$ Hdur
      isplitr
      · ipureintro
        rw [Htrm]
        exact ⟨Ht1, by rw [Hpvoff.2.1]; exact Hle, Ht3'⟩
      ipureintro
      intro md hmd
      subst Hps
      exact .inr ⟨(Hlifted md hmd).1, HX md hmd, (Hlifted md hmd).2.1⟩))

set_option hygiene false in
/-- A premise of `raft.Step` about another message type, at a proposal (`Hty : m.Type' = MsgProp`). -/
local macro "prop_ne" : tactic => `(tactic| (intro Hc; rw [Hty] at Hc; simp [MsgProp, MsgHup, MsgVote,
  MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat, MsgAppResp, MsgHeartbeatResp,
  MsgCheckQuorum, MsgSnap, MsgBeat, MsgStorageAppendResp, MsgStorageApplyResp, MsgReadIndex,
  MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow,
  MsgTransferLeader] at Hc))

set_option maxHeartbeats 1000000 in
/-- **`RawNode.Step`, strengthened** (`RawNode.Step.absSpec`). -/
theorem RawNode.Step.wp_proofAbs
    (wp_IsResponseMsg : IsResponseMsg.spec (GF := GF) (hG := hG))
    (wp_IsLocalMsg : IsLocalMsg.spec (GF := GF) (hG := hG))
    (wp_IsLocalMsgTarget : IsLocalMsgTarget.spec (GF := GF) (hG := hG))
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG)) :
    RawNode.Step.absSpec (GF := GF) (hG := hG) := by
  have wp_raft_StepNs := raft.Step.untracedNs wp_raft_Step
  have wp_raft_Step := raft.Step.untraced wp_raft_Step
  intro sc hsc0 γ rn id rs ps qs ip ml st Hok1 Hscp0 Hmtc Htn Hflw HtrG
  rcases st with ⟨m, ents, sn, ctx, rsp⟩
  simp only at Hok1 Hscp0 Hmtc Htn ⊢
  rcases Hok1 with Hok | ⟨Hpp, Hfw⟩
  -- (#44, antithesis forwarding) a forwarded proposal (`RawNode.Step.wp_absProp`'s script)
  case inr =>
    obtain ⟨Hty, Ht0, Hne, Hlen, Hnorm, Hnors⟩ := Hpp
    simp only at Hty Ht0 Hne Hlen Hnorm Hnors
    obtain ⟨md1, hmd1, -⟩ := Hfw
    have HnS : m.Type' ≠ MsgSnap := by prop_ne
    have HnRI : m.Type' ≠ MsgReadIndex := by prop_ne
    have Hty0 : 0 ≤ sint.Z m.Type' := by rw [Hty]; decide
    have Hps' : (rs.psnap || decide (m.Type' = MsgSnap)) = false → rs.psnap = false :=
      fun h => (Bool.or_eq_false_iff.1 h).1
    have hnc : ∀ e ∈ ents, ¬ IsConfEnt e := fun e he => noConfEnt_of_normal (Hnorm e he)
    rw [if_pos Hty, if_neg HnRI,
      show stTks (GF := GF) γ ⟨m, ents, sn, ctx, rsp⟩ = iprop([∗list] e ∈ ents, entTk γ e) from by
        unfold stTks; exact if_pos Hty]
    wp_start as H
    iNamed H
    icases Hm with ⟨%cm, Hm, %Hcm⟩
    obtain ⟨Hcmod, Hccs, Hcsz⟩ := Hcm
    icases msgPtsCC_read (GF := GF) ml (needsCap m) cm Hccs $$ Hm with ⟨Hm, Hmb⟩
    rw [Hcmod]
    iNamed Hrn
    ihave #HI := isInitialized_access $$ Hpkg
    iNamed HI
    icases rnScopeAt_pureOpt sc rs s $$ Hsc with ⟨%Hscope, Hsc⟩
    icases ownRaftPhysC_precand cf rnv.raft' id s $$ Hphys with ⟨%Hpre0, Hphys⟩
    icases ownRaftPhysC_ipFacts cf rnv.raft' id s $$ Hphys with ⟨%Hipf, Hphys⟩
    icases ownRaftPhysC_trkDoms cf rnv.raft' id s $$ Hphys with ⟨%Hdom, Hphys⟩
    icases ownRaftPhysC_ackScope cf rnv.raft' id s $$ Hphys with ⟨%Hal0, Hphys⟩
    icases ownRaftPhysC_cq cf rnv.raft' id s $$ Hphys with ⟨#Hcq0, Hphys⟩
    icases ownRaftPhysC_sdr cf rnv.raft' id s $$ Hphys with ⟨#Hsd0, Hphys⟩
    icases ownStepGhost_followerVotes γ _ cf id s $$ Hghost with ⟨%Hfv, Hghost⟩
    icases ownStepGhost_cfgScope γ rs fp _ cf id s Hcftie $$ Hghost with ⟨%Hcfm, Hghost⟩
    have HCf : ∀ md, sc = some md → CfgScope γ cf ∧ cf.learners = ∅ ∧ rs.cfg.cfg = cf :=
      fun md h => cfgScope_ofMd (hsc0 md h).2.1 (Hscope md h).1 (Hscope md h).2.1 Hcfm
    -- (session bp6) in the scope the node is not boot-pending (`RnCfgIn`): the ghost configuration the tracker
    have Hgcs : ∀ md, sc = some md → gc = rs.cfg := fun md h =>
      RNTie.gc_eq Hcftie (Hscope md h).2.1.2.2.2.2 (Hscope md h).2.1.2.2.2.1
    have Hlift : ∀ md, sc = some md → LiftScopeK rs.k cf id s ∧ AckScope cf := fun md h => by
      obtain ⟨Hs, Hc, Hk, -⟩ := Hscope md h
      obtain ⟨HC, -, -⟩ := HCf md h
      exact ⟨liftScopeK_of (hsc0 md h).2.1 Hs Hc Hk HC Hpre0 Hfv Hdom.1 Hdom.2, Hal0 HC.2.1⟩
    have Hp0 : ∀ md, sc = some md → uint.Z s.logst.prev.index' = 0 := fun md h => by
      rw [((Hscope md h).1.2.2.2.2.1 (hsc0 md h).1).2.1]; rfl
    wp_auto_lc 1
    -- `IsLocalMsg(m.Type) && !IsLocalMsgTarget(m.From)`: a proposal is not local
    wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_IsLocalMsg _ Hty0 as %b1 %Hb1
    wp_if_destruct
    all_goals try (exfalso; rw [Hty] at Hb1; revert Hb1; decide)
    -- `IsResponseMsg(m.Type) && !IsLocalMsgTarget(m.From) && trk.Progress[m.From] == nil`
    wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_IsResponseMsg _ Hty0 as %b2 _
    wp_if_destruct
    all_goals try (wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
                   wp_apply wp_IsLocalMsgTarget m.From'; wp_if_destruct)
    all_goals try (
      icases ownRaftPhysC_tracker_same cf rnv.raft' id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
      icases ownTrackerC_progress_map cf tv _ $$ Htrk with ⟨#Hprs, %Hdom', Htrk⟩
      try wp_auto
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ _ m.From' _
        $$ Hprs with -
      ihave Hphys := Hback $$ %tv Htrkf Htrk
      wp_if_destruct)
    all_goals try early_return errStepPeer
    -- `rn.raft.Step(m)`, in the scope at the no-snapshot flag
    all_goals (
      try wp_auto
      icases ownRaftPhysC_preFacts cf rnv.raft' id s (Hpvoff.guard rs.capplied gc (ds := ds)) $$ Hphys with ⟨%Hpf, Hphys⟩
      icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hns0, Hphys⟩
      icases ownStepGhost_certLink γ _ cf id s $$ Hghost with ⟨#Hlink, Hghost⟩
      iunfold certLink at Hlink
      icases Hlink with ⟨-, -, %Hszl, -⟩
      icases rnScopeAt_capOpt hmd1 (hsc0 md1 hmd1).1 rs s $$ Hsc with ⟨#Hcap, Hsc⟩
      wp_apply wp_raft_StepNs cf _ γ _ id s ml m ents ctx sn rsp
        (by unfold StepMsg stepMsgTypes; rw [Hty]; simp)
        (by prop_ne) (by prop_ne)
        (by prop_ne) (by prop_ne)
        (by prop_ne) (by prop_ne)
        (by prop_ne) (by prop_ne)
        (by prop_ne) (by prop_ne)
        (by prop_ne)
        (fun _ => Ht0) (by prop_ne) (by prop_ne) (by prop_ne) (by prop_ne)
        (RestMsgOk.of_ne ⟨by prop_ne, by prop_ne, by prop_ne, by prop_ne, by prop_ne⟩) Hwf
        (GMode.Pre.of_facts Hpf (by prop_ne) (by prop_ne) (RNMode.toG_tie Hcftie)) (fun h => absurd h (by prop_ne))
        (by tr_none) (Hlift md1 hmd1).2 (PeRec.of_ne (by prop_ne) (by prop_ne))
        $$ [$Hphys $Hghost $Hlc1 Hm Hmb Htks Hcred]
      · simp only [named, if_pos Hty, if_neg HnRI]
        isplitr
        · iexact Hxfer
        isplitr
        · iexact Hf3
        isplitl [Hm Hmb Htks]
        · isplitl [Hm Hmb]
          · ihave Hm := Hmb $$ Hm
            unfold msgInC
            iexists cm
            iframe Hm
            ipureintro
            refine ⟨Hcmod, Hccs, fun hs ht => ?_⟩
            have hs' : s.gh.sn.sz = true := by simp only [Bool.and_eq_true] at hs; exact hs.1
            rw [Hszl] at hs'
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs'
            exact Hcsz b hb ht
          isplitl [Htks]
          · isplitr
            · iexists (ents.map fun _ => none)
              iapply ccEntsOk_normal ents Hnorm
            iexact Htks
          isplitr
          · ipureintro; intro _; exact ⟨Hne, Hlen⟩
          isplitr
          · ipureintro; intro _; exact Hnors
          isplitr
          · ipureintro; prop_ne
          imodintro
          iintro %ty %Hty' %Hne'
          iapply Hmsg $$ %ty %Hty' %Hne'
        isplitl [Hcred]
        · iexact Hcred
        isplitr
        · imodintro
          iintro %h
          exact absurd h HnS
        isplitr
        · iexact Hcap
        isplitr
        · ipureintro; exact Hp0 md1 hmd1
        · ipureintro; exact ((Hscope md1 hmd1).1.2.2.2.2.1 (hsc0 md1 hmd1).1).2.2.2
      iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hc', %Hloc, %_, %_, %Htm, %_, -, %Hslg, -,
        %Hend, -, %Hns', -⟩
      have Hx : ∀ md, sc = some md → StepEnd cf id m ents ctx s s' ∧ NoSnapL s'.outbox :=
        fun _ _ => ⟨Hend, Hns'⟩
      have Hc := Href.commit_mono
      have e1 := Href.keep (by prop_ne) (by prop_ne) (fun h => absurd h (by prop_ne)); subst e1
      have e2 := Hc' (by prop_ne); subst c'
      wp_auto
      obtain ⟨Hfr, Hap, -⟩ := Hloc.1 (fun h => absurd h (by prop_ne)) (.inl Hty)
      icases ownRaftPhysC_sn cf rnv.raft' id s' $$ Hphys with ⟨%Hsn1, Hphys⟩
      icases ownRaftPhysC_inprogress_pos cf rnv.raft' id s' $$ Hphys with ⟨%Hip1, Hphys⟩
      icases ownRaftPhysC_cq cf rnv.raft' id s' $$ Hphys with ⟨#Hcq1, Hphys⟩
      icombine Hcq0 Hcq1 gives %Hcqe
      have Hcq' : s'.cq = s.cq := by first | exact Hcqe.symm | exact Hcqe
      have Hap' := Hap (fun Hc => absurd Hc (by prop_ne))
      ihave #Hstr' := ackInv_keep (rs' := rs) γ rfl Hstok (by rw [Hfr.1]; exact Int.le_refl _)
        Hfr.2.2.2.2.1 Hfr.2.2.2.1 (logStoreRec_stored Hfr.2.2.2.2.2.1) Hfr.2.1 $$ Hstrecs
      -- the proposal's exact effect, the log only appended to
      have Hlifted : ∀ md, sc = some md →
          ProposeEnd cf id (toPState s) (absMsg .propose m ents ctx) (toPState s') ∧
            LogGrow s.logst s'.logst ∧ BkStep s s' := fun md h =>
        ⟨proposeEnd_of_stepEnd (Hlift md h).1.fn Hty Ht0 (noSnapSent_of_noSnapL (Hx md h).2) (Hx md h).1,
          logGrow_of_stepEnd_prop Hty Ht0 (Hx md h).1,
          bk_of_stepEnd_prop Hty Ht0 hnc (Hx md h).1⟩
      icases ownRaftPhysC_sdr cf rnv.raft' id s' $$ Hphys with ⟨#Hsd1, Hphys⟩
      icombine Hsd0 Hsd1 gives %Hsde
      have Hsdr' : s'.sdr = s.sdr := by first | exact Hsde.symm | exact Hsde
      icases ownRaftPhysC_trkDoms cf rnv.raft' id s' $$ Hphys with ⟨%Hdom1, Hphys⟩
      have Hrole' : s'.role = s.role := Hfr.2.2.2.2.2.2.2.2.2.1
      ihave Hsc := rnScopeAt_keepOpt sc rs rs s s'
        (fun md h Hs0 => by
          have hrd : s'.rd.pend = s.rd.pend := by
            rw [← toPState_rd_pend s', ← toPState_rd_pend s, proposeEnd_rd (Hlifted md h).1]
          exact RnScope.stepG (hsc0 md h).2.1 Hs0 (Hscope md h).2.1 (HCf md h).1 (HCf md h).2.1
            (HCf md h).2.2 ⟨rfl, rfl, rfl⟩ Hfr.2.2.2.2.2.2.2.1 Hcq'
            (fun _ => ⟨hrd, fun h0 => by rw [proposeEnd_rd (Hlifted md h).1]; exact h0⟩)
            (fun _ => ⟨Hfr.2.2.2.2.1, Hfr.2.2.2.1, (Hx md h).2⟩)
            (fun _ => by rw [Hfr.2.2.2.2.2.2.2.2.1])
            (fun hr => by
              have hr0 : s.role = .preCandidate := Hrole'.symm.trans hr
              rw [preCand_of_stepEnd_prop Hty Ht0 hr0 (Hx md h).1]
              exact .inl ⟨hr0, rfl, .inl rfl⟩)
            (fun h1 h2 => absurd (Hrole'.trans h1) h2) Hdom Hdom1)
        Hfr.2.2.2.2.2.2.1 (hfl := ⟨Hfr.2.2.2.2.2.2.2.1, Hcq', Hsdr'⟩)
        (hx := fun md h _ HX0 => XScopeOk.keep HX0
          ⟨proposeEnd_lead (Hlifted md h).1, by rw [Hfr.2.2.2.2.2.2.2.2.1], Hfr.1⟩
          (by rw [Hfr.2.2.2.2.2.2.2.2.1])) $$ Hsc
      ihave Hrntr := rnTrace_none (GF := GF) γ rnv.raft' id cf rs.delivered s'
        (by rw [LocalFrame.ns Hfr]; exact Hgtr.trans HtrG)
      have Hrs : ({ rs with term := s'.term, psnap := rs.psnap || decide (m.Type' = MsgSnap) } : RNState) =
          rs := by
        rw [Hfr.1, ← Htrm, decide_eq_false HnS, Bool.or_false]
      -- (session bp6) a boot-pending node stays one (the role kept: `LocalFrame`)
      icases ownRawNode_bootPendR γ rs gc fp _ cf rnv.raft' id s'
          (fun hd hb => BootPendR.local_step ((Hcftie hd).2.2 hb) rfl Hfr.2.2.2.2.2.2.2.2.2.1 Hc)
          $$ Hphys Hghost
        with ⟨%Hbpd, Hphys, Hghost⟩
      iapply HΦ $$ %err %s'.term %(toRState rs fp s' gc) %(uint.nat s'.logst.inprogress - 1)
      rw [Hrs]
      simp only [named]
      isplitl [Hrn Hphys Hghost Hsteps Hsteps_cap Hpend Hledger Hrntr Hsc Hdd]
      ihave #Hhist' := restoredSnapHistory_keep γ id Hfr.2.2.2.2.2.1 $$ Hhist
      ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
        (by first | exact Href.voteLe.1 | exact Hcv.1.voteLe.1 | exact Hvr.1 | omega)
        (logStoreRec_ksn Hfr.2.2.2.2.2.1) (by first | exact Href.commit_mono | exact Hcv.commit | exact Hc) (by first | exact Href.snapQueue | exact Hcv.queue | exact Hcv.1.snapQueue) $$ Hledger
      ihave #Hsloc' := snapLocOk_keep γ id (.inl Hfr.2.2.2.1) $$ Hsloc
      · iapply ownRawNodeAt_intro γ rn id rs (toRState rs fp s' gc) qs (uint.nat s'.logst.inprogress - 1) sc
          s' cf fp rnv sv hprev steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbpd hd hb)
          Hwf' Hin Hasync
          (by rw [Hap']; exact Hdlen) (by rw [Hfr.2.2.1]; exact Hunp)
          (by rw [Hfr.2.2.2.1]; exact Hsnap)
          (stepsOk_mono s s' _ Hfr.1 ⟨Hfr.2.2.2.2.1, (logStoreRec_stored Hfr.2.2.2.2.2.1)⟩ Hc Hap'
            (tc_le_of_gh Hfr.2.2.2.2.2.2.2.2.1) Hstok)
          (by rw [Hfr.1]; exact Htrm) (by rw [Hfr.2.2.2.2.2.2.1]; exact ⟨Hstor.1, by rw [Hsn1.2, Hfr.2.2.2.2.2.2.2.2.1, ← Hns0.2]; exact Hstor.2⟩)
          (Hpvoff.keep rfl rfl Hfr.2.2.2.2.2.2.2.1 Hfr.2.2.2.2.2.2.2.2.1 Hfr.1 Hfr.2.2.2.2.2.2.2.2.2.1 Hfr.2.2.2.1
            (PreGuardF.step (Htm (by prop_ne))))
          (by rw [Hfr.2.2.2.2.2.2.2.2.1]; exact Hrs_out) (by rw [Hfr.2.2.2.2.2.2.2.2.1]; exact Hrs_unst)
          (Int.le_trans Hrs_clb Hc)
          (RNFl.keep Hrnfl Hfr.2.2.2.2.2.2.2.2.2.2.1 Hfr.2.2.2.2.2.2.2.2.2.2.2 Hap')
          (Hloan.keep Hfr.2.2.2.2.2.2.2.2.1 Hfr.2.2.2.1 Hfr.2.2.2.2.2.2.2.2.2.2.1 (logStoreRec_stored Hfr.2.2.2.2.2.1) Hfr.2.2.1 Hap' Hc)
          (Hsdt.ofRec Hfr.2.2.2.1 Hfr.2.2.2.2.2.1) Hrole
          (Hphs.keep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hfr.2.2.2.1 (.inl Hfr.2.1)) rfl (by omega)
          (by rw [LocalFrame.ns Hfr]; exact Hgtr) (by rw [LocalFrame.ns Hfr]; exact Hglq)
          $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hrntr Hsc Hdd
        · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hfr.2.2.2.1 Hfr.2.2.2.2.1 (logStoreRec_stored Hfr.2.2.2.2.2.1) (by rw [Hfr.1]; exact Int.le_refl _) Hfr.2.1
            (Hslg.2 (by prop_ne) (by prop_ne)) $$ Hdur
      isplitr
      · ipureintro
        rw [Hfr.1, ← Htrm]
        refine ⟨Int.le_refl _, by rw [Htrm, Hpvoff.2.1]; exact Hpvoff.2.2.1, fun _ => ?_⟩
        split <;> omega
      ipureintro
      intro md hmd
      right
      refine ⟨fun ty hty Adm => ?_, fun x hx => ?_, ?_⟩
      · have hty' : ty = .propose := by
          rw [Hty, show mtypeOf MsgProp = some .propose from rfl] at hty
          exact (Option.some.inj hty).symm
        subst hty'
        rw [← Hps, Hgcs md hmd]
        exact recvEndR_of_prop (by simp [absMsg, absMsgFrom, Msg.mkV])
          (by simp [absMsg, absMsgFrom, Msg.mkV, Ht0])
          (by rw [(HCf md hmd).2.2]; exact (Hlifted md hmd).1) (Hlifted md hmd).2.2 Hfr.2.2.2.1
          Hfr.2.2.2.2.1 ⟨rfl, rfl⟩ (by simpa [absMsg, absMsgFrom, Msg.mkV] using hnc)
      · unfold xmsgOf at hx
        rw [if_neg (by prop_ne), if_neg (by prop_ne)] at hx
        cases hx
      · have Hg := (Hlifted md hmd).2.1
        have := ip_of_logGrow Hg (by
          have := Hipf.1.2; rw [Hp0 md hmd] at this; rw [List.length_append]; push_cast; omega)
        rw [Hip, Nat.add_sub_cancel] at this
        rw [← Hps]
        exact this)
  -- a message of the network (`NetMsgOk`): no proposal, its entries read-only and no tickets
  have HnP0 : m.Type' ≠ MsgProp := netStepTypes_ne_prop Hok.1
  rw [if_neg HnP0]
  have Hscp : ∀ md, sc = some md → m.Type' ∈ netTypesK ∧ m.Type' ∈ stepTypes md ∧
      (md.nonVoters = false → m.From' ∈ γ.reCfg) ∧
      (m.Type' = MsgTransferLeader → (γ.reAcks !! m.From').isSome) := fun md h => by
    obtain ⟨h1, -, h3, h4⟩ := Hscp0 md h
    obtain ⟨hs, -, -⟩ := hsc0 md h
    exact ⟨stepTypes_sub hs HnP0 h1, h1, h3, h4⟩
  have Hok0 := Hok
  obtain ⟨Hty, -⟩ := Hok0
  have Hty0 : 0 ≤ sint.Z m.Type' := netStepTypes_nonneg Hty
  have Hps' : (rs.psnap || decide (m.Type' = MsgSnap)) = false → rs.psnap = false :=
    fun h => (Bool.or_eq_false_iff.1 h).1
  wp_start as H
  iNamed H
  iclear Htks
  icases Hm with ⟨%cm, Hm, %Hcm⟩
  obtain ⟨Hcmod, Hccs, Hcsz⟩ := Hcm
  have hrd := msgPtsCC_readE (GF := GF) ml (needsCap m) cm Hccs DFrac.discard DFrac.discard
  rw [discard_op_discard] at hrd
  icases hrd $$ Hm with ⟨Hm, Hmb⟩
  rw [Hcmod]
  -- (W02 `hBF`, stage 2) a reply's sender recorded first (`PeRec`, `raft.Step`'s premise)
  ihave Hrn := ownRawNodeAt_peRec γ rn id rs ps qs ip sc ⟨m, ents, sn, ctx, rsp⟩ $$ Hreply Hrn
  iNamed Hrn
  ihave #HI := isInitialized_access $$ Hpkg
  iNamed HI
  -- the scope's facts at the start state
  icases rnScopeAt_pureOpt sc rs s $$ Hsc with ⟨%Hscope, Hsc⟩
  -- (antithesis parity B1, option (b)) at transfer off no transferee (no transfer request stepped,
  -- `XfOk`)
  icases ownRaftPhysC_xs_of_lt cf rnv.raft' id s $$ Hphys with ⟨%Hxsl, Hphys⟩
  have Hlt0 : ∀ md, sc = some md → md.transfer = false → s.lt = W64 0 := fun md h ht =>
    Classical.byContradiction fun hc =>
      absurd (Hxsl hc) (by rw [(Hscope md h).1.2.2.2.2.2.1 ht]; decide)
  icases ownRaftPhysC_precand cf rnv.raft' id s $$ Hphys with ⟨%Hpre0, Hphys⟩
  icases ownRaftPhysC_ipFacts cf rnv.raft' id s $$ Hphys with ⟨%Hipf, Hphys⟩
  icases ownRaftPhysC_trkDoms cf rnv.raft' id s $$ Hphys with ⟨%Hdom0, Hphys⟩
  icases ownRaftPhysC_ackScope cf rnv.raft' id s $$ Hphys with ⟨%Hal0, Hphys⟩
  icases ownRaftPhysC_cq cf rnv.raft' id s $$ Hphys with ⟨#Hcq0, Hphys⟩
  icases ownRaftPhysC_sdr cf rnv.raft' id s $$ Hphys with ⟨#Hsd0, Hphys⟩
  icases ownStepGhost_followerVotes γ _ cf id s $$ Hghost with ⟨%Hfv, Hghost⟩
  icases ownStepGhost_cfgScope γ rs fp _ cf id s Hcftie $$ Hghost with ⟨%Hcfm, Hghost⟩
  have HCf : ∀ md, sc = some md → CfgScope γ cf ∧ cf.learners = ∅ ∧ rs.cfg.cfg = cf := fun md h =>
    cfgScope_ofMd (hsc0 md h).2.1 (Hscope md h).1 (Hscope md h).2.1 Hcfm
  -- (session bp6) in the scope the node is not boot-pending (`RnCfgIn`): the ghost configuration the tracker
  have Hgcs : ∀ md, sc = some md → gc = rs.cfg := fun md h =>
    RNTie.gc_eq Hcftie (Hscope md h).2.1.2.2.2.2 (Hscope md h).2.1.2.2.2.1
  have Hlift : ∀ md, sc = some md → LiftScopeK rs.k cf id s ∧ AckScope cf := fun md h => by
    obtain ⟨Hs, Hc, Hk, -⟩ := Hscope md h
    obtain ⟨HC, -, -⟩ := HCf md h
    exact ⟨liftScopeK_of (hsc0 md h).2.1 Hs Hc Hk HC Hpre0 Hfv Hdom0.1 Hdom0.2, Hal0 HC.2.1⟩
  have Hp0 : ∀ md, sc = some md → uint.Z s.logst.prev.index' = 0 := fun md h => by
    rw [((Hscope md h).1.2.2.2.2.1 (hsc0 md h).1).2.1]; rfl
  ihave %Hwfa : ⌜m.Type' = MsgApp → PlogWf (entryID.mk m.LogTerm' m.Index') ents⌝ $$ []
  · by_cases Happ : m.Type' = MsgApp
    · ihave #Hm' := Hmsg $$ %MsgType.app %(by rw [Happ]; exact mtypeOf_MsgApp) %(by decide)
      ihave %Hw := isMessage_app_wf γ m ents ctx $$ Hm'
      ipureintro; exact fun _ => Hw
    · ipureintro; exact fun h => absurd h Happ
  wp_auto_lc 1
  -- `IsLocalMsg(m.Type) && !IsLocalMsgTarget(m.From)`
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  wp_apply wp_IsLocalMsg _ Hty0 as %b1 %Hb1
  wp_if_destruct
  all_goals try (wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
                 wp_apply wp_IsLocalMsgTarget m.From'; wp_if_destruct)
  all_goals try early_return errStepLocal
  -- `IsResponseMsg(m.Type) && !IsLocalMsgTarget(m.From) && trk.Progress[m.From] == nil`
  all_goals (wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
             wp_apply wp_IsResponseMsg _ Hty0 as %b2 _; wp_if_destruct)
  all_goals try (wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
                 wp_apply wp_IsLocalMsgTarget m.From'; wp_if_destruct)
  all_goals try (
    icases ownRaftPhysC_tracker_same cf rnv.raft' id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback⟩
    icases ownTrackerC_progress_map cf tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
    try wp_auto
    wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ _ m.From' _
      $$ Hprs with -
    ihave Hphys := Hback $$ %tv Htrkf Htrk
    wp_if_destruct)
  all_goals try early_return errStepPeer
  -- `rn.raft.Step(m)`
  all_goals (
      try wp_auto
      icases ownStepGhost_bootTerms γ _ cf id s $$ Hghost with ⟨%Hbt0, Hghost⟩
      icases ownStepGhost_term0 γ _ cf id s $$ Hghost
        with ⟨%Hb1t, Hghost⟩
      icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hns0, Hphys⟩
      ihave %Hsnp : ⌜m.Type' = MsgSnap → γ.reNoSnap = false⌝ $$ []
      · by_cases hty : m.Type' = MsgSnap
        · ihave ⟨%sv0, %scfg0, %Hp0, -⟩ := Hsnap $$ %hty
          ipureintro; exact fun _ => Hp0.2.2.2
        · ipureintro; exact fun h => absurd h hty
      icases ownStepGhost_nsLink γ _ cf id s $$ Hghost with ⟨%Hnl, Hghost⟩
      have Hnsm : m.Type' = MsgSnap → s.gh.ns = false := fun h => by
        rw [Hnl.1]; exact Hsnp h
      have HnP : m.Type' ≠ MsgProp := by not_net
      icases ownRaftPhysC_preFacts cf rnv.raft' id s (Hpvoff.guard rs.capplied gc (ds := ds)) $$ Hphys with ⟨%Hpf, Hphys⟩
      icases ownRaftPhysC_persistRel cf rnv.raft' id s $$ Hphys with ⟨%Hpr, Hphys⟩
      icases ownRaftPhysC_snapPrev cf rnv.raft' id s $$ Hphys with ⟨%Hspv, Hphys⟩
      icases ownRaftPhysC_gh cf rnv.raft' id s $$ Hphys with ⟨%Hgh0, Hphys⟩
      have Hrel := fun h => Hpr.2 (ack_snap_sip Hloan Hgh0.1.2.1 h)
      icases ownRaftPhysC_applying cf rnv.raft' id s $$ Hphys with ⟨%Hac0, Hphys⟩
      icases ownStepGhost_dlv_terms γ _ cf id s rs.delivered
        (by have := uint_Z_nonneg s.logst.applying; rw [Hdlen]; omega) Hac0 $$ Hdeliv Hghost
        with ⟨%Hdag, Hghost⟩
      icases ownStepGhost_certLink γ _ cf id s $$ Hghost with ⟨#Hlink, Hghost⟩
      iunfold certLink at Hlink
      icases Hlink with ⟨-, -, %Hszl, -⟩
      ihave #Hsnap' := Hsnap
      by_cases hsc : ∃ md, sc = some md
      · obtain ⟨md0, hmd0⟩ := hsc
        icases rnScopeAt_capOpt hmd0 (hsc0 md0 hmd0).1 rs s $$ Hsc with ⟨#Hcap, Hsc⟩
        wp_apply Hok.raftStep Hpvoff Htrm Hmtc Htn Hb1t (Hrnfl.1 Hflw)
            (wp_raft_StepNs cf _ γ _ id s ml m ents ctx sn rsp) Hwf
          (RNMode.pre_net Hpf (by not_net) (RNMode.toG_tie Hcftie)) Hnsm
          (by tr_none) (Hlift md0 hmd0).2 Hφ $$ [$Hphys $Hghost $Hlc1 Hm Hmb Hcred]
        · step_frame
          isplitr
          · imodintro
            iintro %h
            exact absurd h (netTypesK_ne_snap (Hscp md0 hmd0).1)
          isplitr
          · iexact Hcap
          isplitr
          · ipureintro; exact Hp0 md0 hmd0
          · ipureintro; exact ((Hscope md0 hmd0).1.2.2.2.2.1 (hsc0 md0 hmd0).1).2.2.2
        simp only [HnP]
        iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hcc, -, %Hfr, %Hxwf, %Htm, %Hresp,
          %Hsfr, %Htrc, -, %Hend, -, %Hns', -⟩
        have Hx : ∀ md, sc = some md → StepEnd cf id m ents ctx s s' ∧ NoSnapL s'.outbox :=
          fun _ _ => ⟨Hend, Hns'⟩
        step_tail
      · wp_apply Hok.raftStep Hpvoff Htrm Hmtc Htn Hb1t (Hrnfl.1 Hflw)
            (wp_raft_Step cf _ γ _ id s ml m ents ctx sn rsp) Hwf
          (RNMode.pre_net Hpf (by not_net) (RNMode.toG_tie Hcftie)) Hnsm
          (by tr_none) Hφ $$ [$Hphys $Hghost $Hlc1 Hm Hmb Hcred]
        · step_frame
          imodintro
          iintro %h
          icases Hsnap $$ %h with ⟨%sv0, %scfg0, %Hp0, #Hm0, #Hd0, -⟩
          iexists sv0, scfg0
          iframe Hm0 Hd0
          ipureintro; exact ⟨Hp0.1, Hp0.2.1, Hp0.2.2.1⟩
        simp only [HnP]
        iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hcc, -, %Hfr, %Hxwf, %Htm, %Hresp,
          %Hsfr, %Htrc, -⟩
        have Hx : ∀ md, sc = some md → StepEnd cf id m ents ctx s s' ∧ NoSnapL s'.outbox :=
          fun md h => absurd ⟨md, h⟩ hsc
        step_tail)

end proof

end EtcdGrove
end Perennial

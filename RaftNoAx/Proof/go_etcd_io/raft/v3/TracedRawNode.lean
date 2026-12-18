-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/TracedRawNode.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Lean-first (no Rocq counterpart). **The traced `RawNode` functions** (2026-11-11, trace-check Q8 stage 1
slice 25n, `notes/decisions.md`, "Q8 stage 1 (slice 25n)"). Raft-internal (not on `etc/api/raft.txt`).

`ownRawNode` holds the node's trace capability (`rnTrace`, `InvRawnode.lean`: `emp` untraced; traced,
the configuration's scope, `TrNoSnap` and the capability idle at the node's state with any `booted`
flag). Here, each `RawNode` function the harness reaches gets a traced triple: the same `ownRawNode` in
and out, at a traced cluster (`γ.reTrace = some γd`), with what only the node API supplies (a received
message's token and facts, the bounds). Each takes `raft.Step`'s traced bundle as an explicit
hypothesis (`stepBundle_traced.on`, `TracedRaftStep.lean`, proved path by path in the path files and
not yet assembled), so that this layer does not wait for the path proofs. Done:

- `rnTrace_some`: the capability open at a traced node;
- `RawNode.Step.tracedTriple` (`RawNode.Step.traced`): a message of a traced network type
  (`TrNetTy`: `MsgApp`, `MsgAppResp`, `MsgVote`, `MsgVoteResp`, `MsgHeartbeat`, `MsgHeartbeatResp`,
  the types the harness's peers send with pre-vote and check-quorum off), its `isRaftMsg` (the
  transport's facts, which give the bundle's `isMessageC`, `MsgTrOk` and `TrRecvShape`:
  `isRaftMsg_trRecv`) and its token (`recvTokOf`), over the bundle on those types' paths.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.AkFrame
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedNodeRecv
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedFamilies
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetType
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetFrom
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsLocalMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsResponseMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsLocalMsgTarget
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Facts
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasP3bXw
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRun
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedRaftStepPropBundle

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section pure
variable [GooseExts]

-- (2026-11-12, trace-check implementation step 1) `TrNetTy`, `TrNetTy.ne` and `trnet_ne` moved to
-- `TracedRecvTok.lean` (below `InvNodeChan`, the design's Probe B, P3).

theorem TrNetTy.stepEndTy {t : w32} (h : TrNetTy t) : TrStepTy t := by
  unfold TrStepTy
  rcases h with h | h | h | h | h | h <;> simp [h]

end pure

section traced
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **The capability, open at a traced node.** -/
theorem rnTrace_some (γ : RaftNames) (r : Loc) (id : w64) (c : CfgM) (dl : List EntryM) (s : NState)
    (γd : GName) (h : s.gh.tr = some γd) :
    rnTrace (GF := GF) γ r id c dl s ⊣⊢
      ⌜s.prevote = false ∧ c.learners = ∅⌝ ∗ ⌜RnTrPure γ c s⌝ ∗ r.[raft, go!"checkQuorum"] ↦□ false ∗
        TrNoSnap s.gh.tr s.logst ∗ ∃ b : Bool, ⌜dl ≠ [] → b = true⌝ ∗
          trCapB s.gh.tr γ r id c b (fun C => SimIdle C s) := by
  unfold rnTrace
  generalize hx : s.gh.tr = x
  subst hx
  rw [h]
  exact .rfl

/-- **`RawNode.Step` at a traced node** (see the file header): `RawNode.Step.spec`'s triple for a
message of a traced network type, at a traced cluster, with the message's `isRaftMsg` (in place of
the untraced spec's `"#Hmsg"`, `"#Hxfer"`, `"#Hsnap"`, `"Hcred"`, which it implies or which are vacuous
for these types) and its token. The premises beyond the untraced spec's: the term ceiling below the
traced numbers' bound (the step's terms are at most the ceiling, `RNPv`), the receipts' fit, and a
cluster started from a bootstrap log (`γ.reBoot ≠ []`: the harness's, `StartNode` with its peers). -/
abbrev RawNode.Step.tracedTriple : Prop :=
  ∀ (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (ml : Loc) (st : MsgSt) (γd : GName),
  NetMsgOk id st → TrNetTy st.msg.Type' →
  uint.Z st.msg.Term' ≤ uint.Z rs.tc →
  rs.flw = false →
  γ.reTrace = some γd →
  uint.Z rs.tc + 1 < traceNumBound →
  receiptBound GF + γ.reBoot.length ≤ traceNumBound →
  γ.reBoot ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
      "Hrn" ∷ ownRawNode γ rn id rs ∗
      -- (`lean` merge, stage 2) at a content `c`, as `RawNode.Step.spec` takes it since
      -- raft-entsize §2 (until then `msgIn ml □ st`)
      "Hm" ∷ (∃ c : MsgC, msgPtsCC ml (DFrac.own 1) DFrac.discard (needsCap st.msg) c ∗
        ⌜c.model = st ∧ c.csUfNil ∧
          (∀ b, γ.maxData = some b → st.msg.Type' ≠ MsgSnap → msgSizeOk c)⌝) ∗
      "#Hraft" ∷ isRaftMsg γ id st ∗
      -- (W02 `hBF`, stage 2, 2026-12-13) a reply's release evidence (`releasedRaftMsg`'s second half,
      -- what `RawNode.Ready.spec` hands out), from which the sender is recorded before the step (`PeRec`)
      "#Hreply" ∷ replyEntered γ st ∗
      "Htok" ∷ recvTokOf γd st.msg st.ents st.ctx }}
    (App (Val (rn @!! go.GoType.PointerType RawNode.ty @!! go!"Step")) (Val #ml))
  {{ (err : GoInterface) (t : w64), RET #err;
      "Hrn" ∷ ownRawNode γ rn id { rs with term := t } ∗
      "%Ht" ∷ ⌜uint.Z rs.term ≤ uint.Z t ∧ uint.Z t ≤ uint.Z rs.tc ∧
               uint.Z t ≤ max (uint.Z rs.term) (uint.Z st.msg.Term')⌝ }}

set_option hygiene false in
/-- A message `RawNode.Step` does not step: the node as it was (the capability included). -/
local macro "early_return_tr" e:term : tactic => `(tactic| (
  try wp_auto
  iapply HΦ $$ %$e %rs.term
  isplitl
  · iapply ownRawNode_intro_tr γ rn id { rs with term := rs.term } s cf fp rnv sv
      hprev steps Hwf Hin Hasync Hdlen Hunp Hsnap Hstok Htrm Hstor Hpvoff
      Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan
      Hsdt Hrole Hphs $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hsloc Hhist Hledger Hdur Hrntr Hdd
  ipureintro
  refine ⟨Int.le_refl _, by rw [Htrm, Hpvoff.2.1]; exact Hpvoff.2.2.1, ?_⟩
  omega))

/-- See `RawNode.Step.tracedTriple`. As `RawNode.Step.wp_proof` (the two guards, then `raft.Step`),
with `raft.Step.spec` at the resources the traced bundle gives (`hb`) in place of its untraced
instance; the capability comes back idle at the end state. -/
theorem RawNode.Step.traced
    (wp_IsResponseMsg : IsResponseMsg.spec (GF := GF) (hG := hG))
    (wp_IsLocalMsg : IsLocalMsg.spec (GF := GF) (hG := hG))
    (wp_IsLocalMsgTarget : IsLocalMsgTarget.spec (GF := GF) (hG := hG))
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (hb : stepBundle_traced.onT (GF := GF) (hG := hG) (fun _ m => TrNetTy m.Type')) :
    RawNode.Step.tracedTriple (GF := GF) (hG := hG) := by
  intro γ rn id rs ml st γd Hok Hnt Hmtc Hflw HtrG Htcb Hfit Hboot
  rcases st with ⟨m, ents, sn, ctx, rsp⟩
  simp only at Hok Hnt Hmtc ⊢
  have Hok0 := Hok
  obtain ⟨Hty, -⟩ := Hok0
  have Hty0 : 0 ≤ sint.Z m.Type' := netStepTypes_nonneg Hty
  have HnS : m.Type' ≠ MsgSnap := by trnet_ne Hnt
  have HnP : m.Type' ≠ MsgProp := by trnet_ne Hnt
  have HnT : m.Type' ≠ MsgTimeoutNow := by trnet_ne Hnt
  have HnX : m.Type' ≠ MsgTransferLeader := by trnet_ne Hnt
  have HnR : m.Type' ≠ MsgReadIndex := by trnet_ne Hnt
  have HnPR : m.Type' ≠ MsgPreVoteResp := by trnet_ne Hnt
  have HnA : m.Type' ≠ MsgStorageAppendResp := by trnet_ne Hnt
  have HnAp : m.Type' ≠ MsgStorageApplyResp := by trnet_ne Hnt
  wp_start as H
  iNamed H
  icases Hm with ⟨%cm, Hm, %Hcm⟩
  obtain ⟨Hcmod, Hccs, Hcsz⟩ := Hcm
  -- (out_size C3) half read through the getters, the whole kept at its content for `raft.Step`
  have hrd := msgPtsCC_readE (GF := GF) ml (needsCap m) cm Hccs DFrac.discard DFrac.discard
  rw [discard_op_discard] at hrd
  icases hrd $$ Hm with ⟨Hm, Hmb⟩
  rw [Hcmod]
  -- (W02 `hBF`, stage 2) a reply's sender recorded first (`PeRec`, `raft.Step`'s premise)
  ihave Hrn := ownRawNode_peRec γ rn id rs ⟨m, ents, sn, ctx, rsp⟩ $$ Hreply Hrn
  iNamed Hrn
  ihave #HI := isInitialized_access $$ Hpkg
  iNamed HI
  wp_auto_lc 1
  -- `IsLocalMsg(m.Type) && !IsLocalMsgTarget(m.From)`
  wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
  wp_apply wp_IsLocalMsg _ Hty0 as %b1 _
  wp_if_destruct
  all_goals try (wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
                 wp_apply wp_IsLocalMsgTarget m.From'; wp_if_destruct)
  all_goals try early_return_tr errStepLocal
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
  all_goals try early_return_tr errStepPeer
  -- `rn.raft.Step(m)`
  all_goals (
      try wp_auto
      icases ownStepGhost_bootCommit γ _ cf id s $$ Hghost with ⟨%Hbc0, Hghost⟩
      icases ownStepGhost_term0 γ _ cf id s $$ Hghost
        with ⟨%Hb1, Hghost⟩
      icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hns0, Hphys⟩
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
      -- (slice 25n) the capability, open; the bundle's premises from the node's state
      have Htr : s.gh.tr = some γd := Hgtr.trans HtrG
      icases (rnTrace_some γ rnv.raft' id cf rs.delivered s γd Htr).1 $$ Hrntr with
        ⟨%Hscope, %Hpure, #Hcqf, #Hnosnap, %bt, %Hbt, Hcap⟩
      icases ownRaftPhysC_cq cf rnv.raft' id s $$ Hphys with ⟨#Hcq, Hphys⟩
      icombine Hcqf Hcq gives %Hcqe
      icases ownRaftPhysC_dom cf rnv.raft' id s $$ Hphys with ⟨%Hsub, Hphys⟩
      icases ownRaftPhysC_precand cf rnv.raft' id s $$ Hphys with ⟨%Hpcd, Hphys⟩
      icases isRaftMsg_trRecv γ id ⟨m, ents, sn, ctx, rsp⟩ $$ Hraft with ⟨#Hmc, %Htrok, -, %Hshape⟩
      have Hst1 : uint.Z s.term ≤ uint.Z rs.tc := by rw [Hpvoff.2.1]; exact Hpvoff.2.2.1
      ihave Hpre : (trCapB s.gh.tr γ rnv.raft' id cf bt (fun C => SimIdle C s) (fun _ => True) ∗
          (recvTokOf γd m ents ctx ∗
            □ (∀ ty : MsgType, ⌜mtypeOf m.Type' = some ty ∧ ty.traced = true⌝ -∗
              isMessageC γ (absMsg ty m ents ctx))) ∗
          TrNoSnap s.gh.tr s.logst : IProp GF) $$ [Hcap Htok]
      · iframe Hcap Htok Hmc Hnosnap
      imod hb γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf rnv.raft' id s m ents sn ctx rsp γd
          (fun _ => True) bt Hnt (RNMode.toG_tie Hcftie) Htr Hscope.1 Hcqe.symm Hnt.stepEndTy Hwf
          (fun h => by rcases h with h | h | h <;> exact absurd h (by trnet_ne Hnt))
          (fun h => absurd h (by trnet_ne Hnt))
          (fun ty hty htr => (Hok.2.1 (fun hu => by
              rcases hu with h | h | h | h | h <;> exact absurd h (by trnet_ne Hnt))).1)
          (by omega) (by omega) Htrok Hfit Hscope.2 Hsub
          (fun h => by have := Hpcd h; rw [Hscope.1] at this; cases this)
          (Hshape (by rw [HtrG]; rfl)) (fun _ => Hboot) $$ Hpre
        with ⟨%R, HG, Hgates, Hclose⟩
      imod rdCred_zero_upd (GF := GF) γ with Hcred0
      ihave Hcred : rdCred γ (if m.Type' = MsgReadIndex then 1 else 0) $$ [Hcred0]
      · rw [ite_eq_right HnR]; iexact Hcred0
      wp_apply Hok.raftStep Hpvoff Htrm Hmtc (fun h => absurd h HnT) Hb1 (Hrnfl.1 Hflw)
          (wp_raft_Step cf _ γ _ id s ml m ents ctx sn rsp R
            (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
              trCapB s.gh.tr γ rnv.raft' id cf bt' (fun C => SimIdle C s') (stepLastEv (fun _ => True)))))
          Hwf
        (RNMode.pre_net Hpf (fun h => absurd h (by trnet_ne Hnt)) (RNMode.toG_tie Hcftie)) (fun h => absurd h (by trnet_ne Hnt))
        (fun h => absurd h (by trnet_ne Hnt)) (fun h => absurd h (by trnet_ne Hnt))
        (fun h => absurd h (by trnet_ne Hnt)) (fun h => absurd h (by trnet_ne Hnt))
        -- (2026-11-12, implementation step 3) no transfer stepped; no transferee (`rnTrace`'s (b))
        (fun h => absurd h (by trnet_ne Hnt)) (fun _ _ => Hpure.1.1) Hφ $$ [$Hphys $Hghost $Hlc1 Hm Hmb Hcred HG Hgates Hclose]
      · simp only [HnP, ↓reduceIte, named]
        isplitr
        · imodintro; iintro %h; exact absurd h.1 HnX
        -- (2026-12-01, T2 phase 4b) F3, out of the message's `isRaftMsg`
        isplitr
        · iapply isRaftMsg_f3 γ id _ $$ Hraft
        isplitl [Hm Hmb]
        · isplitl [Hm Hmb]
          · -- (out_size C3) at its content, with its size under the node's flag (`certLink`)
            ihave Hm := Hmb $$ Hm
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
          · ipureintro; intro h; first | exact h.elim | exact absurd h HnP
          isplitr
          · ipureintro; intro _; exact Hok.resps
          isplitr
          · ipureintro; intro h; first | exact h.elim | exact absurd h HnAp
          imodintro
          iintro %ty %Hty' %Hne
          iapply isRaftMsg_isMessage γ id ⟨m, ents, sn, ctx, rsp⟩ ty Hty' Hne $$ Hraft
        isplitl [Hcred]
        · iexact Hcred
        isplitr
        · imodintro; iintro %h; exact absurd h HnS
        iframe HG Hgates Hclose
      simp only [HnP]
      iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hcc, -, %Hfr, %Hxwf, %Htm, %Hresp,
        -, %Htrc, -, HG⟩
      icases ownRaftPhysC_sn _ rnv.raft' id s' $$ Hphys with ⟨%Hsn1, Hphys⟩
      have Hc := Href.commit_mono
      have Hmtc' : uint.Z m.Term' ≤ uint.Z s.gh.tc := by rw [← Hpvoff.2.1]; exact Hmtc
      have Htc0 := Hpvoff.2.2.1
      have e1 := Href.keep (by trnet_ne Hnt) (by trnet_ne Hnt) (fun h => absurd h (by trnet_ne Hnt)); subst e1
      have e2 := Hcc (fun h => absurd h (by trnet_ne Hnt)); subst c'
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, a9, a10⟩, a8, -⟩ :=
        Hfr (by trnet_ne Hnt) (by trnet_ne Hnt) (by trnet_ne Hnt) (fun h => absurd h (by trnet_ne Hnt))
          (fun _ _ => Hpure.1.1)
      have HfrX : NetFrame s { s' with gh := s.gh } ∧ s'.gh = { s.gh with xw := s'.gh.xw, xt := s'.gh.xt, xs := s'.gh.xs, xsrc := s'.gh.xsrc, ak := s'.gh.ak } :=
        ⟨⟨a1, a2, a3, a4, a5, a6, a7, rfl, a9, a10⟩, by rw [a8]⟩
      obtain ⟨⟨Ha, Hsn, Hu, Hpv, Hsd, Hsg, Hpre, -, Hfl', Hap'⟩, Hgx⟩ := HfrX
      simp only at Ha Hsn Hu Hpv Hsd Hsg Hpre Hfl' Hap'
      have Hsneq : s'.gh.sn = s.gh.sn := by rw [Hgx]
      have Htceq : s'.gh.tc = s.gh.tc := by rw [Hgx]
      obtain ⟨Ht1, -, Ht3, Hip4, -, Hpcs⟩ := Htm HnS
      have Ht3' : uint.Z s'.term ≤ max (uint.Z s.term) (uint.Z m.Term') := by
        have := Ht3 (by trnet_ne Hnt) HnPR HnT; omega
      have Hle : uint.Z s'.term ≤ uint.Z s.gh.tc := by
        have := Int.max_le.2 ⟨Htc0, Hmtc'⟩; omega
      have Hstok' : StepsOk s' rs.steps :=
        stepsOk_mono_le s s' _ Ht1 ⟨Hpv, logStoreRec_stored Hsd⟩ Hc Ha (Int.le_of_eq (congrArg _ Htceq.symm)) Hstok
      ihave #Hstr' : ackInv γ { rs with term := s'.term } s' $$ []
      · by_cases Happ : m.Type' = MsgApp
        · ihave #Hm' := isRaftMsg_isMessage γ id ⟨m, ents, sn, ctx, rsp⟩ .app
            (by show mtypeOf m.Type' = _; rw [Happ]; exact mtypeOf_MsgApp) (by decide) $$ Hraft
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
      -- (slice 25n) the capability back, idle at the end state
      have Htr' : s'.gh.tr = some γd := by rw [Hgx]; exact Htr
      -- (2026-11-12, implementation step 3) the leader exclusion's clause at the end state
      icases ownStepGhost_bootCommit γ _ cf id s' $$ Hghost with ⟨%Hbc', Hghost⟩
      icases ownStepGhost_bootPrefix γ _ cf id s' $$ Hghost with ⟨%Hbp', Hghost⟩
      ihave #Hnosnap' := trNoSnap_logst s.gh.tr s'.gh.tr s.logst s'.logst (by rw [Htr', Htr])
        Hpv.symm Hsg.symm $$ Hnosnap
      imod trNoSnap_prev0 s'.gh.tr s'.logst (by rw [Htr']; simp) $$ Hnosnap' with %Hprev'
      have Hboot' := RnTrBoot.step Hpure.2.2.2 Hpcs.2.2.hup Hap' Hprev' (Hbp' Hprev') (Hbc' (by rw [Htr']; rfl))
      icases HG with ⟨%Houtty, %bt', %Hmono, HG⟩
      ihave Hrntr : rnTrace γ rnv.raft' id cf rs.delivered s' $$ [HG]
      · iapply (rnTrace_some γ rnv.raft' id cf rs.delivered s' γd Htr').2
        isplitr
        · ipureintro; exact ⟨Hpre.trans Hscope.1, Hscope.2⟩
        isplitr
        · ipureintro; exact Hpure.step (by rw [Htr]; rfl) Houtty Hboot'
        isplitr
        · iexact Hcqf
        isplitr
        · iapply trNoSnap_logst s.gh.tr s'.gh.tr s.logst s'.logst (by rw [Htr', Htr]) Hpv.symm Hsg.symm
            $$ Hnosnap
        iexists bt'
        isplitr
        · ipureintro; exact fun h => Hmono (Hbt h)
        rw [show s'.gh.tr = s.gh.tr by rw [Htr', Htr]]
        iapply trCapB_monoΛ _ γ rnv.raft' id cf bt' _ _ _ (fun _ _ => trivial) $$ HG
      have HlO : LoanOk { rs with term := s'.term } s' := by
        have h := Hloan.step_gxw (b := false) s'.term Hgx
          (fun _ => ⟨.inl Hsn, Hfl', logStoreRec_stored Hsd, Hu, Ha, Hc⟩) ⟨Hsn, Hc⟩
        simpa only [Bool.or_false] using h
      wp_auto
      -- (session bp6) a boot-pending node stays one (`RoleUp`)
      icases ownRawNode_bootPendR γ rs gc fp _ cf rnv.raft' id s'
          (fun hd hb => BootPendR.pre_step ((Hcftie hd).2.2 hb) rfl Hpcs.2.2 Hc) $$ Hphys Hghost
        with ⟨%Hbpd, Hphys, Hghost⟩
      iapply HΦ $$ %err %s'.term
      isplitl
      · iapply ownRawNode_intro_tr γ rn id { rs with term := s'.term } s' cf fp
            rnv sv hprev steps (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbpd hd hb) Hwf' Hin
            Hasync (by rw [Ha]; exact Hdlen) (by rw [Hu]; exact Hunp)
            (fun h => by rw [Hsn]; exact Hsnap h)
            Hstok' rfl (by rw [Hsg]; exact ⟨Hstor.1, by rw [Hsn1.2, Hsneq, ← Hns0.2]; exact Hstor.2⟩)
            (Hpvoff.step_gxw rfl rfl Hpre Hgx Hle Hpcs (fun h => absurd h (by trnet_ne Hnt)))
            (by rw [Hgx]; exact Hrs_out) (by rw [Hgx]; exact Hrs_unst) (Int.le_trans Hrs_clb Hc)
            (RNFl.keep Hrnfl Hfl' Hap' Ha)
            HlO
            (Hsdt.ofRec Hsn Hsd) Hrole
            (Hphs.keep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hsn (ip_of_step Hip4 Htrc))
            (by rw [Hgx]; exact Hgtr) (by rw [Hgx]; exact Hglq) $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hrntr Hdd
        · by_cases Happ : m.Type' = MsgApp
          · ihave #Hm' := isRaftMsg_isMessage γ id ⟨m, ents, sn, ctx, rsp⟩ .app
              (by show mtypeOf m.Type' = _; rw [Happ]; exact mtypeOf_MsgApp) (by decide) $$ Hraft
            rw [isMessage_absMsg_ctx γ .app m ents ctx (And.intro (by decide) (by decide))]
            ihave #Hents := isMessage_app_leadFull γ m ents $$ Hm'
            have Hto : m.To' = id := NetMsgOk.to_app_snap Hok (.inl Happ)
            ihave #Hf3r := isRaftMsg_f3 γ id ⟨m, ents, sn, ctx, rsp⟩ $$ Hraft
            ihave #Hf3a : appF3 (GF := GF) γ id m ents $$ []
            · unfold appF3
              rw [← Hto, ← msgF3_absApp γ m ents ctx]
              iapply Hf3r $$ %(absMsg .app m ents ctx)
                %(Or.inr (Or.inl ⟨.app, by rw [Happ]; exact mtypeOf_MsgApp, by decide, rfl⟩))
            iapply durTie_app γ (rs := rs) (rs' := { rs with term := s'.term }) (s := s) (by rfl) (by rfl) Hsn Hpv (logStoreRec_stored Hsd) Ht1
              (Htrc.1 Happ) Hpr (snapCond_sip Hloan Hgh0.1.2.1) Hphs.durTV.1 $$ Hdur Hents Hf3a
          · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hsn Hpv
              (logStoreRec_stored Hsd) Ht1 (Hip4 Happ) (Htrc.2 Happ HnS) $$ Hdur
      ipureintro
      rw [Htrm]
      exact ⟨Ht1, by rw [Hpvoff.2.1]; exact Hle, Ht3'⟩)

set_option hygiene false in
/-- A premise of `Step` about another message type, for a proposal (`Hty` in context). -/
local macro "prop_ne" : tactic => `(tactic| (intro Hc; rw [Hty] at Hc; simp [MsgHup, MsgVote,
  MsgVoteResp, MsgPreVote, MsgPreVoteResp, MsgApp, MsgHeartbeat, MsgAppResp, MsgHeartbeatResp,MsgCheckQuorum,
  MsgSnap, MsgBeat, MsgStorageAppendResp, MsgStorageApplyResp, MsgProp, MsgReadIndex,
  MsgReadIndexResp, MsgForgetLeader, MsgUnreachable, MsgSnapStatus, MsgTimeoutNow, MsgTransferLeader] at Hc))

/-- (2026-11-12, trace-check step 4) **The node's half of `StepNodeOk`** (`raft.Step`'s traced bundle's
premise): its `Progress` values and their keys, from the struct. -/
theorem ownRaftPhysC_prvalsDom (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) :
    ownRaftPhysCV (GF := GF) c V r id s ⊢
      ⌜PrvalsOk s ∧ domSet s.prvals = domSet s.progress⌝ ∗ ownRaftPhysCV c V r id s := by
  iintro H
  icases ownRaftPhysC_prvals_ok c r id s $$ H with ⟨%Hpo, -, H⟩
  icases ownRaftPhysC_tracker_same c r id s $$ H with ⟨%tv, Hf, Ht, Hback⟩
  icases ownTrackerC_prvals_dom c tv _ $$ Ht with ⟨%Hd, Ht⟩
  ihave H := Hback $$ %tv Hf Ht
  iframe H
  ipureintro
  exact ⟨Hpo, Hd⟩

/-- **The paths of a traced node's proposal**: a `MsgProp` of a non-empty batch of normal entries, in a
cluster started from a bootstrap log, at any role (a leader appends it, `PropLead`; a follower forwards
it; a candidate drops it). The assembly's premises for `MsgProp` (`notes/decisions.md`, "Q8 stage 1
(slice 24a)"). -/
def PropAny (γ : RaftNames) (ents : List EntryM) (_s : NState) (m : MessageM) : Prop :=
  m.Type' = MsgProp ∧ ents ≠ [] ∧ (∀ e ∈ ents, e.Type' = EntryNormal) ∧ γ.reBoot ≠ []

/-- **`r.Step(m)` on a proposal at a traced node** (`node.run`'s `propc` arm: `node.Propose`'s
proposal, or one a follower forwarded, which `node.Step` hands to `propc`; `RawNode.Propose` is not on
the node API's path): `wp_rn_raft_Step_prop`'s triple at a traced cluster, over the traced bundle on
`PropAny`. Beyond the untraced premises: the batch's entries normal (the harness proposes no
configuration change, P3), the bounds, the bootstrap log. -/
theorem wp_rn_raft_Step_prop_traced (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    -- (2026-11-12, trace-check step 4) with the node's `StepNodeOk` (`stepBundle_traced.onG_of_statement`'s)
    (hb : stepBundle_traced.onGT (GF := GF) (hG := hG) (fun γ ents s m => PropAny γ ents s m ∧ StepNodeOk s m))
    (γ : RaftNames) (rn : Loc) (id : w64) (rs : RNState) (r : Loc) (ml : Loc) (st : MsgSt) (γd : GName)
    (Hty : st.msg.Type' = MsgProp) (Hfr : st.msg.From' = id) (Hrs : st.resps = [])
    (HtrG : γ.reTrace = some γd) (Hnorm : ∀ e ∈ st.ents, e.Type' = EntryNormal)
    (Htcb : uint.Z rs.tc + 1 < traceNumBound) (Hfit : receiptBound GF + γ.reBoot.length ≤ traceNumBound)
    (Hboot : γ.reBoot ≠ []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗
        ownRawNode γ rn id rs ∗ rn.[RawNode, go!"raft"] ↦□ r ∗
        -- (`lean` merge, stage 2) at its content, as `wp_rn_raft_Step_prop` takes it (out_size C3)
        msgInC γ.maxData.isSome ml (DFrac.own 1) st ∗
        isMessage γ (absMsg .propose st.msg st.ents) ∗
        ([∗list] e ∈ st.ents, entTk γ e) ∗ £ 1 }}
      (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"Step")) (Val #ml))
    {{ (err : GoInterface), RET #err; ownRawNode γ rn id rs ∗ stepErr err }} := by
  rcases st with ⟨m, ents, sn, ctx, rsp⟩
  simp only at Hty Hfr Hrs Hnorm ⊢
  iintro %Φ ⟨#Hpkg, Hrn, #Hr, Hmin, #Hm, Htk, Hlc⟩ HΦ
  ihave #Hinit := isInitialized_access $$ Hpkg
  unfold isInitialized
  icases Hinit with ⟨%_, %_, %_, %_, %errPropDropped, %_, %_, %_, %_, %_, #Hinit⟩
  iNamed Hinit
  iNamed Hrn
  ihave #Hr' := rawNodeOwn_raft rn rnv $$ Hrn
  icombine Hr Hr' gives %Heq
  subst Heq
  icases ownRaftPhysC_sn cf rnv.raft' id s $$ Hphys with ⟨%Hns0, Hphys⟩
  ihave %Hpm := isMessage_propose_pure γ m ents $$ Hm
  obtain ⟨Hterm, Hne, Hlen⟩ := Hpm
  ihave #Hed : iprop([∗list] e ∈ ents, propData γ e) $$ []
  · iunfold isMessage at Hm
    simp only [absMsg, absMsgFrom]
    icases Hm with ⟨-, #Hed⟩
    iexact Hed
  icases propData_ccEnts γ ents $$ Hed with ⟨%cs, #Hcc⟩
  imod rdCred_zero_upd (GF := GF) γ with Hcr
  icases ownRaftPhysC_preFacts cf rnv.raft' id s (Hpvoff.guard rs.capplied gc (ds := ds)) $$ Hphys with ⟨%Hpf, Hphys⟩
  -- (out_size C3) the node's flag is the cluster's (`certLink`)
  icases ownStepGhost_certLink γ _ cf id s $$ Hghost with ⟨#Hlink, Hghost⟩
  iunfold certLink at Hlink
  icases Hlink with ⟨-, -, %Hszl, -⟩
  -- (slice 25n) the capability, open; the bundle's premises from the node's state
  have Htr : s.gh.tr = some γd := Hgtr.trans HtrG
  icases (rnTrace_some γ rnv.raft' id cf rs.delivered s γd Htr).1 $$ Hrntr with
        ⟨%Hscope, %Hpure, #Hcqf, #Hnosnap, %bt, %Hbt, Hcap⟩
  imod trNoSnap_prev0 s.gh.tr s.logst (by rw [Htr]; simp) $$ Hnosnap with %Hprev0
  icases ownRaftPhysC_cq cf rnv.raft' id s $$ Hphys with ⟨#Hcq, Hphys⟩
  icombine Hcqf Hcq gives %Hcqe
  icases ownRaftPhysC_dom cf rnv.raft' id s $$ Hphys with ⟨%Hsub, Hphys⟩
  icases ownRaftPhysC_precand cf rnv.raft' id s $$ Hphys with ⟨%Hpcd, Hphys⟩
  icases ownRaftPhysC_prvalsDom cf rnv.raft' id s $$ Hphys with ⟨%Hsno, Hphys⟩
  have Hst1 : uint.Z s.term ≤ uint.Z rs.tc := by rw [Hpvoff.2.1]; exact Hpvoff.2.2.1
  have Hpt : mtypeOf m.Type' = some .propose := by rw [Hty]; rfl
  have Hpu : ∀ ty, mtypeOf m.Type' = some ty → ty.traced = false := by
    intro ty h; rw [Hpt] at h; cases h; rfl
  ihave Htok : recvTokOf γd m ents ctx $$ []
  · iunfold recvTokOf
    iintro %ty %h
    exact absurd h.2 (by rw [Hpu ty h.1]; simp)
  ihave Hpre : (trCapB s.gh.tr γ rnv.raft' id cf bt (fun C => SimIdle C s) (fun _ => True) ∗
      (recvTokOf γd m ents ctx ∗
        □ (∀ ty : MsgType, ⌜mtypeOf m.Type' = some ty ∧ ty.traced = true⌝ -∗
          isMessageC γ (absMsg ty m ents ctx))) ∗
      TrNoSnap s.gh.tr s.logst : IProp GF) $$ [Hcap Htok]
  · iframe Hcap Htok Hnosnap
    imodintro
    iintro %ty %h
    exact absurd h.2 (by rw [Hpu ty h.1]; simp)
  imod hb γ (rs.mode.toG ⟨rs.capplied, gc, fp, ds⟩) cf rnv.raft' id s m ents sn ctx rsp γd
      (fun _ => True) bt ⟨⟨Hty, Hne, Hnorm, Hboot⟩, Hsno.1, Hsno.2, fun h => absurd h (by prop_ne)⟩
      (RNMode.toG_tie Hcftie) Htr Hscope.1 Hcqe.symm
      (by unfold TrStepTy; simp [Hty]) Hwf (fun _ => Hterm) (fun h => absurd h (by prop_ne))
      (fun ty h1 h2 => by rw [Hpu ty h1] at h2; cases h2)
      (by omega) (by rw [Hterm]; unfold traceNumBound; decide)
      (fun ty h => MsgTrOk.of_untraced γ (by
        have := Hpu ty h
        rw [Hpt] at h; cases h
        simpa [absMsg, absMsgFrom, Msg.mkV] using this))
      Hfit Hscope.2 Hsub
      (fun h => by have := Hpcd h; rw [Hscope.1] at this; cases this)
      ⟨fun h => absurd h (by prop_ne), fun h => absurd h (by prop_ne),
        fun h => by rcases h with h | h | h <;> exact absurd h (by prop_ne),
        fun ty h1 h2 => by rw [Hpu ty h1] at h2; cases h2⟩
      (fun _ => Hboot) $$ Hpre
    with ⟨%R, HG, Hgates, Hclose⟩
  wp_apply wp_raft_Step cf _ γ _ id s ml m ents ctx sn rsp R
    (fun s' => iprop(⌜OutTyStep s s'⌝ ∗ ∃ bt' : Bool, ⌜bt = true → bt' = true⌝ ∗
      trCapB s.gh.tr γ rnv.raft' id cf bt' (fun C => SimIdle C s') (stepLastEv (fun _ => True))))
    (by simp only [StepMsg, stepMsgTypes]; rw [Hty]; simp [MsgProp])
    (by prop_ne) (by prop_ne)
    (by prop_ne) (by prop_ne)
    (by prop_ne) (by prop_ne)
    (by prop_ne) (by prop_ne)
    (by prop_ne) (by prop_ne)
    (by prop_ne)
    (fun _ => Hterm) (by prop_ne) (by prop_ne) (by prop_ne) (by prop_ne)
    (RestMsgOk.of_ne ⟨by prop_ne, by prop_ne, by prop_ne, by prop_ne, by prop_ne⟩) Hwf
    (GMode.Pre.of_facts Hpf (by prop_ne) (by prop_ne) (RNMode.toG_tie Hcftie)) (fun h => absurd h (by prop_ne))
    (fun h => absurd h (by prop_ne)) (fun h => absurd h (by prop_ne)) (fun h => absurd h (by prop_ne))
    (fun _ _ e he hc => by
      have := Hnorm e he
      unfold IsConfEnt at hc; rw [this] at hc
      rcases hc with hc | hc <;> simp [EntryNormal] at hc)
    (by prop_ne) (by prop_ne) (PeRec.of_ne (by prop_ne) (by prop_ne))
    $$ [$Hphys $Hghost $Hlc Hmin Htk Hcr HG Hgates Hclose]
  · rw [Hty]
    simp only [ite_true]
    isplitr
    · imodintro
      iintro %h
      exact absurd h.1 (by simp [MsgProp, MsgTransferLeader])
    -- (2026-12-01, T2 phase 4b) F3: a proposal's is `True`
    isplitr
    · iapply msgF3s_of_ne _ _ (by rw [Hty]; simp [MsgApp, MsgProp]) (by rw [Hty]; simp [MsgSnap, MsgProp])
    isplitl [Hmin Htk]
    · simp only [named]
      isplitl [Hmin]
      · rw [flag_moves movesB_MsgProp, Hszl]; iexact Hmin
      isplitl [Htk]
      · isplitr
        · iexists cs
          iexact Hcc
        iexact Htk
      isplitr
      · ipureintro
        intro _
        exact ⟨Hne, Hlen⟩
      isplitr
      · ipureintro; intro _; exact Hrs
      isplitr
      · ipureintro
        intro Hc
        simp [MsgProp, MsgStorageApplyResp] at Hc
      · imodintro
        iintro %ty %Hty2 _
        rw [show mtypeOf MsgProp = some .propose from rfl] at Hty2
        cases Hty2
        iapply isMessage_ctx_intro _ .propose _ _ _ ⟨nofun, nofun⟩
        iexact Hm
    isplitl [Hcr]
    · simp [MsgProp, MsgReadIndex]; iexact Hcr
    isplitr
    · imodintro
      iintro %Hc
      simp [MsgProp, MsgSnap] at Hc
    iframe HG Hgates Hclose
  iintro %err %s' %c' %md' ⟨Hphys, Hghost, %Hwf', %Href, %Hcc, %Hloc, %_, %_, %Htm, %_, -, %Hslg, Herr, HG⟩
  icases ownRaftPhysC_sn _ rnv.raft' id s' $$ Hphys with ⟨%Hsn1, Hphys⟩
  ihave #Hstep : stepErr err $$ [Herr]
  · unfold stepErr
    icases Herr with (%Hnil | ⟨-, #Hpd⟩)
    · ileft; ipureintro; exact Hnil
    · iright
      unfold errProposalDropped
      icombine Hpd ErrPropDropped gives %Heq
      subst Heq
      iframe Hpd
      ipureintro; exact HErrPropDropped
  have Hc := Href.commit_mono
  have e1 := Href.keep (by prop_ne) (by prop_ne) (fun h => absurd h (by prop_ne)); subst e1
  have e2 := Hcc (by prop_ne); subst c'
  obtain ⟨Hfr', Hap, -⟩ := Hloc.1 (fun h => absurd h (by prop_ne)) (.inl Hty)
  have Hap' := Hap (fun Hc => by rw [Hty] at Hc; simp [MsgProp, MsgStorageApplyResp] at Hc)
  ihave #Hstr' := ackInv_keep (rs' := rs) γ rfl Hstok (by rw [Hfr'.1]; exact Int.le_refl _)
    Hfr'.2.2.2.2.1 Hfr'.2.2.2.1 (logStoreRec_stored Hfr'.2.2.2.2.2.1) Hfr'.2.1 $$ Hstrecs
  ihave #Hhist' := restoredSnapHistory_keep γ id Hfr'.2.2.2.2.2.1 $$ Hhist
  ihave Hledger' := restoreLedger_keep γ id rs.sn (s := s) (s' := s')
    (by first | exact Href.voteLe.1 | exact Hcv.1.voteLe.1 | exact Hvr.1 | omega)
    (logStoreRec_ksn Hfr'.2.2.2.2.2.1) (by first | exact Href.commit_mono | exact Hcv.commit | exact Hc) (by first | exact Href.snapQueue | exact Hcv.queue | exact Hcv.1.snapQueue) $$ Hledger
  ihave #Hsloc' := snapLocOk_keep γ id (.inl Hfr'.2.2.2.1) $$ Hsloc
  -- (slice 25n) the capability back, idle at the end state
  have Hgh' : s'.gh = s.gh := Hfr'.2.2.2.2.2.2.2.2.1
  have Htr' : s'.gh.tr = some γd := by rw [Hgh']; exact Htr
  -- (2026-11-12, implementation step 3) the leader exclusion's clause at the end state
  icases ownStepGhost_bootCommit γ _ cf id s' $$ Hghost with ⟨%Hbc', Hghost⟩
  icases ownStepGhost_bootPrefix γ _ cf id s' $$ Hghost with ⟨%Hbp', Hghost⟩
  ihave #Hnosnap' := trNoSnap_logst s.gh.tr s'.gh.tr s.logst s'.logst (by rw [Htr', Htr])
    Hfr'.2.2.2.2.1.symm Hfr'.2.2.2.2.2.2.1.symm $$ Hnosnap
  have Hprev' : uint.Z s'.logst.prev.index' = 0 := by rw [Hfr'.2.2.2.2.1]; exact Hprev0
  have Hboot' := RnTrBoot.step Hpure.2.2.2 (Htm (by prop_ne)).2.2.2.2.2.2.2.hup Hfr'.2.2.2.2.2.2.2.2.2.2.2 Hprev' (Hbp' Hprev') (Hbc' (by rw [Htr']; rfl))
  icases HG with ⟨%Houtty, %bt', %Hmono, HG⟩
  ihave Hrntr : rnTrace γ rnv.raft' id cf rs.delivered s' $$ [HG]
  · iapply (rnTrace_some γ rnv.raft' id cf rs.delivered s' γd Htr').2
    isplitr
    · ipureintro; exact ⟨Hfr'.2.2.2.2.2.2.2.1.trans Hscope.1, Hscope.2⟩
    isplitr
    · ipureintro; exact Hpure.step (by rw [Htr]; rfl) Houtty Hboot'
    isplitr
    · iexact Hcqf
    isplitr
    · iapply trNoSnap_logst s.gh.tr s'.gh.tr s.logst s'.logst (by rw [Htr', Htr])
        Hfr'.2.2.2.2.1.symm Hfr'.2.2.2.2.2.2.1.symm $$ Hnosnap
    iexists bt'
    isplitr
    · ipureintro; exact fun h => Hmono (Hbt h)
    rw [show s'.gh.tr = s.gh.tr by rw [Htr', Htr]]
    iapply trCapB_monoΛ _ γ rnv.raft' id cf bt' _ _ _ (fun _ _ => trivial) $$ HG
  -- (session bp6) a boot-pending node stays one (the role kept: `LocalFrame`)
  icases ownRawNode_bootPendR γ rs gc fp _ cf rnv.raft' id s'
      (fun hd hb => BootPendR.local_step ((Hcftie hd).2.2 hb) rfl Hfr'.2.2.2.2.2.2.2.2.2.1 Hc)
      $$ Hphys Hghost
    with ⟨%Hbpd, Hphys, Hghost⟩
  iapply HΦ
  isplitl
  rotate_left
  · iexact Hstep
  iapply ownRawNode_intro_tr γ rn id rs s' cf fp rnv sv hprev steps
    (Hcftie := RNTie.mono Hcftie rfl rfl rfl rfl fun hd hb _ => Hbpd hd hb) Hwf' Hin Hasync
    (by rw [Hap']; exact Hdlen) (by rw [Hfr'.2.2.1]; exact Hunp)
    (by rw [Hfr'.2.2.2.1]; exact Hsnap)
    (stepsOk_mono s s' _ Hfr'.1 ⟨Hfr'.2.2.2.2.1, (logStoreRec_stored Hfr'.2.2.2.2.2.1)⟩ Hc Hap'
      (tc_le_of_gh Hfr'.2.2.2.2.2.2.2.2.1) Hstok)
    (by rw [Hfr'.1]; exact Htrm)
    (by rw [Hfr'.2.2.2.2.2.2.1]
        exact ⟨Hstor.1, by rw [Hsn1.2, Hfr'.2.2.2.2.2.2.2.2.1, ← Hns0.2]; exact Hstor.2⟩)
    (Hpvoff.keep rfl rfl Hfr'.2.2.2.2.2.2.2.1 Hfr'.2.2.2.2.2.2.2.2.1 Hfr'.1 Hfr'.2.2.2.2.2.2.2.2.2.1
      Hfr'.2.2.2.1 (PreGuardF.step (Htm (by prop_ne))))
    (by rw [Hfr'.2.2.2.2.2.2.2.2.1]; exact Hrs_out) (by rw [Hfr'.2.2.2.2.2.2.2.2.1]; exact Hrs_unst)
    (Int.le_trans Hrs_clb Hc)
    (RNFl.keep Hrnfl Hfr'.2.2.2.2.2.2.2.2.2.2.1 Hfr'.2.2.2.2.2.2.2.2.2.2.2 Hap')
    (Hloan.keep Hfr'.2.2.2.2.2.2.2.2.1 Hfr'.2.2.2.1 Hfr'.2.2.2.2.2.2.2.2.2.2.1 (logStoreRec_stored Hfr'.2.2.2.2.2.1)
      Hfr'.2.2.1 Hap' Hc)
    (Hsdt.ofRec Hfr'.2.2.2.1 Hfr'.2.2.2.2.2.1) Hrole
    (Hphs.keep rfl rfl rfl (HsLe.of_step Href.voteLe Hc) Hfr'.2.2.2.1 (.inl Hfr'.2.1))
    (by rw [LocalFrame.ns Hfr']; exact Hgtr) (by rw [LocalFrame.ns Hfr']; exact Hglq) $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstr' Hloanc Hsloc' Hhist' Hledger' [Hdur] Hrntr Hdd
  · iapply durTie_congr γ (rs := rs) (s := s) (by rfl) (by rfl) Hfr'.2.2.2.1 Hfr'.2.2.2.2.1 (logStoreRec_stored Hfr'.2.2.2.2.2.1) (by rw [Hfr'.1]; exact Int.le_refl _) Hfr'.2.1
          (Hslg.2 (by prop_ne) (by prop_ne)) $$ Hdur

end traced

end EtcdGrove
end Perennial

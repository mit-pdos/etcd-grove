-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/node__run_gated.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart). **Step 4 of the trace-check design (2026-11-12): `node.run` in both
modes** (`node.run.spec`, step 4's `node.run.gatedSpec` in place since step 5; `notes/trace-check-design.md`, "Step 4
(2026-11-12): the statements", §3.2). Today's proof (`node__run.lean`) with each callee's triple for both
modes (`TracedNodeRun.lean`): `RawNode.Advance` and `raft.applyConfChange` by their traced statements
(the hypotheses `hAdv`, `hCC`), the steps over the traced assembly (`hb`), the tick by
`RawNode.Tick.spec` (one statement for both modes since the trace-check cleanup); the token escrow's key allocated at the `readyc` commit and deposited after `acceptReady`
(`rtk_keyG`, `rtk_depositG`), `run`'s half lent at `advancec`; a traced node's bounds from the budget
(`termLB_rb`) and `RunTracedOk`. -/
module

public import Proof.AbstractBullets
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvAdvance
public import RaftNoAx.Spec.go_etcd_io.raft.v3.node__run
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__HasReady
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__readyWithoutAccept
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__acceptReady
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__Advance
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__Tick
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__Step
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__hasLeader
public import RaftNoAx.Spec.go_etcd_io.raft.v3.getStatus
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsResponseMsg
public import RaftNoAx.Spec.go_etcd_io.raft.v3.IsLocalMsgTarget
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__applyConfChange
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetType
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.Message__GetFrom
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRun
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRunHup
public import RaftNoAx.Proof.go_etcd_io.raft.v3.LemmasRunR
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeReady
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApplyConf
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvBoot
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__ProposeConfChange
public import RaftNoAx.Spec.go_etcd_io.raft.v3.NewRawNode
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedUntracedRaftStep
public import RaftNoAx.Proof.go_etcd_io.raft.v3.TracedNodeRun
public import RaftNoAx.Proof.go_etcd_io.raft.v3.RawNodeAtLemmas

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -12% of this module's CPU (2026-12-22; notes/STATUS.md, "Build performance (2026-12-22)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

omit [GooseInterp] [GooseSemantics] [StorageModel GF] in
/-- A loop condition `wp_if_destruct` left as the value equation (D22 S-d3a), peeled. -/
private theorem hif_pos {P : Prop} [Decidable P] (h : (#(decide P) : val) = #true) : P :=
  of_decide_eq_true (GoGlobalContext.intoVal_inj_bool h)

omit [GooseInterp] [GooseSemantics] [StorageModel GF] in
private theorem hif_neg {P : Prop} [Decidable P] (h : ¬ ((#(decide P) : val) = #true)) : ¬ P :=
  fun hp => h (by rw [decide_eq_true hp])

set_option hygiene false in
/-- Peel `Hif` if `wp_if_destruct` left it as the value equation. -/
local macro "peel_hif" : tactic => `(tactic| first
  | (replace Hif := hif_pos Hif
     try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false, decide_eq_true Hif,
       Bool.false_eq_true, ↓reduceIte]
     try wp_auto)
  | (replace Hif := hif_neg Hif
     try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false, decide_eq_false Hif,
       Bool.false_eq_true, ↓reduceIte]
     try wp_auto)
  | skip)

set_option maxHeartbeats 1000000 in
/-- **`node.run()` in both modes** (see the file header): the callees' specs, `RawNode.Advance.spec`,
`RawNode.Tick.spec` and `raft.applyConfChange.tracedSpec` (`hCC`) for both modes, and the traced
assembly (`stepBundle_traced.statement`). -/
theorem node.run.gated_of
    (wp_RawNode_HasReady : RawNode.HasReady.spec (GF := GF) (hG := hG))
    (wp_RawNode_readyWithoutAccept : RawNode.readyWithoutAccept.spec (GF := GF) (hG := hG))
    (wp_RawNode_acceptReady : RawNode.acceptReady.spec (GF := GF) (hG := hG))
    (hAdv : RawNode.Advance.spec (GF := GF) (hG := hG))
    (wp_RawNode_Tick : RawNode.Tick.spec (GF := GF) (hG := hG))
    (wp_raft_Step : raft.Step.spec (GF := GF) (hG := hG))
    (hb : stepBundle_traced.statement (GF := GF) (hG := hG))
    (wp_raft_hasLeader : raft.hasLeader.spec (GF := GF) (hG := hG))
    (wp_IsResponseMsg : IsResponseMsg.spec (GF := GF) (hG := hG))
    (wp_IsLocalMsgTarget : IsLocalMsgTarget.spec (GF := GF) (hG := hG))
    (hCC : raft.applyConfChange.tracedSpec (GF := GF) (hG := hG))
    (wp_GetType : raftpb.Message.GetType.spec (GF := GF) (hG := hG))
    (wp_GetFrom : raftpb.Message.GetFrom.spec (GF := GF) (hG := hG))
    (wp_getStatus : getStatus.spec (GF := GF) (hG := hG)) :
    node.run.spec (GF := GF) (hG := hG) := by
  intro γ id n Hrok
  have Hfit : γ.raft.reTrace ≠ none → traceReadyFits GF γ.raft := fun h => (Hrok h).2.1
  have Hrb : γ.raft.reTrace ≠ none → receiptBound GF + 2 ≤ traceNumBound := fun h => (Hrok h).2.2
  wp_start as ⟨#Hnode, Hpre, Hrtk⟩
  ihave #Hnode' := Hnode
  open_node Hnode'
  -- (step 4) the token escrow (`isAdvChan`'s, gated)
  ihave #Hrtki : gateTr γ.raft.reTrace (rtkInv γ.raft γ.esc) $$ []
  · ihave #Ha := Hadvancec
    iunfold isAdvChan at Ha
    icases Ha with ⟨-, -, #Ha⟩
    iexact Ha
  unfold runPre
  icases Hpre with ⟨%nv0, %rs, %x, #Hn0, Hrn, %Hrs, Hdlv, Hr1, Hr2, #Hlb, Hcfg, Hpend, Hlive, Hdur,
    Hbw, Hfree⟩
  icombine Hn Hn0 gives %Heq
  subst Heq
  -- (D22 S-d4) nothing queued, so nothing lent
  icases ownRawNode_slent_nil γ.raft nv.rn' id rs Hrs.1 $$ Hrn with ⟨%Hsl0, Hrn⟩
  wp_auto
  simp only [None']
  wp_auto
  ihave HI : iprop(∃ (pc rc ac : GoChan) (rdv : Ready) (ld : w64),
      "propc" ∷ propc_ptr ↦ pc ∗ "readyc" ∷ readyc_ptr ↦ rc ∗ "advancec" ∷ advancec_ptr ↦ ac ∗
      "rd" ∷ rd_ptr ↦ rdv ∗ "lead" ∷ lead_ptr ↦ ld ∗
      "%Hpc" ∷ ⌜pc = chan.nil ∨ pc = nv.propc'⌝ ∗ "Hhead" ∷ runHead γ id nv ac rc rdv ∗
      "Hrtk" ∷ gateTr γ.raft.reTrace (rtkRun γ.esc none))
    $$ [propc readyc advancec rd lead Hrn Hdlv Hr1 Hr2 Hcfg Hdur Hbw Hfree Hrtk]
  · iexists zero_val GoChan, zero_val GoChan, zero_val GoChan, zero_val Ready, _
    simp only [named]
    iframe propc readyc advancec rd Hrtk
    isplitl [lead]
    · iexact lead
    isplitr
    · ipureintro; left; rfl
    unfold runHead
    iexists rs
    iframe Hrn
    unfold headRest
    ihave #Hps : snapStepped (GF := GF) γ.raft γ.id rs.psnap $$ []
    · rw [Hrs.2.2.1]; iapply snapStepped_none
    iframe Hlb Hps Hcfg
    isplitr
    · ipureintro; exact Hrs.2.2.2
    ileft
    iframe Hdlv
    isplitr
    · ipureintro; exact ⟨rfl, Hrs.1, Hrs.2.1, Hsl0⟩
    isplitl [Hr1 Hr2]
    · unfold rofFull
      iexists x
      iframe Hr1 Hr2
    isplitl [Hdur Hbw Hfree]
    · iapply durRest_false_intro γ rs $$ Hdur Hbw
      rw [Hgid]; iexact Hfree
    ileft; ipureintro; rfl
  ihave %Hadv_nn := isChan_not_null $$ [Hadvancec]
  · iapply isAdvChan_isChan $$ Hadvancec
  ihave %Hrdy_nn := isChan_not_null $$ [Hreadyc]
  · iapply isHandshake_isChan $$ Hreadyc
  wp_for HI
  -- `if advancec == nil && n.rn.HasReady() { rd = n.rn.readyWithoutAccept(); ... }`
  wp_join iprop(∃ (rc' : GoChan) (rdv' : Ready), n_ptr ↦ n ∗ readyc_ptr ↦ rc' ∗
      rd_ptr ↦ rdv' ∗ runMid γ id nv ac rc' rdv')
    at next with [n readyc rd Hhead] as ⟨%rc', %rdv', n, readyc, rd, Hmid⟩
  · wp_if_destruct
    · -- no `Ready` outstanding
      iunfold runHead at Hhead
      icases Hhead with ⟨%rs, Hrn, Hrest⟩
      icases headRest_nil γ nv rs rc rdv Hadv_nn $$ Hrest with
        ⟨#Hlb, %Hrs, Hdlv, Hrof, Hcfg, Hdr, Hrc⟩
      obtain ⟨Hst, Hsteps, Hunp, Hsl⟩ := Hrs
      wp_apply wp_RawNode_HasReady γ.raft nv.rn' id rs $$ [$Hrn] as %b Hb
      icases Hb with (⟨%Hb, Hrn⟩ | ⟨%Hb, Hrn⟩) <;> subst Hb
      · wp_auto
        -- (#33 S4) the node at its protocol state, outside the scope (`ownRawNode_at`)
        icases ownRawNode_at γ.raft nv.rn' id rs $$ Hrn with ⟨%ps, %qs, %ip, Hrn⟩
        wp_apply wp_RawNode_readyWithoutAccept γ.raft nv.rn' id rs ps qs ip none (fun _ h => by cases h) Hsteps Hunp $$ [$Hrn]
          as %rd' %ce %es %ms %sts %hrd %L H
        iNamed H
        icases Hrn with ⟨%s, Hrn, -, -, -⟩
        ihave Hrn : ownRawNodeReady γ.raft nv.rn' id rs rd' ce es ms false L $$ [Hrn]
        · iunfold ownRawNodeReady; iexists s; iexact Hrn
        -- (D22 S-d4) with its snapshot, if any (`rdSnapOut`, the loan `L`)
        wp_join_done
        iexists nv.readyc', rd'
        iframe n readyc rd
        unfold runMid
        iright
        isplitr
        · ipureintro; rfl
        iexists rs
        iframe Hlb Hdlv Hrof Hcfg Hdr
        isplitr
        · ipureintro; exact ⟨Hst, Hsteps, Hunp, Hsl⟩
        iright; ileft
        isplitr
        · ipureintro; rfl
        iexists ce, es, ms, L
        iframe Hrn
        unfold freshOk
        iframe Hce Hcommitted Hents Hmsgs Hmsgs_cap Hmsgs_own Hsnapz
        isplitr
        · iexists sts
          iframe Hrs Hrs_ok
        isplitr
        · iexists hrd
          iframe Hhard Hhsw
        ipureintro; exact ⟨Hmsgs_term, Hpsn⟩
      · try wp_auto
        wp_join_done
        iexists rc, rdv
        iframe n readyc rd
        unfold runMid
        iright
        isplitr
        · ipureintro; rfl
        iexists rs
        iframe Hlb Hdlv Hrof Hcfg Hdr
        isplitr
        · ipureintro; exact ⟨Hst, Hsteps, Hunp, Hsl⟩
        icases Hrc with (%Hrc | ⟨%Hrc, Hstale⟩)
        · ileft
          isplitr
          · ipureintro; exact Hrc
          iapply ownRawNodeIdle_ownRawNode $$ Hrn
        · iright; iright
          isplitr
          · ipureintro; exact Hrc
          iframe Hrn Hstale
    · -- a `Ready` handed out: on to the `select`
      wp_join_done
      iexists rc, rdv
      iframe n readyc rd
      iapply runHead_mid_busy γ id nv ac rc rdv Hif $$ Hhead
  -- `if lead != r.lead { ... }`: the leader fields, out of whichever state the node is in
  ihave Hlf := runMid_lead γ id nv ac rc' rdv' r $$ Hmid Hrnraft
  iunfold leadFields at Hlf
  icases Hlf with ⟨%ldr, %tr, Hl, Ht, Hmidb⟩
  wp_join iprop(∃ (pc' : GoChan) (ld' : w64), propc_ptr ↦ pc' ∗ lead_ptr ↦ ld' ∗
      ⌜pc' = chan.nil ∨ pc' = nv.propc'⌝ ∗ r.[raft, go!"lead"] ↦ ldr ∗
      r.[raft, go!"Term"] ↦ tr ∗ r_ptr ↦ r ∗ n_ptr ↦ n)
    at next with [propc lead Hl Ht r n]
  · wp_auto
    wp_if_destruct
    · wp_join_done
      iexists pc, ld
      iframe
      ipureintro; exact Hpc
    · wp_apply wp_raft_hasLeader r ldr $$ [$Hl] as %b Hl
      cases b
      · -- lost the leader
        wp_auto
        wp_apply wp_slice_literal
        try (isplitr; (ipureintro; rfl))
        try iintro %_ ⟨_, -⟩
        try wp_auto
        wp_apply Logger.wp_logf lok _ _ _ (by decide) $$ Hlogger
        try wp_auto
        wp_join_done
        iexists chan.nil, ldr
        iframe
        ipureintro; left; rfl
      · wp_auto
        wp_if_destruct
        all_goals (
          wp_apply wp_slice_literal
          try (isplitr; (ipureintro; rfl))
          try iintro %_ ⟨_, -⟩
          try wp_auto
          wp_apply Logger.wp_logf lok _ _ _ (by decide) $$ Hlogger
          try wp_auto
          wp_join_done
          iexists nv.propc', ldr
          iframe
          ipureintro; right; rfl)
  iintro ⟨%pc', %ld', propc, lead, %Hpc', Hl, Ht, r, n⟩
  ihave Hmid := Hmidb $$ Hl Ht
  ihave %Hchans := runMid_chans γ id nv ac rc' rdv' $$ Hmid
  wp_auto_lc 4
  wp_apply_core chan.wp_select_blocking_nil
  -- `pm := <-propc`
  iapply BigAndL.bigAndL_cons.2
  isplit
  · rcases Hpc' with rfl | rfl
    · iright
      iapply chan.nilClausePre_recv msgWithResult _ _ rfl
    ileft
    simp only [chan.blockingClausePre]
    iexists msgWithResult, inferInstance, inferInstance, inferInstance, inferInstance,
      nv.propc', γ.propc
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply isHandshake_isChan $$ Hpropc
    iapply handshake_receive_au γ.propc nv.propc' (propP γ) iprop(True) _
      $$ [$Hlc1 $Hlc2] Hpropc []
    · itrivial
    inext
    iintro %pm HP
    iunfold propP at HP
    icases HP with (⟨%d, %γr, Hm, #Hent, Htk, #Hho, Hprod⟩ | ⟨%Hres, Hfwd⟩)
    · -- `m := pm.m; m.From = new(r.id)`
      icases msgInC_store_From _ _ _ _ $$ Hm with ⟨%pf, Hpf, Hback⟩
      wp_auto_lc 1
      imod cellRO_alloc $$ «$r0» with #c0
      ihave Hm := Hback $$ %_ %id Hpf c0
      ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
      iunfold runHead at Hhead
      icases Hhead with ⟨%rs, Hrn, Hrest⟩
      ihave #Hm0 := isMessage_propMsg γ.raft d $$ Hent
      ihave #Hm1 := isMessage_propose_from γ.raft propMsgM [propEntryM d] id $$ Hm0
      -- (step 4) a traced node's bounds: the ceiling within the budget, the fit
      icases headRest_termLB γ nv rs ac rc' rdv' $$ Hrest with ⟨#Hlbp, Hrest⟩
      imod termLB_rb γ.bud rs.tc ⊤ (by solve_ndisj) $$ Hbud Hlbp with %Hrbp
      wp_apply wp_rn_raft_Step_prop_g wp_raft_Step hb γ.raft nv.rn' id rs r pm.m'
        ⟨{ propMsgM with From' := id }, [propEntryM d], none, [], []⟩ rfl rfl rfl
        (fun h => ⟨fun e he => by simp only [List.mem_singleton] at he; subst he; rfl,
          tc_bound Hrbp (Hrb h), Hfit h⟩) $$ [$Hrn $Hrnraft $Hm $Hm1 Htk $Hlc1] as %err ⟨Hrn, #Hstep⟩
      · iapply (BigSepL.bigSepL_singleton (Φ := fun _ e => entTk (GF := GF) γ.raft e)).2
        iexact Htk
      ihave %Hrnn := isChan_not_null $$ [Hho]
      · unfold isHandoff
        icases Hho with ⟨$, -⟩
      wp_if_destruct
      · exact absurd Hif Hrnn
      wp_apply wp_handoff_send (t := go.error) γr pm.result' stepErr
        iprop(True) iprop(True) err $$ [$Hho $Hprod] as Hprod
      · iframe Hstep
      wp_apply wp_handoff_close (t := go.error) γr pm.result' stepErr
        iprop(True) iprop(True) true $$ [$Hho $Hprod]
      · simp only [↓reduceIte]
        itrivial
      wp_for_post
      iframe HΦ n r Hpend Hlive
      iexists nv.propc', rc', ac, rdv', ld'
      iframe propc readyc advancec rd lead Hrtk
      isplitr
      · ipureintro; right; rfl
      unfold runHead
      iexists rs
      iframe Hrn Hrest
    · -- a proposal forwarded by a peer (2026-10-10): no result channel
      iunfold fwdP at Hfwd
      icases Hfwd with ⟨%st, Hm, %Hty, #Hm0, Htk, #Hfg⟩
      icases msgInC_store_From _ _ _ _ $$ Hm with ⟨%pf, Hpf, Hback⟩
      wp_auto_lc 1
      imod cellRO_alloc $$ «$r0» with #c0
      ihave Hm := Hback $$ %_ %id Hpf c0
      ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
      iunfold runHead at Hhead
      icases Hhead with ⟨%rs, Hrn, Hrest⟩
      ihave #Hm1 := isMessage_propose_from γ.raft st.msg st.ents id $$ Hm0
      -- (step 4) a traced node's bounds, and the forwarded entries normal (`fwdP`'s gate)
      icases headRest_termLB γ nv rs ac rc' rdv' $$ Hrest with ⟨#Hlbp, Hrest⟩
      imod termLB_rb γ.bud rs.tc ⊤ (by solve_ndisj) $$ Hbud Hlbp with %Hrbp
      ihave %Hnorm := fwdGate_pure γ.raft st $$ Hfg
      wp_apply wp_rn_raft_Step_prop_g wp_raft_Step hb γ.raft nv.rn' id rs r pm.m'
        { st with msg := { st.msg with From' := id } } Hty.1 rfl Hty.2
        (fun h => ⟨Hnorm h, tc_bound Hrbp (Hrb h), Hfit h⟩) $$ [$Hrn $Hrnraft $Hm $Hm1 $Htk $Hlc1] as %err ⟨Hrn, -⟩
      rw [Hres]
      wp_if_destruct
      rotate_left
      · exact absurd rfl Hif
      wp_for_post
      iframe HΦ n r Hpend Hlive
      iexists nv.propc', rc', ac, rdv', ld'
      iframe propc readyc advancec rd lead Hrtk
      isplitr
      · ipureintro; right; rfl
      unfold runHead
      iexists rs
      iframe Hrn Hrest
  -- `m := <-n.recvc`
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance,
      nv.recvc', γ.recvc
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply isHandshake_isChan $$ Hrecvc
    iapply handshake_receive_au γ.recvc nv.recvc' (netP γ id) iprop(True) _
      $$ [$Hlc1 $Hlc2] Hrecvc []
    · itrivial
    inext
    iintro %ml Hnet
    iunfold netP at Hnet
    icases Hnet with (⟨%st, Hm, %Hok, #Hxf, #Hf3n, #Hmsg, #Hreply, #Hstepped, #Hsnap, #Hlbm, Hcred, Htc, Hng⟩ | Hhup)
    rotate_left
    · -- (2026-10-29, stage U7) `Campaign`'s `MsgHup`: its tick credit raises the term ceiling by
      -- one, past the campaign's term (as a tick's)
      iunfold hupP at Hhup
      icases Hhup with ⟨Hm, Htc⟩
      generalize Hst : hupSt = st
      wp_auto_lc 1
      ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
      iunfold runHead at Hhead
      icases Hhead with ⟨%rs, Hrn, Hrest⟩
      wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_IsResponseMsg _ (by rw [← Hst]; simp [hupSt]) as %b2 _
      wp_if_destruct
      all_goals try (
        wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
        wp_apply wp_IsLocalMsgTarget st.msg.From'
        wp_if_destruct)
      all_goals try (
        icases ownRawNode_borrow γ.raft nv.rn' id rs r $$ Hrn Hrnraft with ⟨%cf, %s, Hphys, Hback⟩
        icases ownRaftPhysC_tracker_same cf r id s $$ Hphys with
          ⟨%tv, Htrkf, Htrk, Hback2⟩
        icases ownTrackerC_progress_map cf tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
        try wp_auto
        wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
        try wp_auto
        wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ _
          st.msg.From' _ $$ Hprs with -
        ihave Hphys := Hback2 $$ %tv Htrkf Htrk
        ihave Hrn := Hback $$ Hphys
        wp_if_destruct)
      -- filtered out: `break`
      all_goals try (
        wp_for_post
        iframe HΦ n r Hpend Hlive
        iexists pc', rc', ac, rdv', ld'
        iframe propc readyc advancec rd lead Hrtk
        isplitr
        · ipureintro; exact Hpc'
        unfold runHead
        iexists rs
        iframe Hrn Hrest)
      -- `r.Step(m)`
      all_goals (
        try wp_auto
        icases headRest_termLB γ nv rs ac rc' rdv' $$ Hrest with ⟨#Hlb', Hrest⟩
        icases headRest_flw γ nv rs ac rc' rdv' $$ Hrest with ⟨%Hflw, Hrest⟩
        imod budget_spend γ.bud rs.tc ⊤ (by solve_ndisj) $$ Hbud Htc Hlb' with ⟨%Hb, #Hlb1⟩
        icases ownRawNode_term_tc γ.raft nv.rn' id rs $$ Hrn with ⟨%Htt, Hrn⟩
        ihave Hrn := ownRawNode_raise_tc γ.raft nv.rn' id rs (rs.tc + W64 1) (by word) $$ Hrn
        imod termLB_rb γ.bud (rs.tc + W64 1) ⊤ (by solve_ndisj) $$ Hbud Hlb1 with %Hrb1
        wp_apply wp_rn_raft_Step_hup_g wp_raft_Step hb γ.raft nv.rn' id { rs with tc := rs.tc + W64 1 }
          r ml st Hst.symm (by simp only; word) Hflw
          (fun h => ⟨tc_bound Hrb1 (Hrb h), Hfit h⟩) $$ [Hrn Hm Hlc1] as %err %t ⟨Hrn, %Ht⟩
        · iframe Hrn Hm Hrnraft Hlc1
        ihave Hrest := headRest_term γ nv rs ac rc' rdv' t (rs.tc + W64 1) $$ Hrest Hlb1
        try wp_auto
        wp_for_post
        iframe HΦ n r Hpend Hlive
        iexists pc', rc', ac, rdv', ld'
        iframe propc readyc advancec rd lead Hrtk
        isplitr
        · ipureintro; exact Hpc'
        unfold runHead
        iexists { { rs with tc := rs.tc + W64 1 } with term := t }
        iframe Hrn Hrest)
    have Hty0 : 0 ≤ sint.Z st.msg.Type' := netStepTypes_nonneg Hok.1
    wp_auto_lc 1
    ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
    iunfold runHead at Hhead
    icases Hhead with ⟨%rs, Hrn, Hrest⟩
    -- (out_size C3) read through half of it (`msgInC_halfD`), rebuilt for the step
    icases msgInC_halfD _ ml st $$ Hm with ⟨Hm, Hmb⟩
    -- `IsResponseMsg(m.GetType()) && !IsLocalMsgTarget(m.GetFrom()) &&
    -- r.trk.Progress[m.GetFrom()] == nil`
    wp_apply wp_GetType.1 ml _ _ _ _ $$ [$Hm] as Hm
    wp_apply wp_IsResponseMsg _ Hty0 as %b2 _
    wp_if_destruct
    all_goals try (
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      wp_apply wp_IsLocalMsgTarget st.msg.From'
      wp_if_destruct)
    all_goals try (
      icases ownRawNode_borrow γ.raft nv.rn' id rs r $$ Hrn Hrnraft with ⟨%cf, %s, Hphys, Hback⟩
      icases ownRaftPhysC_tracker_same cf r id s $$ Hphys with
        ⟨%tv, Htrkf, Htrk, Hback2⟩
      icases ownTrackerC_progress_map cf tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
      try wp_auto
      wp_apply wp_GetFrom.1 ml _ _ _ _ $$ [$Hm] as Hm
      try wp_auto
      wp_apply wp_map_lookup1 go.uint64 (go.GoType.PointerType tracker.Progress.ty) _ _
        st.msg.From' _ $$ Hprs with -
      ihave Hphys := Hback2 $$ %tv Htrkf Htrk
      ihave Hrn := Hback $$ Hphys
      wp_if_destruct)
    -- filtered out: `break`
    all_goals try (
      wp_for_post
      iframe HΦ n r Hpend Hlive
      iexists pc', rc', ac, rdv', ld'
      iframe propc readyc advancec rd lead Hrtk
      isplitr
      · ipureintro; exact Hpc'
      unfold runHead
      iexists rs
      iframe Hrn Hrest)
    -- `r.Step(m)`
    all_goals (
      try wp_auto
      ihave Hm := Hmb $$ Hm
      icases headRest_termLB γ nv rs ac rc' rdv' $$ Hrest with ⟨#Hlb', Hrest⟩
      icases headRest_flw γ nv rs ac rc' rdv' $$ Hrest with ⟨%Hflw, Hrest⟩
      -- the budget covers the step: a `MsgTimeoutNow` spends its tick credit; (2026-10-17) the
      -- term ceiling raised to the bound, past the message's term (a granted pre-vote answers at
      -- it) and a transfer's campaign
      imod budget_step γ.bud rs.tc st.msg.Term' (st.msg.Type' = MsgTimeoutNow) ⊤ (by solve_ndisj)
        $$ Hbud Hlb' Hlbm Htc with ⟨%Hbnd, %tb, #Hlbtb, %Htb⟩
      have Htb1 := Int.le_max_left (uint.Z rs.tc) (uint.Z st.msg.Term')
      have Htb2 := Int.le_max_right (uint.Z rs.tc) (uint.Z st.msg.Term')
      have Hite : (0 : Int) ≤ (if st.msg.Type' = MsgTimeoutNow then 1 else 0) := by split <;> decide
      icases ownRawNode_term_tc γ.raft nv.rn' id rs $$ Hrn with ⟨%Htt, Hrn⟩
      ihave Hrn := ownRawNode_raise_tc γ.raft nv.rn' id rs tb (by omega) $$ Hrn
      icases ownRawNode_mode γ.raft nv.rn' id _ $$ Hrn with ⟨%Hmd, Hrn⟩
      imod termLB_rb γ.bud tb ⊤ (by solve_ndisj) $$ Hbud Hlbtb with %Hrbtb
      wp_apply wp_rn_raft_Step_net_g wp_raft_Step hb γ.raft nv.rn' id { rs with tc := tb } r ml st Hok
        (by simp only; omega)
        (fun h => by simp only; rw [ite_eq_left h] at Htb; omega) Hflw
        (fun h => ⟨tc_bound Hrbtb (Hrb h), Hfit h⟩) $$ [Hrn Hm Hcred Hlc1 Hng] as %err %t ⟨Hrn, %Ht⟩
      · iframe Hrn Hm Hrnraft Hxf Hf3n Hmsg Hreply Hsnap Hcred Hlc1 Hng
      ihave Hrest := headRest_step γ nv rs ac rc' rdv' t tb (decide (st.msg.Type' = MsgSnap))
        $$ Hrest Hlbtb [Hstepped]
      · rw [Hgid]; iexact Hstepped
      try wp_auto
      wp_for_post
      iframe HΦ n r Hpend Hlive
      iexists pc', rc', ac, rdv', ld'
      iframe propc readyc advancec rd lead Hrtk
      isplitr
      · ipureintro; exact Hpc'
      unfold runHead
      iexists { { rs with tc := tb } with
        term := t, psnap := rs.psnap || decide (st.msg.Type' = MsgSnap) }
      iframe Hrn Hrest)
  -- `cc := <-n.confc` (2026-10-13): a conf change that leaves the configuration unchanged
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance,
      nv.confc', γ.confc
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply isHandshake_isChan $$ Hconfc
    iapply handshake_receive_au γ.confc nv.confc' (confcP γ) iprop(True) _
      $$ [$Hlc1 $Hlc2] Hconfc []
    · itrivial
    inext
    iintro %cc HP
    iunfold confcP at HP
    icases HP with ⟨%ccs, Hccs, HP⟩
    wp_auto_lc 1
    ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
    iunfold runHead at Hhead
    icases Hhead with ⟨%rs, Hrn, Hrest⟩
    icases headRest_mode γ nv rs ac rc' rdv' $$ Hrest with ⟨%Hrm, Hrest⟩
    icases ownRawNode_mode γ.raft nv.rn' id rs $$ Hrn with ⟨%Hmd, Hrn⟩
    icases HP with (%Hn | ⟨%ds, %ca, %cfg, %k, %e, %cs', %Mc, %Hpre, #HMc, #Hdlb, Hcap, Hccq, %Hkeepc⟩)
    · -- the static mode: a shrinking change (2026-10-13); (step 4) untraced (a traced node is
      -- dynamic, `RunTracedOk`)
      have HtrG : γ.raft.reTrace = none := by
        refine Classical.byContradiction (fun h => ?_)
        have := (Hrok h).1
        rw [Hn.1] at this; cases this
      have Hstatic : γ.raft.reDyn = none := Hmd.1 (Hrm.trans Hn.1)
      have Hgm := Hn.1
      have Hn := Hn.2
      -- `_, okBefore := r.trk.Progress[r.id]`: the node is a voter
      icases ownRawNode_borrow_in γ.raft nv.rn' id rs r Hstatic HtrG $$ Hrn Hrnraft
        with ⟨%s, %Hin, Hphys, Hback⟩
      icases ownRaftPhys_tracker_same _ r id _ $$ Hphys with ⟨%tv, Htrkf, Htrk, Htb⟩
      icases ownTrackerC_progress_map _ _ _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
      wp_auto
      wp_apply wp_map_lookup2 $$ Hprs as -
      ihave Hphys := Htb $$ %tv Htrkf Htrk
      ihave Hrn := Hback $$ Hphys
      have Hb : (s.progress !! id).isSome = true := by
        have := (GMap.elem_of_dom s.progress id).1
          (by rw [Hdom]; exact (GMap.elem_of_subseteq _ _).1 (incoming_sub_ids _) _ Hin)
        obtain ⟨v, hv⟩ := this; rw [hv]; rfl
      rw [Hb]
      try wp_auto
      -- `cs := r.applyConfChange(cc)`
      wp_apply wp_rn_raft_applyConfChange (raft.applyConfChange.specU_of_tracedSpec hCC) γ.raft nv.rn' id rs r cc ccs
        Hstatic Hn
        HtrG $$ [$Hrn $Hrnraft $Hccs $Hlc1] as %cs %xs %ls ⟨Hrn, -, Hcsp, %Hcs⟩
      -- `_, okAfter := r.trk.Progress[r.id]`: still a voter
      icases ownRawNode_borrow_in γ.raft nv.rn' id rs r Hstatic HtrG $$ Hrn Hrnraft
        with ⟨%s2, %Hin2, Hphys, Hback⟩
      try wp_auto
      icases ownRaftPhys_tracker_same _ r id _ $$ Hphys with ⟨%tv2, Htrkf, Htrk, Htb⟩
      icases ownTrackerC_progress_map _ _ _ $$ Htrk with ⟨#Hprs2, %Hdom2, Htrk⟩
      wp_auto
      wp_apply wp_map_lookup2 $$ Hprs2 as -
      ihave Hphys := Htb $$ %tv2 Htrkf Htrk
      ihave Hrn := Hback $$ Hphys
      have Hb2 : (s2.progress !! id).isSome = true := by
        have := (GMap.elem_of_dom s2.progress id).1
          (by rw [Hdom2]; exact (GMap.elem_of_subseteq _ _).1 (incoming_sub_ids _) _ Hin2)
        obtain ⟨v, hv⟩ := this; rw [hv]; rfl
      rw [Hb2]
      wp_auto_lc 3
      -- `select { case n.confstatec <- cs: case <-n.done: }`
      wp_apply_core chan.wp_select_blocking
      iapply BigAndL.bigAndL_cons.2
      isplit
      · simp only [chan.blockingClausePre]
        iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance,
          nv.confstatec', γ.confstatec, _
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        isplitr
        · iapply isHandshake_isChan $$ Hconfstatec
        iapply handshake_send_au γ.confstatec nv.confstatec' _ (confstateP γ) iprop(True)
          $$ [$Hlc1 $Hlc2 $Hlc3] Hconfstatec [Hcsp]
        · unfold confstateP
          iexists ConfStateM.mk xs ls [] [] false
          iframe Hcsp
          ileft
          ipureintro; exact ⟨Hgm, Hcs.1, Hcs.2, rfl, rfl, rfl⟩
        inext
        iintro -
        wp_auto
        wp_for_post
        iframe HΦ n r Hpend Hlive
        iexists pc', rc', ac, rdv', ld'
        iframe propc readyc advancec rd lead Hrtk
        isplitr
        · ipureintro; exact Hpc'
        unfold runHead
        iexists rs
        iframe Hrn Hrest
      iapply BigAndL.bigAndL_cons.2
      isplit
      · simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nv.done', γ.done
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply ownBroadcastChan_is_chan _ _ _ _ $$ Hdone
        iapply node_done_recv_live_au γ nv.done' 1 _ $$ Hlive Hdone
      iapply BigAndL.bigAndL_nil.2
      itrivial
    -- (2026-10-15, stage N) the dynamic mode: the next committed conf entry's change
    obtain ⟨Hdy, Hpre⟩ := Hpre
    obtain ⟨dec, c0, h0, h1, Hgm⟩ : ∃ dec c0 h0 h1, γ.mode = .dyn dec c0 h0 h1 := by
      cases h : γ.mode with
      | static => rw [h] at Hdy; cases Hdy
      | dyn dec c0 h0 h1 => exact ⟨dec, c0, h0, h1, rfl⟩
    have Hp := Hpre dec c0 h0 h1 Hgm
    have hm : rs.mode = .dyn dec c0 h0 h1 := Hrm.trans Hgm
    -- the driver's view agrees with `run`'s: the change's premises at the `RawNode`; the shared
    -- configuration moves to the entry applied
    icases headRest_cfg γ nv rs ac rc' rdv' cs' (k + 1) $$ Hrest with ⟨Hcfg, Hrestb⟩
    -- (step 4) the driver's view is `run`'s, so the change keeps `run`'s configuration at a traced node
    icases runCfg_cap_agree γ rs ca cfg $$ Hcfg Hcap with ⟨%Hcfgeq, Hcfg, Hcap⟩
    icases runCfg_confc γ rs ds ca cfg _ k e cs' dec c0 h0 h1 Hgm Mc Hp.1 Hp.2 $$ Hcfg Hdlb HMc Hcap
      with ⟨%Mr, %b', #HMr, %Hp', Hupd⟩
    imod Hupd with ⟨Hcfg, Hcap, #Hcamlb⟩
    ihave Hrest := Hrestb $$ %(rs.bpend && b') Hcfg
    -- `_, okBefore := r.trk.Progress[r.id]`
    icases ownRawNode_borrow γ.raft nv.rn' id rs r $$ Hrn Hrnraft with ⟨%cf, %s, Hphys, Hback⟩
    icases ownRaftPhysC_tracker_same cf r id s $$ Hphys with ⟨%tv, Htrkf, Htrk, Hback2⟩
    icases ownTrackerC_progress_map cf tv _ $$ Htrk with ⟨#Hprs, %Hdom, Htrk⟩
    wp_auto
    wp_apply wp_map_lookup2 $$ Hprs as -
    ihave Hphys := Hback2 $$ %tv Htrkf Htrk
    ihave Hrn := Hback $$ Hphys
    try wp_auto
    -- `cs := r.applyConfChange(cc)`
    -- (step 4) a traced node's bounds and no loan
    icases headRest_termLB γ nv _ ac rc' rdv' $$ Hrest with ⟨#Hlbc, Hrest⟩
    imod termLB_rb γ.bud rs.tc ⊤ (by solve_ndisj) $$ Hbud Hlbc with %Hrbc
    imod ownRawNode_trNoLoanG γ.raft nv.rn' id rs $$ Hrn with ⟨%Hnl, Hrn⟩
    wp_apply wp_rn_raft_applyConfChange_dyn_g hCC γ.raft nv.rn' id rs r cc ccs
      dec c0 h0 h1 hm k b' e cs' Mr Hp' (fun h => by rw [Hkeepc h, Hcfgeq])
      (fun h => ⟨tc_bound Hrbc (Hrb h), Hfit h, (Hnl h).1⟩)
      $$ [$Hrn $Hrnraft $Hccs $Hlc1 $HMr] as %cs %xs %os %ls %lns ⟨Hrn, -, Hcsp, %Hcs⟩
    -- `_, okAfter := r.trk.Progress[r.id]`
    icases ownRawNode_borrow γ.raft nv.rn' id _ r $$ Hrn Hrnraft with ⟨%cf2, %s2, Hphys, Hback⟩
    try wp_auto
    icases ownRaftPhysC_tracker_same cf2 r id s2 $$ Hphys with ⟨%tv2, Htrkf, Htrk, Hback2⟩
    icases ownTrackerC_progress_map cf2 tv2 _ $$ Htrk with ⟨#Hprs2, %Hdom2, Htrk⟩
    wp_auto
    wp_apply wp_map_lookup2 $$ Hprs2 as -
    ihave Hphys := Hback2 $$ %tv2 Htrkf Htrk
    ihave Hrn := Hback $$ Hphys
    try wp_auto
    -- `if okBefore && !okAfter { ... if !found { propc = nil } }`: the node removed
    wp_join iprop(∃ pc'' : GoChan, propc_ptr ↦ pc'' ∗ ⌜pc'' = chan.nil ∨ pc'' = nv.propc'⌝ ∗
        cs_ptr ↦ cs ∗ r_ptr ↦ r ∗
        csPts cs (DFrac.own 1) (ConfStateM.mk xs ls os lns cs'.cfg.autoLeave) true)
      at next with [propc cs r okAfter Hcsp]
    · by_cases Hb1 : (s.progress !! id).isSome = true
      · rw [decide_eq_true Hb1]
        wp_auto
        by_cases Hb2 : (s2.progress !! id).isSome = true
        · rw [decide_eq_true Hb2]
          wp_auto
          wp_join_done
          iexists pc'
          iframe propc cs r Hcsp
          ipureintro; exact Hpc'
        · rw [decide_eq_false Hb2]
          icases csPts_voters _ _ _ _ $$ Hcsp with ⟨%sv, %so, HV, Hv, HO, Ho, Hcsb⟩
          wp_auto
          -- `for _, sl := range [][]uint64{cs.Voters, cs.VotersOutgoing} { ... }`
          wp_apply wp_slice_literal (V := GoSlice) [sv, so]
          try (isplitr; (ipureintro; rfl))
          iintro %slp ⟨Hsl, -⟩
          simp only [go.arrayLiteralSize, List.foldl]
          rw [show (max (max ((0 : Int) + 1 + 1) 0) 0) = 2 by decide]
          wp_auto
          ihave IO : iprop(∃ (j : w64) (f : Bool) (slv : GoSlice),
              "i" ∷ i_ptr ↦ j ∗ "found" ∷ found_ptr ↦ f ∗ "sl" ∷ sl_ptr ↦ slv ∗
              "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 2⌝) $$ [i found sl]
          · iexists W64 0, _, _
            iframe i found sl
            ipureintro; decide
          wp_for IO
          wp_if_destruct
          all_goals try simp at Hif
          all_goals peel_hif
          · -- an iteration: `sl` is `cs.Voters` or `cs.VotersOutgoing`
            have Hj01 : j = W64 0 ∨ j = W64 1 := by
              have := Hj.1; revert Hif; word
            icases voters_pick sv so (DFrac.own 1) _ _ j Hj01 $$ Hv Ho with
              ⟨%v, %vs, %Hv, Hvs, Hpick⟩
            have Hbnd' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z (W64 2) := ⟨Hj.1, Hif⟩
            simp only [Hbnd', _root_.and_self]
            wp_apply wp_load_slice_index _ (sint.Z j) _ _ v Hbnd'.1 $$ [Hsl] with Hsl
            · iframe Hsl; ipureintro; exact Hv
            try wp_auto
            -- `for _, id := range sl { if id == r.id { found = true; break } }`
            ihave %Hvlen := ownSlice_len v (DFrac.own 1) vs $$ Hvs
            ihave II : iprop(∃ (j2 idv : w64) (f2 : Bool),
                "i" ∷ i_ptr ↦ j2 ∗ "id" ∷ id_ptr ↦ idv ∗ "found" ∷ found_ptr ↦ f2 ∗
                "%Hj2" ∷ ⌜0 ≤ sint.Z j2⌝) $$ [i id found]
            · iexists W64 0, _, _
              iframe i id found
              ipureintro; decide
            wp_for II
            wp_if_destruct
            all_goals try simp at Hif
            all_goals peel_hif
            · obtain ⟨x, Hx⟩ : ∃ x, vs[(sint.Z j2).toNat]? = some x :=
                ⟨_, List.getElem?_eq_getElem (by rw [Hvlen.1]; word)⟩
              have Hbnd2 : 0 ≤ sint.Z j2 ∧ sint.Z j2 < sint.Z v.len := ⟨Hj2, Hif⟩
              simp only [Hbnd2, _root_.and_self]
              wp_apply wp_load_slice_index v (sint.Z j2) vs (DFrac.own 1) x Hj2 $$ [Hvs] as Hvs
              · iframe Hvs; ipureintro; exact Hx
              try wp_auto
              wp_if_destruct
              · -- found: `break`, then the outer `break`
                wp_for_post
                wp_for_post
                wp_join_done
                icases Hpick $$ Hvs with ⟨Hv, Ho⟩
                ihave Hcsp := Hcsb $$ HV Hv HO Ho
                iexists pc'
                iframe propc cs r Hcsp
                ipureintro; exact Hpc'
              · wp_for_post
                iframe
                iexists j2 + W64 1, x, f2
                iframe
                ipureintro; word
            · -- the inner loop is done
              cases f2
              · wp_auto
                icases Hpick $$ Hvs with ⟨Hv, Ho⟩
                wp_for_post
                iframe
                iexists j + W64 1, false, v
                iframe
                ipureintro; word
              · wp_auto
                wp_for_post
                wp_join_done
                icases Hpick $$ Hvs with ⟨Hv, Ho⟩
                ihave Hcsp := Hcsb $$ HV Hv HO Ho
                iexists pc'
                iframe propc cs r Hcsp
                ipureintro; exact Hpc'
          · -- the outer loop is done
            ihave Hcsp := Hcsb $$ HV Hv HO Ho
            cases f <;> wp_auto
            · wp_join_done
              iexists chan.nil
              iframe propc cs r Hcsp
              ipureintro; left; rfl
            · wp_join_done
              iexists pc'
              iframe propc cs r Hcsp
              ipureintro; exact Hpc'
      · rw [decide_eq_false Hb1]
        wp_auto
        wp_join_done
        iexists pc'
        iframe propc cs r Hcsp
        ipureintro; exact Hpc'
    iintro ⟨%pc'', propc, %Hpc'', cs, r, Hcsp⟩
    wp_auto_lc 3
    -- `select { case n.confstatec <- cs: case <-n.done: }`
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.blockingClausePre]
      iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance,
        nv.confstatec', γ.confstatec, _
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · iapply isHandshake_isChan $$ Hconfstatec
      iapply handshake_send_au γ.confstatec nv.confstatec' _ (confstateP γ) iprop(True)
        $$ [$Hlc1 $Hlc2 $Hlc3] Hconfstatec [Hcap Hccq Hcsp]
      · unfold confstateP
        iexists ConfStateM.mk xs ls os lns cs'.cfg.autoLeave
        iframe Hcsp
        iright
        isplitr
        · ipureintro; rw [Hgm]; rfl
        iexists (k + 1, cs')
        iframe Hcap Hccq Hcamlb
        ipureintro; exact ⟨Hcs.1, Hcs.2.1, Hcs.2.2.1, Hcs.2.2.2, rfl⟩
      inext
      iintro -
      wp_auto
      wp_for_post
      iframe HΦ n r Hpend Hlive
      iexists pc'', rc', ac, rdv', ld'
      iframe propc readyc advancec rd lead Hrtk
      isplitr
      · ipureintro; exact Hpc''
      unfold runHead
      iexists { rs with cfg := cs', capplied := k + 1, bpend := rs.bpend && b' }
      iframe Hrn Hrest
    iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nv.done', γ.done
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan _ _ _ _ $$ Hdone
      iapply node_done_recv_live_au γ nv.done' 1 _ $$ Hlive Hdone
    iapply BigAndL.bigAndL_nil.2
    itrivial
  -- `<-n.tickc`
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nv.tickc', γ.tick
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Htickc
    iapply tick_rcv_au γ _ $$ Htickinv Hlc1
    inext
    iintro Hcr
    wp_auto
    ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
    iunfold runHead at Hhead
    icases Hhead with ⟨%rs, Hrn, Hrest⟩
    icases headRest_termLB γ nv rs ac rc' rdv' $$ Hrest with ⟨#Hlb', Hrest⟩
    icases headRest_flw γ nv rs ac rc' rdv' $$ Hrest with ⟨%Hflw, Hrest⟩
    -- (2026-10-17) the tick credit raises the term ceiling by one: the tick may (pre-)campaign
    imod budget_spend γ.bud rs.tc ⊤ (by solve_ndisj) $$ Hbud Hcr Hlb' with ⟨%Hb, #Hlb1⟩
    icases ownRawNode_term_tc γ.raft nv.rn' id rs $$ Hrn with ⟨%Htt, Hrn⟩
    ihave Hrn := ownRawNode_raise_tc γ.raft nv.rn' id rs (rs.tc + W64 1) (by word) $$ Hrn
    imod termLB_rb γ.bud (rs.tc + W64 1) ⊤ (by solve_ndisj) $$ Hbud Hlb1 with %Hrb1
    wp_apply wp_RawNode_Tick γ.raft nv.rn' id
      { rs with tc := rs.tc + W64 1 } (by simp only; word)
      Hflw (fun h => ⟨tc_bound Hrb1 (Hrb h), Hfit h⟩) $$ [$Hrn] as %t H
    iNamed H
    ihave Hrest := headRest_term γ nv rs ac rc' rdv' t (rs.tc + W64 1) $$ Hrest Hlb1
    wp_for_post
    iframe HΦ n r Hpend Hlive
    iexists pc', rc', ac, rdv', ld'
    iframe propc readyc advancec rd lead Hrtk
    isplitr
    · ipureintro; exact Hpc'
    unfold runHead
    iexists { { rs with tc := rs.tc + W64 1 } with term := t }
    iframe Hrn Hrest
  -- `readyc <- rd`
  iapply BigAndL.bigAndL_cons.2
  isplit
  · rcases Hchans.1 with Hrc | Hrc <;> subst Hrc
    · iright
      iapply chan.nilClausePre_send _ rdv' _ rfl
    ileft
    simp only [chan.blockingClausePre]
    iexists Ready, inferInstance, inferInstance, inferInstance, inferInstance,
      nv.readyc', γ.readyc, rdv'
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply isHandshake_isChan $$ Hreadyc
    icases runMid_ready γ id nv ac rdv' Hrdy_nn Hadv_nn $$ Hmid with
      ⟨%Hac, %rs, ⟨#Hlb', #Hstepped⟩, %Hrs, Hdlv, Hrof, Hcfg, Hdr, Hst⟩
    subst Hac
    obtain ⟨⟨Hstor, Hfloor⟩, Hsteps, Hunp, Hsl0⟩ := Hrs
    -- (D22 S-d4) what `runCfg` says of snapshots
    icases runCfg_snap γ rs $$ Hcfg with ⟨%Hsnp, Hcfg⟩
    -- the `Ready` to send, fresh or stale (then it holds no messages, no entries and no snapshot)
    ihave Hg : iprop(∃ (ce es : List EntryM) (ms : List QMsg) (L : Option SnapLoan),
        ownRawNodeReady γ.raft nv.rn' id rs rdv' ce es ms false L ∗
        entsRO rdv'.CommittedEntries' ce ∗ isCommitted γ.raft (rs.delivered ++ ce) ∗
        entsROz γ.raft.maxData.isSome rdv'.Entries' es ∗ rdv'.Messages' ↦* ms.map QMsg.loc ∗
        ([∗list] q ∈ ms, msgOwnZ γ.raft.maxData.isSome q.loc (readyDq q.st) q.st) ∗
        (∃ sts : List ReadStateM, readStatesPts rdv'.ReadStates' sts ∗
          [∗list] st ∈ sts, readStateRaw γ.raft st) ∗
        (∃ h : HardStateM, hsOptC rdv'.HardState' h ∗
          hsWit γ.raft (phsNext rs.phs h) (dlvAfter rs.delivered ce L).length) ∗
        rdSnapOut γ.raft rs rdv' ce es L ∗
        ⌜(∀ q ∈ ms, uint.Z q.st.msg.Term' ≤ uint.Z rs.tc) ∧ (rs.psnap = false → L = none)⌝)
      $$ [Hst]
    · icases Hst with (⟨%ce, %es, %ms, %L, Hrn, Hf⟩ | ⟨Hrn, Hstale⟩)
      · iunfold freshOk at Hf
        icases Hf with ⟨#Hce, #Hcommitted, #Hents, Hmsgs, -, Hown, #Hrsts, #Hhd,
          Hsnz, %Hfacts⟩
        iexists ce, es, ms, L
        iframe Hrn Hce Hcommitted Hents Hmsgs Hown Hrsts Hhd Hsnz
        ipureintro; exact Hfacts
      · icases ownRawNodeIdle_facts γ.raft nv.rn' id rs Hsl0 $$ Hrn with ⟨%Hidf, Hrn⟩
        iunfold staleOk at Hstale
        icases Hstale with
          ⟨%ce, %es, %k, %hrd, #Hrdself, #Hrdsoft, #Hrdh, #Hhsw, #Hce, Hce_cap, #Hcommitted, #Hents, #Hrsts,
            %Hsf⟩
        icases Hrsts with ⟨%sts, #Hrs, #Hrs_ok⟩
        obtain ⟨Hrdz', Hes, Hshape, Hk, Hce_ok, Hhlb, Hphl⟩ := Hsf
        -- (D22 S-d4) no snapshot: the node is idle (`unst` off)
        have Hrdz : rdv'.Snapshot' = null := by
          by_cases h : rdv'.Snapshot' = null
          · exact h
          · have := Hrdz' h
            rw [Hidf.2] at this
            exact absurd this (by simp)
        have Hes0 : es = [] := by
          by_cases h : es = []
          · exact h
          · have := Hes h
            rw [Hidf.2] at this
            exact absurd this (by simp)
        have Hk0 : k = 0 := by have := Hidf.1; omega
        subst Hes0 Hk0
        -- (D22l) its hard state's witness, for `prevHardSt`
        ihave #Hrdw := phsWit_of_hsWit_next γ.raft rs.phs hrd _ $$ Hhsw
        ihave #Hself : readySelf γ.raft id rdv'.SoftState' $$ []
        · rw [← Hgid]; iexact Hrdself
        ihave Hrn := ownRawNodeIdle_ready γ.raft nv.rn' id rs rdv' ce sts hrd Hsteps Hunp Hrdz
          Hce_ok Hhlb Hphl $$ Hself Hrdsoft Hrdh Hrdw Hce Hce_cap Hents Hcommitted Hrs Hrn
        ihave #Hents := entsROz_of_nil γ.raft.maxData.isSome _ $$ Hents
        iexists ce, [], [], none
        iframe Hrn Hce Hcommitted Hents
        isplitl []
        · rw [List.map_nil]
          iapply ownSlice_of_shape (V := Loc) rdv'.Messages' (DFrac.own 1) Hshape
        isplitl []
        · iapply BigSepL.bigSepL_nil.2
          iempintro
        isplitr
        · iexists sts
          iframe Hrs Hrs_ok
        isplitr
        · iexists hrd
          simp only [dlvAfter]
          iframe Hrdh Hhsw
        isplitr
        · simp only [rdSnapOut]; ipureintro; exact Hrdz
        ipureintro; exact ⟨by simp, fun _ => rfl⟩
    icases Hg with
      ⟨%ce, %es, %ms, %L, Hrn, #Hce, #Hcommitted, #Hents, Hmsgs, Hown, #Hrsts,
        ⟨%h, #Hhh, #Hhw⟩, Hsnz, %Hfacts⟩
    icases rdSnapOut_pure γ.raft rs rdv' ce es L $$ Hsnz with ⟨%HLo, Hsnz⟩
    -- (raft-final phase 2) the batch's indices, and a snapshot's certificate (a `⊤` update first)
    icases ownRawNodeReady_batch γ.raft nv.rn' id rs rdv' ce es ms false L $$ Hrn with ⟨%Hbatch, Hrn⟩
    icases runCfg_sn γ rs $$ Hcfg with ⟨%Hsnγ, Hcfg⟩
    -- (2026-11-01, durability stage II (n)) the batch's entered term, within the budget
    icases (persistent_entails_left (ownRawNodeReady_term_tc γ.raft nv.rn' id rs rdv' ce es
      ms false L h)) $$ [$Hhh $Hrn] with ⟨⟨-, Hrn⟩, %Htc⟩
    -- (2026-11-01, durability stage II (n)) the cut's resources: `run`'s share of the generation,
    -- its half of `dur`, `bw`, the generation's free queue
    iunfold nodeLiveRaw at Hlive
    icases Hlive with ⟨Hlv, Hsl⟩
    icases durRest_false_open γ rs $$ Hdr with ⟨Hdur, ⟨%Wb, Hbw⟩, Hfree⟩
    ihave Hsl : genView γ.raft id γ.cx (1 : Qp).half γ.gen $$ [Hsl]
    · rw [← Hgid]; iexact Hsl
    ihave Hfree : slotFree γ.raft id γ.gen $$ [Hfree]
    · rw [← Hgid]; iexact Hfree
    -- (2026-11-21, the crash invariant) the send's update lends the crash token (Perennial's
    -- channel updates are crash-token updates): the cut below needs it
    iapply sendAu_ncfupd
    unfold ncfupd
    iintro Hnc
    ihave Hcx : iprop(|={⊤}=> (□ ∀ l : SnapLoan, ⌜L = some l⌝ -∗
        raftSnapCertD γ.raft (snapTrip l.snap l.snap.Metadata'.ConfState'.lists)) ∗
        ownRawNodeReady γ.raft nv.rn' id rs rdv' ce es ms false L) $$ [Hrn]
    · cases L with
      | none =>
        imodintro; iframe Hrn; imodintro; iintro %l %h; cases h
      | some l0 =>
        imod ownRawNodeReady_loanCert γ.raft nv.rn' id rs rdv' ce es ms false l0 $$ Hrn
          with ⟨#Hc, Hrn⟩
        imodintro; iframe Hrn; imodintro; iintro %l %h; cases h; iexact Hc
    imod Hcx with ⟨#Hcert, Hrn⟩
    -- (2026-10-16, stage R7a) the `Ready`'s soft state, read-only for the application
    icases ownRawNodeReady_softStateRO γ.raft nv.rn' id rs rdv' ce es ms false L $$ Hrn
      with ⟨#Hss, Hrn⟩
    -- (2026-10-26, D22 J2, R-loc) a snapshot handed out is local to the node
    ihave #Hlloc : iprop(□ ∀ l : SnapLoan, ⌜L = some l⌝ -∗
        (snapLocal γ.raft id l.snap.Metadata'.Index' ∗
        ⌜(γ.raft.reBoot.length : Int) < uint.Z l.snap.Metadata'.Index'⌝) ∗ restoredSnapSource γ.raft id (snapId l.snap)) $$ [Hrn]
    · cases L with
      | none => imodintro; iintro %l %h; cases h
      | some l0 =>
        icases ownRawNodeReady_loanLoc γ.raft nv.rn' id rs rdv' ce es ms false l0 $$ Hrn
          with ⟨#Hx, -⟩
        imodintro; iintro %l %h; cases h; iexact Hx
    -- (2026-10-26, D22 J6a; J7b's raft part) a snapshot handed out ends its committed log
    ihave %Hllast : ⌜∀ l : SnapLoan, L = some l → plogLast base0 l.dlv = snapId l.snap⌝ $$ [Hrn]
    · cases L with
      | none => ipureintro; intro l h; cases h
      | some l0 =>
        icases ownRawNodeReady_loanLast γ.raft nv.rn' id rs rdv' ce es ms false l0 $$ Hrn
          with ⟨%Hx, -⟩
        ipureintro; intro l h; cases h; exact Hx
    -- (2026-10-28, the decision switch) the loan's decisions, for the driver's `Advance`
    icases ownRawNodeReady_loanDec γ.raft nv.rn' id rs rdv' ce es ms false L $$ Hrn
      with ⟨#Hld, Hrn⟩
    -- (2026-11-01, durability stage II (k)/(n)) the hand-out and the cut, inside the send's update
    ihave %Hboot : ⌜γ.raft.reBoot.length ≤ uint.nat (phsNext rs.phs h).Commit'⌝ $$ [Hrn]
    · icases ownRawNodeReady_floor γ.raft nv.rn' id rs rdv' ce es ms L $$ Hrn with ⟨%hrd, #Hh, %Hle⟩
      ihave %HhhEq := hsOptC_agree rdv'.HardState' hrd h $$ [Hh Hhh]
      · isplitl [] <;> iassumption
      ipureintro
      rw [HhhEq] at Hle
      have := uint_nat_eq (phsNext rs.phs h).Commit'
      omega
    ihave #HhhO := hsOptC_hsOpt _ _ $$ Hhh
    ihave #Hself := ownRawNodeReady_self γ.raft nv.rn' id rs rdv' ce es ms false L $$ Hrn
    imod ownRawNodeReady_handout ⊤ γ.raft nv.rn' id rs rdv' ce es ms L γ.cx (1 : Qp).half γ.gen h
      CoPset.subseteq_top CoPset.subseteq_top $$ HhhO Hnc Hsl Hfree Hrn
      with ⟨Hnc, %W, %ss, Hrn, Happ, #Hcef, #Hdk, Hcr, Htk, #Hri, Hsl, Hpb, #Hss1, %Hssn1, Hmw, #Hlead, #Hmss, #Hsrcs, #Hobs, %Hrf, %Hdtv, #Hlw⟩
    -- (step 4) the escrow's key for the handed-out messages (the driver's claim), at the commit
    imod rtk_keyG γ.raft γ.esc ms ⊤ (by solve_ndisj) $$ Hrtki Hrtk with ⟨Hrtk, Hel⟩
    imodintro
    iframe Hnc
    iapply handshake_send_au_upd (t := Ready.ty) γ.readyc nv.readyc' rdv' (readyP γ) iprop(True) _
      $$ [$Hlc1 $Hlc2 $Hlc3] Hreadyc
    -- (2026-10-15, stage N) the committed log handed out grows, a lower bound for the driver;
    -- (D22 S-d4) with a snapshot, to the committed log up to it; (U8 v2) with raft's certified
    -- terms of it
    have Hext : rs.delivered <+: dlvAfter rs.delivered ce L := by
      cases L with
      | none => exact List.prefix_append _ _
      | some l => exact (HLo.2 l rfl).2.2.1
    ihave #Hdk' : dlvKeysAt γ.sn rs.delivered.length
        ((dlvAfter rs.delivered ce L).drop rs.delivered.length) $$ []
    · rw [← Hsnγ]; iexact Hdk
    imod runCfg_extend γ rs { rs with delivered := rs.delivered ++ ce, psnap := false, slent := L }
      ce L Hsl0 rfl rfl rfl rfl rfl rfl rfl
      (fun l hl => ⟨(HLo.2 l hl).2.1, (HLo.2 l hl).2.2.1⟩) Hfacts.2 rfl _
      (List.prefix_iff_eq_append.1 Hext).symm $$ Hdk' Hcfg
      with ⟨Hcfg, #Hdlb, #Hdlk⟩
    iunfold rofFull at Hrof
    icases Hrof with ⟨%x, Hr1, Hr2⟩
    imod dghostVar_update_halves (rs.delivered, ce, es, phsNext rs.phs h, L) γ.rof x x $$ Hr1 Hr2
      with ⟨Hr1, Hr2⟩
    -- (2026-11-01, durability stage II (n)) `bw` at the batch's maps, the durable state and role it
    -- enters: a half with the batch (`readyCut`), a half kept
    imod dghostVar_update (W, (readyDurable rs.dur (phsNext rs.phs h) L es, roleAfter rs.role ss))
      γ.bw Wb $$ Hbw with Hbw
    icases dghostVar_halves γ.bw _ $$ Hbw with ⟨Hbw1, Hbw2⟩
    ihave Hmt := readyMsgs_termLB γ rs.tc ms Hfacts.1 $$ Hown Hlb'
    imodintro
    isplitl [Hdlv Hr1 Happ Hmsgs Hmt Hcr Htk Hsnz Hdur Hbw1 Hpb Hmw Hel]
    · unfold readyP
      iexists rs.delivered, ce, es, ms, rs.phs, phsNext rs.phs h, L
      iframe Hdlv Hr1 Hdlb Hdlk Hld
      isplitr [Hdur Hbw1 Hpb Hmw Hel]
      · cases L with
        | none =>
          simp only [readyDataL, readyData, rdSnapOut]
          icases Hsnz with %Hrdz
          ihave #Hhw' : hsWit γ.raft (phsNext rs.phs h) (rs.delivered ++ ce).length $$ []
          · iExactEq Hhw; rfl
          iframe Hce Hcommitted Hents Hmsgs Hmt Hcr Htk Hrsts Hhw' Hss Hri
          isplitl [Happ]
          · rw [← Hstor, ← Hsnγ]
            iexact Happ
          isplitr
          · icases Hcef with (%Hn | #Hcf)
            · exact absurd rfl Hn
            rw [← Hstor]; iexact Hcf
          isplitr
          · iexists h; iframe Hhh; ipureintro; rfl
          ipureintro; exact ⟨Hrdz, Hbatch⟩
        | some l =>
          simp only [readyDataL, readySnapData, rdSnapOut]
          icases Hsnz with ⟨Hhalf, #Hdc, %Hrns, %Hlo⟩
          ihave ⟨⟨#Hll, %Hbl⟩, #Hrestored⟩ : iprop((snapLocal γ.raft γ.id l.snap.Metadata'.Index' ∗
              ⌜(γ.raft.reBoot.length : Int) < uint.Z l.snap.Metadata'.Index'⌝) ∗ restoredSnapSource γ.raft γ.id (snapId l.snap)) $$ []
          · rw [Hgid]; iapply Hlloc $$ %l %rfl
          ihave #Hcl : raftSnapCertD γ.raft (snapTrip l.snap l.snap.Metadata'.ConfState'.lists) $$ []
          · iapply Hcert $$ %l %rfl
          ihave #Hhw' : hsWit γ.raft (phsNext rs.phs h) l.dlv.length $$ []
          · iExactEq Hhw; rfl
          have hp : rs.psnap = true := by
            cases h : rs.psnap
            · exact absurd (Hfacts.2 h) (by simp)
            · rfl
          ihave #HreadyEntered : snapStepped (GF := GF) γ.raft γ.id true $$ []
          · rw [← hp]; iexact Hstepped
          iframe Hce Hcommitted Hents Hmsgs Hmt Hcr Htk Hrsts Hhw' Hss Hri Hhalf Hdc Hll Hrestored Hcl HreadyEntered
          isplitr
          · iexists h; iframe Hhh; ipureintro; rfl
          isplitr
          · ipureintro; exact Hbl
          isplitr
          · ipureintro; exact Hrns
          isplitr
          · ipureintro; exact Hllast l rfl
          isplitr
          · ipureintro; exact Hlo
          rw [← Hstor, ← Hsnγ]
          iexact Happ
      -- the batch, cut; (2026-11-12) the escrow's element, gated (untraced: nothing)
      try imodintro
      isplitl [Hdur Hbw1 Hpb Hmw]
      rotate_left
      · iexact Hel
      unfold readyCut
      iexists (rs.dur, rs.role), readyDurable rs.dur (phsNext rs.phs h) L es, W, ss
      rw [Hgid]
      ihave #HsrcsN : readyMsgOrigins γ.raft id γ.sn ms $$ []
      · rw [← Hsnγ]; iexact Hsrcs
      ihave #HobsN : handoutOrigins γ.raft id γ.sn (phsNext rs.phs h).Term' ms (dlvAfter rs.delivered ce L).length (L.map (fun l => l.snap.Metadata'.Index')) $$ []
      · rw [← Hsnγ]; iexact Hobs
      iframe Hdur Hbw1 Hpb Hmw Hss1 Hself Hlead Hmss HsrcsN HobsN
      isplitr
      · ipureintro; rfl
      -- (2026-11-02, durability stage II (q)) the hand-out's `ReadyFacts`
      isplitr
      · iapply termLB_le γ.bud rs.tc _ (by rw [readyDurable_term]; exact Htc) $$ Hlb'
      isplitr
      · ipureintro; exact Hrf
      isplitr
      · ipureintro; exact ⟨Hdtv, Hboot⟩
      iexact Hlw
    inext
    iintro -
    wp_auto
    imod termLB_rb γ.bud rs.tc ⊤ (by solve_ndisj) $$ Hbud Hlb' with %Hrbr
    -- (#33 S4) at the node's state, outside the scope
    iunfold ownRawNodeReady at Hrn
    icases Hrn with ⟨%s0, Hrn⟩
    ihave Hsc0 := rnScopeAt_none (GF := GF) (γ := γ.raft) (id := id) { rs with bw := W } s0
    wp_apply wp_RawNode_acceptReady γ.raft nv.rn' id { rs with bw := W } rdv' ce es ms h L s0 none (fun _ h => by cases h)
      (fun h => ⟨tc_bound Hrbr (Hrb h), Hfit h⟩) $$ [$Hrn $Hsc0 $HhhO]
      as %steps %ss2 %qs' %ip' ⟨#Hss2, %Hssn2, ⟨%fp0, %gc0, Hrn, -⟩, Htoks, -⟩
    ihave Hrn := ownRawNodeAt_ownRawNode _ _ _ _ _ _ _ none rfl $$ Hrn
    -- (step 4) the deposit: the `Ready`'s tokens into the escrow, `run`'s half back at `none`
    imod rtk_depositG γ.raft γ.esc ms ⊤ (by solve_ndisj) $$ Hrtki Hrtk Htoks with Hrtk
    ihave %Hsse := softStateIs_agree rdv'.SoftState' ss ss2 Hssn1 Hssn2 $$ [$Hss1 $Hss2]
    subst Hsse
    icases ownRawNode_async γ.raft nv.rn' id _ $$ Hrn with ⟨%rnv, Hrnown, %Hasync, Hrnback⟩
    wp_auto
    rw [Hasync]
    wp_auto
    ihave Hrn := Hrnback $$ Hrnown
    ihave Hlive : nodeLiveRaw γ 1 $$ [Hlv Hsl]
    · iunfold nodeLiveRaw
      iframe Hlv
      rw [Hgid]; iexact Hsl
    wp_for_post
    iframe HΦ n r Hpend Hlive
    iexists pc', chan.nil, nv.advancec', rdv', ld'
    iframe propc readyc advancec rd lead Hrtk
    isplitr
    · ipureintro; exact Hpc'
    unfold runHead
    iexists { rs with bw := W, delivered := rs.delivered ++ ce, unpersisted := es, steps := steps,
                      outlb := 0, unst := false, phs := phsNext rs.phs h, psnap := false,
                      slent := L, dur := readyDurable rs.dur (phsNext rs.phs h) L es,
                      role := roleAfter rs.role ss }
    iframe Hrn
    unfold headRest
    ihave #Hclr := snapStepped_none (GF := GF) γ.raft γ.id
    iframe Hlb' Hclr
    isplitr
    · ipureintro; exact ⟨Hstor, Hfloor⟩
    isplitl [Hcfg]
    · iExactEq Hcfg; rfl
    iright
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitl [Hbw2]
    · iapply durRest_true_intro
      iexact Hbw2
    iexists rs.delivered, ce
    iframe Hr2
    ipureintro; rfl
  -- `<-advancec`
  iapply BigAndL.bigAndL_cons.2
  isplit
  · rcases Hchans.2 with Hac | Hac <;> subst Hac
    · iright
      iapply chan.nilClausePre_recv Unit _ _ rfl
    ileft
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      nv.advancec', γ.advancec
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply isAdvChan_isChan $$ Hadvancec
    icases runMid_busy γ id nv rc' rdv' Hadv_nn $$ Hmid with
      ⟨%rs, %d, %ce, Hrn, #Hlb', Hcfg, %Hrs, Hrof, Hdr⟩
    obtain ⟨⟨Hstor, Hfloor⟩, Hrc, Hunst, Hdel⟩ := Hrs
    subst Hrc
    icases runCfg_sn γ rs $$ Hcfg with ⟨%Hsnγ, Hcfg⟩
    -- (D19i part 1) the rendezvous raises the floor (`advInv`): `run`'s node goes in, comes
    -- back appended and raised; (D22 S-d4) or, after a snapshot `Ready`, with the loan's receipt
    iapply adv_recv_au γ nv.rn' id nv.advancec' _ $$ [$Hlc1 $Hlc2] Hadvancec [Hrn Hcfg Hrof Hdr Hrtk]
    · iunfold advDep
      isplitl [Hrn Hcfg Hrof Hdr]
      rotate_left
      · iexact Hrtk
      iunfold advDep0
      iexists rs, d, ce
      iframe Hrn Hlb' Hcfg Hrof
      isplitl [Hdr]
      · iapply durRest_true_open $$ Hdr
      ipureintro; exact ⟨⟨Hstor, Hsnγ, Hfloor⟩, Hunst, Hdel⟩
    inext
    iintro Hret
    iunfold advRet at Hret
    icases Hret with ⟨Hret, Hrtk⟩
    iunfold advRet0 at Hret
    icases Hret with ⟨%rs1, %ca_d, Hrn, ⟨#Hlb1, #Hstepped⟩, Hcfg, Hdlv, Hrofs, #Hcamlb, Hlr, Hdur, Hbw, #Hfr,
      Hfree, %Hr1, %HA⟩
    obtain ⟨Hstor1, Hunst1, Hunp1⟩ := Hr1
    wp_auto
    -- (2026-10-15, stage N) A1, from the driver's; (2026-10-28, stage U3d) dynamically after a
    -- snapshot `Ready`, its `ConfState` no auto-leave one (the driver's, `advanceP`)
    icases runCfgR_a1 γ rs1 ca_d HA $$ Hcfg Hcamlb with ⟨#HA1, Hcfg⟩
    -- (session bp7) a boot-pending node: nothing handed out past its configuration index
    icases runCfgR_bpend γ rs1 ca_d HA $$ Hcfg Hcamlb with ⟨%Hbpd, Hcfg⟩
    -- (2026-11-01, durability stage II (k)/(n)) the fragments *enter* minted, for `Advance`
    ihave #Hfr' : durFrags γ.raft id rs1.bw $$ []
    · rw [← Hgid]; iexact Hfr
    -- (step 4) a traced node's bounds and no loan
    imod termLB_rb γ.bud rs1.tc ⊤ (by solve_ndisj) $$ Hbud Hlb1 with %Hrba
    imod ownRawNode_trNoLoanG γ.raft nv.rn' id rs1 $$ Hrn with ⟨%Hnla, Hrn⟩
    wp_apply hAdv γ.raft nv.rn' id rs1 rdv' Hunp1 Hunst1 Hbpd
      (fun h => ⟨tc_bound Hrba (Hrb h), Hfit h, (Hnla h).1⟩)
      $$ [$Hrn $Hlr $HA1 $Hfr'] as %t %ca ⟨Hrn, %Ht1, %Ht2, %Hca, %Hcm⟩
    ihave Hcfg := runCfg_advance γ rs1 t ca Hca Hcm ca_d HA $$ Hcamlb Hcfg
    -- (D22 S-d4) the node after `Advance` (`advRS`): nothing queued, unpersisted or lent, the
    -- committed log handed out the driver's
    have Hadv : (advRS rs1 t ca).steps = [] ∧ (advRS rs1 t ca).unpersisted = [] ∧
        (advRS rs1 t ca).slent = none ∧ (advRS rs1 t ca).storage = rs1.storage ∧
        (advRS rs1 t ca).tc = rs1.tc ∧ (advRS rs1 t ca).delivered = rsDlv rs1 ∧
        (advRS rs1 t ca).phs = rs1.phs ∧ (advRS rs1 t ca).dur = rs1.dur ∧
        (advRS rs1 t ca).role = rs1.role ∧ (advRS rs1 t ca).bw = rs1.bw := by
      cases hs : rs1.slent with
      | none => simp [advRS, rsDlv, hs, Hunp1 hs]
      | some l => simp [advRS, rsDlv, hs]
    obtain ⟨Ha1, Ha2, Ha3, Ha4, Ha5, Ha6, Ha7, Ha8, Ha9, Ha10⟩ := Hadv
    ihave Hdr := durRest_false_intro γ rs1 $$ Hdur Hbw Hfree
    ihave Hdr := durRest_congr γ (rs := rs1) (rs' := advRS rs1 t ca) false Ha8 Ha9 Ha10 $$ Hdr
    wp_for_post
    iframe HΦ n r Hpend Hlive
    iexists pc', chan.nil, chan.nil, zero_val Ready, ld'
    iframe propc readyc advancec rd lead Hrtk
    isplitr
    · ipureintro; exact Hpc'
    unfold runHead
    iexists advRS rs1 t ca
    iframe Hrn
    unfold headRest
    rw [Ha5]
    have hps : (advRS rs1 t ca).psnap = rs1.psnap := by
      cases hs : rs1.slent <;> simp only [advRS, hs]
    rw [hps]
    iframe Hlb1 Hstepped Hcfg
    isplitr
    · ipureintro; rw [Ha4]
      refine ⟨Hstor1.1, ?_⟩
      cases hs : rs1.slent <;> simp only [advRS, hs] <;> exact Hstor1.2
    ileft
    isplitr
    · ipureintro; exact ⟨rfl, Ha1, Ha2, Ha3⟩
    iframe Hdr
    rw [Ha6, Ha7]
    iframe Hdlv
    isplitl [Hrofs]
    · unfold rofFull
      iexact Hrofs
    ileft; ipureintro; simp
  -- `c := <-n.status: c <- getStatus(r)` (2026-10-29, stage U7; until then refuted, `False`)
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists GoChan, inferInstance, inferInstance, inferInstance, inferInstance,
      nv.status', γ.status
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply isHandshake_isChan $$ Hstatus
    iapply handshake_receive_au γ.status nv.status' statusChP iprop(True) _
      $$ [$Hlc1 $Hlc2] Hstatus []
    · itrivial
    inext
    iintro %ch Hch
    iunfold statusChP at Hch
    icases Hch with ⟨%γc, #Hc⟩
    wp_auto
    ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
    iunfold runHead at Hhead
    icases Hhead with ⟨%rs, Hrn, Hrest⟩
    icases ownRawNode_borrow γ.raft nv.rn' id rs r $$ Hrn Hrnraft with ⟨%cf, %s, Hphys, Hback⟩
    wp_apply wp_getStatus cf r id s $$ [$Hphys] as %st ⟨Hst, Hphys⟩
    ihave Hrn := Hback $$ Hphys
    try wp_auto
    wp_bind (App (App (Val (chan.send _)) (Val _)) (Val _))
    iapply chan.wp_send ch st γc $$ []
    · iapply isHandshake_isChan $$ Hc
    iintro ⟨Hl1, Hl2, Hl3, -⟩
    iapply handshake_send_au γc ch st _ iprop(True) $$ [$Hl1 $Hl2 $Hl3] Hc Hst
    inext
    iintro -
    wp_auto
    wp_for_post
    iframe HΦ n r Hpend Hlive
    iexists pc', rc', ac, rdv', ld'
    iframe propc readyc advancec rd lead Hrtk
    isplitr
    · ipureintro; exact Hpc'
    unfold runHead
    iexists rs
    iframe Hrn Hrest
  -- `<-n.stop` (2026-10-29, stage U9a): the client's half of `live`; the node stopped,
  -- `close(n.done)` and return. (2026-11-01, durability stage II (n), the stop's option (c)) `run`
  -- answers with its share of the generation and its protocol state (`stopAns`), with which `Stop`
  -- gives the id's slot back (`raft_stop`)
  iapply BigAndL.bigAndL_cons.2
  isplit
  · ileft
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, nv.stop', γ.stop
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply isHandshake_isChan $$ Hstop
    ihave Hhead := runMid_head γ id nv ac rc' rdv' Hgid $$ Hmid
    iunfold runHead at Hhead
    icases Hhead with ⟨%rs, Hrn, -⟩
    ihave Hg := ownRawNode_ghost γ.raft nv.rn' id rs $$ Hrn
    iunfold nodeLiveRaw at Hlive
    icases Hlive with ⟨Hlv, Hsl⟩
    iapply handshake_receive_au γ.stop nv.stop' _ (stopAns γ id) _ $$ [$Hlc1 $Hlc2] Hstop [Hsl Hg]
    · unfold stopAns
      rw [← Hgid]
      iframe Hsl Hg
    inext
    iintro %v Hcl
    imod dghostVar_update_halves true _ _ _ $$ Hlv Hcl with ⟨Hl1, -⟩
    imod dghostVar_persist _ _ _ $$ Hl1 with #Hst
    wp_auto
    wp_apply wp_broadcast_chan_close nv.done' γ.done (nodeStoppedRaw γ) $$ [$Hpend]
    · unfold nodeStoppedRaw; iexact Hst
    iintro -
    wp_auto
    wp_for_post
    iapply HΦ
    itrivial
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial

-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/InvAdvance.lean` (etc/copy-part.py; rerun it, do not edit).
/-
(D19i part 1, 2026-10-18) The `advancec` protocol's lemmas (`advInv`, `InvNode.lean`): the
rendezvous at which the floor is raised (`advance_complete`), `run`'s receive (`adv_recv_au`),
the driver's send (`adv_send_au`), and the protocol's allocation (`adv_start`). The receive and
the send follow Perennial's handshake idiom (`Handshake.lean`'s `handshake_receive_au`,
`handshake_send_au`) over the channel's states, with the payloads `advInv` gives each state.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeReady
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApplyConf
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__ProposeConfChange

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std OFE go_etcd_io.raft.v3

section adv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-01, durability stage II (n)) The driver's halves back at the rendezvous agree with
`run`'s half of `bw` (`advDep`'s): the durable state and role `run` recorded, `bw` whole. -/
theorem bw_back (γ : NodeNames) (W0 : DurMaps) (y0 : RaftState × StateType) :
    ⊢ dghostVar (GF := GF) γ.bw (DFrac.own (1 : Qp).half) (W0, y0) -∗
      (∃ (y : RaftState × StateType) (W : DurMaps), dghostVar γ.dur (DFrac.own (1 : Qp).half) y ∗
        dghostVar γ.bw (DFrac.own (1 : Qp).half) (W, y) ∗ durFrags γ.raft γ.id W ∗
        slotFree γ.raft γ.id γ.gen) -∗
      dghostVar γ.dur (DFrac.own (1 : Qp).half) y0 ∗
      (∃ W : DurMaps × (RaftState × StateType), dghostVar γ.bw (DFrac.own 1) W) ∗
      durFrags γ.raft γ.id W0 ∗ slotFree γ.raft γ.id γ.gen := by
  iintro Hbw ⟨%y, %W, Hdur, Hbw', #Hfr, Hfree⟩
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hbw Hbw'
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl⟩ := Heq
  iframe Hdur Hfr Hfree
  iexists (W0, y0)
  icombine Hbw Hbw' as Hbw1
  iexact Hbw1

/-- **The rendezvous** (whichever side meets the other): the driver's append receipt absorbed,
the floor raised to the committed log `run` handed out (`ownRawNode_raise_floor`), which the
driver's lower bound `ds` is a prefix of; its witness, and `run`'s node after it. (D22 S-d4,
2026-10-21) For the `Ready`'s loan `L` (`run`'s record names it): after a snapshot `Ready` the
receipt is the loan's (`snapReceipt`), which passes to `run` for `RawNode.Advance` (`advRet`'s
`loanRet`), and no floor is raised; after one without, the floor is raised also when a snapshot
was restored since (`RNState.psnap`; D22 S-d4 item 3, the storage's extent `StorExtOk`). -/
theorem advance_complete (γ : NodeNames) (rn : Loc) (id : w64) (ds : List EntryM)
    (L : Option SnapLoan) (x : Nat × CCState) (n : Nat) :
    ⊢ dlvLb (GF := GF) γ ds -∗ advDep0 γ rn id -∗ advanceP γ L x n ==∗
      advRet0 γ rn id ∗ reqWit γ (reqOf L ds) ∗ capAns γ (loanReq γ.mode L x n) := by
  iintro #Hlb Hdep HP
  iunfold advDep0 at Hdep
  icases Hdep with ⟨%rs, %d, %ce, Hrn, #Htlb, Hcfg, Hrof, Hbw, %Hrs⟩
  obtain ⟨Hstor, Hunst, Hdel⟩ := Hrs
  iunfold advanceP at HP
  icases HP with ⟨%d', %ce', %es', %p', %Hn, Hdlv, Hrof', Hrcpt, Hpay, Hback, #HA⟩
  obtain ⟨Hn, Hnb⟩ := Hn
  icases bw_back γ rs.bw (rs.dur, rs.role) $$ Hbw Hback with ⟨Hdur, Hbw1, #Hfr, Hfree⟩
  ihave %Heq := dghostVar_agree _ _ _ _ _ $$ Hrof Hrof'
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, rfl, rfl, rfl, HL⟩ := Heq
  -- the driver's lower bound, against `run`'s authority
  iunfold runCfg at Hcfg
  icases Hcfg with ⟨%Hm0, Hdlm, #Hdk, %ca_r, Hcap_r, Hcam, %Hinv, #Hinv2, %Hbpc⟩
  iunfold dlvLb at Hlb
  icases Hlb with ⟨#Hlb, -⟩
  ihave %Hpfx := mono_list_auth_lb_valid _ _ _ _ $$ Hdlm Hlb
  obtain ⟨Hmd, Hflw, Hpre, Hsnm⟩ := Hm0
  cases L with
  | none =>
    have Hsl : rs.slent = none := HL
    have Hdn : rs.delivered.length = n := by rw [Hdel, ← Hn]; rfl
    -- (2026-11-24, option D) dynamically the driver's view moves to the committed log handed out,
    -- the configuration kept up to it (its A1), `run`'s index still behind
    ihave Hupd : iprop(|==> ∃ ca_d : Nat, runCfg γ rs ∗ monoNatLbOwn γ.cam ca_d ∗
        ⌜rs.mode.isDyn = true → rs.delivered.length ≤ ca_d⌝ ∗ capAns γ (loanReq γ.mode none x n))
      $$ [Hdlm Hcap_r Hcam Hpay]
    · have Hrd : rsDlv rs = rs.delivered := rsDlv_none Hsl
      cases hd : γ.mode.isDyn with
      | false =>
        ihave #Hcl := monoNatLbOwn_get _ _ _ $$ Hcam
        imodintro
        iexists ca_r
        iframe Hcl
        isplitl [Hdlm Hcap_r Hcam]
        · iunfold runCfg
          iframe Hdlm Hdk
          isplitr
          · ipureintro; exact ⟨Hmd, Hflw, Hpre, Hsnm⟩
          iexists ca_r
          iframe Hcap_r Hcam Hinv2
          ipureintro; exact ⟨Hinv, Hbpc⟩
        isplitr
        · ipureintro; intro h; rw [Hmd, hd] at h; cases h
        simp only [loanReq, hd, capAns, Bool.false_eq_true, ↓reduceIte]
        itrivial
      | true =>
        simp only [capPay, hd, ↓reduceIte]
        ihave %Hx := dghostVar_agree _ _ _ _ _ $$ Hcap_r Hpay
        subst Hx
        have Hle : ca_r ≤ max ca_r n := Nat.le_max_left _ _
        imod dghostVar_update_halves (max ca_r n, rs.cfg) γ.cap _ _
          $$ Hcap_r Hpay with ⟨Hcap_r, Hpay⟩
        imod mono_nat_own_update (max ca_r n) Hle $$ Hcam with ⟨Hcam, #Hcl⟩
        ihave #HAn := HA $$ %trivial
        imodintro
        iexists max ca_r n
        iframe Hcl
        isplitl [Hdlm Hcap_r Hcam]
        · iunfold runCfg
          iframe Hdlm Hdk
          isplitr
          · ipureintro; exact ⟨Hmd, Hflw, Hpre, Hsnm⟩
          iexists max ca_r n
          iframe Hcap_r Hcam
          isplitr
          · ipureintro
            rw [Hrd] at Hinv ⊢
            refine ⟨Nat.le_trans Hinv.1 Hle, fun h => ?_⟩
            rcases Nat.le_total ca_r n with h' | h'
            · rw [Nat.max_eq_right h']; omega
            · rw [Nat.max_eq_left h'] at h ⊢; exact Hinv.2 h
          isplitl []
          · rcases Nat.le_total ca_r n with h' | h'
            · rw [Nat.max_eq_right h', Hrd]
              iapply cfgKeepIn_trans γ.raft γ.mode rs.delivered rs.capplied ca_r n rs.cfg Hinv.1 h'
              isplitl []
              · iExactEq Hinv2; rfl
              rw [Hdel]; iExactEq HAn; rfl
            · rw [Nat.max_eq_left h']; iexact Hinv2
          -- (session bp7) a boot-pending node: the driver's view boot-pending, so not passed
          ipureintro
          intro hb
          obtain ⟨hd', he, hv⟩ := Hbpc hb
          have hn : n ≤ ca_r := Hnb rfl hv
          rw [Nat.max_eq_left hn]
          exact ⟨hd', he, hv⟩
        isplitr
        · ipureintro; intro _; rw [Hdn]; exact Nat.le_max_right _ _
        simp only [loanReq, loanCfg, hd, ↓reduceIte, capAns]
        iframe Hpay Hcl
    imod Hupd with ⟨%ca_d, Hcfg, #Hcamlb, %HA', Hans⟩
    rw [rsDlv_none Hsl] at Hpfx
    rw [Hsl]
    simp only [advReceipt, reqOf, dlvAfter, reqWit]
    -- the receipt: the `Ready`'s entries are appended
    icases Hrcpt with ⟨%a, Hrcpt, %Ha⟩
    ihave Hrcpt' : appendReceipt rs.storage rs.unpersisted a $$ [Hrcpt]
    · rw [Hstor.1]; iexact Hrcpt
    imod ownRawNode_appended γ.raft rn id rs Hsl a (fun hne e0 he => by
        have := Ha hne e0 he; rw [Hdel]; simpa [dlvAfter] using this) $$ Hrn Hrcpt' with Hrn
    imod ownRawNode_raise_floor γ.raft rn id { rs with unpersisted := [] } rfl Hsl
      $$ Hrn with ⟨Hrn, %xf, %Hx, #Hfw⟩
    imodintro
    isplitr [Hfw Hans]
    · iunfold advRet0
      iexists { { rs with unpersisted := [] } with flw := true }, ca_d
      iframe Hrn Htlb Hcamlb Hdur Hbw1 Hfr Hfree
      isplitl [Hcfg]
      · iapply (runCfgR_of_runCfg (GF := GF) γ { { rs with unpersisted := [] } with flw := true }
          (.inl Hsl)).2
        iapply (runCfg_congr (GF := GF) γ (rs := rs)
          (rs' := { { { rs with unpersisted := [] } with flw := true } with flw := false })
          rfl rfl rfl Hflw.symm rfl rfl rfl) $$ Hcfg
      isplitl [Hdlv]
      · simp only [rsDlv, Hsl]; rw [Hdel]; iexact Hdlv
      isplitl [Hrof Hrof']
      · iexists _
        iframe Hrof Hrof'
      isplitr
      · simp only [loanRet, Hsl]; iempintro
      isplitr
      · ipureintro; exact ⟨⟨Hstor.1, Hstor.2.2⟩, Hunst, fun _ => rfl⟩
      ipureintro; exact fun _ h => HA' h
    isplitr
    · iexists xf
      isplitr
      · simp only; rw [← Hstor.2.1]; iexact Hfw
      ipureintro
      have := Hpfx.2.length_le
      simp only at Hx
      omega
    iexact Hans
  | some l =>
    have Hsl : rs.slent = some l := HL
    have Hdp := Hpre l Hsl
    rw [Hsl]
    simp only [rsDlv, Hsl] at Hpfx Hinv ⊢
    simp only [advReceipt, reqOf, dlvAfter, reqWit, loanReq, capAns, capPay]
    ihave %Hx := dghostVar_agree _ _ _ _ _ $$ Hcap_r Hpay
    subst Hx
    -- (raft-final phase 2: the design's A1) no A1 after a snapshot `Ready`
    cases hd : γ.mode.isDyn with
    | false =>
      have Hst : rs.mode.isDyn = false := by rw [Hmd, hd]
      ihave #Hcl := monoNatLbOwn_get _ _ _ $$ Hcam
      ihave Hcfg : runCfg γ rs $$ [Hdlm Hcap_r Hcam]
      · iunfold runCfg
        simp only [rsDlv, Hsl]
        iframe Hdlm Hdk
        isplitr
        · ipureintro; exact ⟨Hmd, Hflw, by rw [← Hsl]; exact Hpre, Hsnm⟩
        iexists ca_r
        iframe Hcap_r Hcam Hinv2
        ipureintro; exact ⟨Hinv, Hbpc⟩
      rw [loanCfg_static hd]
      imodintro
      isplitl [Hrn Hcfg Hdlv Hrof Hrof' Hrcpt Hdur Hbw1 Hfree]
      · iunfold advRet0
        iexists rs, ca_r
        iframe Hrn Htlb Hcl Hdur Hbw1 Hfr Hfree
        isplitl [Hcfg]
        · iapply (runCfgR_of_runCfg (GF := GF) γ rs (.inr Hst)).2
          iapply (runCfg_congr (GF := GF) γ (rs := rs) (rs' := { rs with flw := false })
            rfl rfl rfl Hflw.symm rfl rfl rfl) $$ Hcfg
        isplitl [Hdlv]
        · simp only [rsDlv, Hsl]; iexact Hdlv
        isplitl [Hrof Hrof']
        · iexists _
          iframe Hrof Hrof'
        isplitl [Hrcpt]
        · simp only [loanRet, Hsl]; rw [Hstor.1]; iexact Hrcpt
        have H1 : rs.slent = none → rs.unpersisted = [] := fun h => by rw [Hsl] at h; cases h
        isplitr
        · ipureintro; exact ⟨⟨Hstor.1, Hstor.2.2⟩, Hunst, H1⟩
        ipureintro; exact fun h => by rw [Hsl] at h; cases h
      isplitr
      · itrivial
      iframe Hpay Hcl
    | true =>
      have Hdy : rs.mode.isDyn = true := by rw [Hmd, hd]
      -- (2026-11-02, stage II (u)) the lent snapshot at or past the configuration index (`CapOk`)
      icases ownRawNode_capLoan γ.raft rn id rs $$ Hrn with ⟨%Hcl0, Hrn⟩
      have Hle : ca_r ≤ l.dlv.length := by
        rcases Nat.eq_or_lt_of_le Hinv.1 with h | h
        · rw [← h]; exact Hcl0 l Hsl
        · exact Hinv.2 h
      imod dghostVar_update_halves (l.dlv.length, rs.mode.foldCfg l.decs l.dlv rs.cfg) γ.cap _ _
        $$ Hcap_r Hpay with ⟨Hcap_r, Hpay⟩
      imod mono_nat_own_update l.dlv.length Hle $$ Hcam with ⟨Hcam, #Hcl⟩
      have Hlc : loanCfg γ.mode (some l) (ca_r, rs.cfg) n =
          (l.dlv.length, rs.mode.foldCfg l.decs l.dlv rs.cfg) := by
        simp only [loanCfg, hd, ↓reduceIte, Hmd]
      rw [Hlc]
      imodintro
      isplitl [Hrn Hdlm Hcap_r Hcam Hdlv Hrof Hrof' Hrcpt Hdur Hbw1 Hfree]
      · iunfold advRet0
        iexists rs, l.dlv.length
        iframe Hrn Htlb Hcl Hdur Hbw1 Hfr Hfree
        isplitl [Hdlm Hcap_r Hcam]
        · iapply (runCfgR_loan (GF := GF) γ rs l Hsl Hdy).2
          iunfold runCfgLoan
          try rw [show rsDlv rs = l.dlv by simp only [rsDlv, Hsl]]
          iframe Hdlm Hdk Hcap_r Hcam
          ipureintro; exact ⟨Hmd, Hdp, Hsnm⟩
        isplitl [Hdlv]
        · simp only [rsDlv, Hsl]; iexact Hdlv
        isplitl [Hrof Hrof']
        · iexists _
          iframe Hrof Hrof'
        isplitl [Hrcpt]
        · simp only [loanRet, Hsl]; rw [Hstor.1]; iexact Hrcpt
        have H1 : rs.slent = none → rs.unpersisted = [] := fun h => by rw [Hsl] at h; cases h
        isplitr
        · ipureintro; exact ⟨⟨Hstor.1, Hstor.2.2⟩, Hunst, H1⟩
        ipureintro; exact fun h => by rw [Hsl] at h; cases h
      isplitr
      · itrivial
      iframe Hpay Hcl

/-- **`run`'s receive on `advancec`**, with its node at the rendezvous (`advDep`): back with
the node after it (`advRet`). -/
theorem adv_recv_au (γ : NodeNames) (rn : Loc) (id : w64) (ch : Loc)
    (Φ : Unit → Bool → IProp GF) :
    ⊢ £ 1 ∗ £ 1 -∗ isAdvChan γ rn id ch -∗ advDep γ rn id -∗ ▷ (advRet γ rn id -∗ Φ () true) -∗
      recvAu γ.advancec Unit Φ := by
  unfold isAdvChan recvAu
  iintro ⟨Hlc1, Hlc2⟩ ⟨#Hchan, #Hinv, #Hrtk⟩ Hdep Hau
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑advN) $$ Hlc1 Hi with Hi
  unfold advInv
  icases Hi with ⟨%s, Hch, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hch
  rcases s with (_ | ⟨_, _⟩) | _ | v | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Idle =>
    iintro H
    imod Hmask with -
    imod Hclose $$ [H Hdep] with -
    · inext
      iexists .RcvPending
      iframe
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    imod lc_fupd_elim_later (E := ⊤ \ ↑advN) $$ Hlc2 Hi with Hi
    icases Hi with ⟨%s, Hch, Hi⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists s
    iframe Hch
    rcases s with _ | _ | _ | _ | v | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    case SndCommit =>
      iintro Hid
      imod Hmask with -
      imod Hclose $$ [Hid] with -
      · inext
        iexists .Idle
        iframe
      imodintro
      iapply Hau $$ Hi
    all_goals first | itrivial | (iexfalso; iexact Hi)
  case SndPending =>
    iintro H
    imod Hmask with -
    icases Hi with ⟨⟨%L, %x, %n, HP, %ds, Hreq, #Hlb⟩, Hpay⟩
    iunfold advDep at Hdep
    icases Hdep with ⟨Hdep, Hrun⟩
    imod advance_complete γ rn id ds L x n $$ Hlb Hdep HP with ⟨Hret, #Hw, Hans⟩
    -- (2026-11-12, trace-check implementation step 1) at a traced node, `run`'s answer to the
    -- driver's escrow request (`rtkInv` opened inside `advInv`)
    imod esc_recv_commit γ.raft γ.esc (⊤ \ ↑advN) rtkN_sub_advN $$ Hrtk Hrun Hpay
      with ⟨Hrun, Hpay⟩
    imod Hclose $$ [H Hreq Hans Hpay] with -
    · inext
      iexists .RcvCommit
      isplitl [H]
      · iexact H
      isplitl [Hreq Hans]
      · iexists ((reqOf L ds, loanReq γ.mode L x n) : AdvReq)
        iframe Hreq Hw Hans
      iexact Hpay
    imodintro
    iapply Hau
    iunfold advRet
    iframe Hret Hrun
  all_goals first | itrivial | (iexfalso; iexact Hi)

/-- **The driver's send on `advancec`** (`node.Advance`), with its payload for its `Ready`'s loan
`L`, its lower bound `ds` on the committed log and its request: back with `run`'s answer for `ds`
(`reqWit`: the floor's witness after a `Ready` without a snapshot, D22 S-d4). -/
theorem adv_send_au (γ : NodeNames) (rn : Loc) (id : w64) (ch : Loc) (ds : List EntryM)
    (L : Option SnapLoan) (x : Nat × CCState) (n : Nat) (q0 : AdvReq) (ms : List QMsg)
    (Φ : IProp GF) :
    ⊢ £ 1 ∗ £ 1 ∗ £ 1 -∗ isAdvChan γ rn id ch -∗ advanceP γ L x n -∗ dlvLb γ ds -∗
      dghostVar γ.req (DFrac.own (1 : Qp).half) q0 -∗ dghostVar γ.req (DFrac.own (1 : Qp).half) q0 -∗
      -- (2026-11-12, trace-check implementation step 1) at a traced node, the escrow's request and
      -- the driver's claim on the messages `ms`
      gateTr γ.raft.reTrace (escReq γ.esc) -∗ gateTr γ.raft.reTrace (rtkClaim γ.esc ms) -∗
      ▷ (reqWit γ (reqOf L ds) -∗ capAns γ (loanReq γ.mode L x n) -∗
          (∃ q : AdvReq, dghostVar γ.req (DFrac.own (1 : Qp).half) q ∗
            dghostVar γ.req (DFrac.own (1 : Qp).half) q) -∗
          gateTr γ.raft.reTrace (escReq γ.esc) -∗ ([∗list] q ∈ ms, trTokR γ.raft q.st) -∗ Φ) -∗
      sendAu γ.advancec () Φ := by
  unfold isAdvChan sendAu
  iintro ⟨Hlc1, Hlc2, Hlc3⟩ ⟨#Hchan, #Hinv, #Hrtk⟩ HP #Hlb Hr1 Hr2 Hesc Hcl Hau
  imod dghostVar_update_halves ((reqOf L ds, loanReq γ.mode L x n) : AdvReq) γ.req q0 q0
    $$ Hr1 Hr2 with ⟨Hr1, Hr2⟩
  imod esc_send_prep γ.raft.reTrace γ.esc ms $$ Hcl Hesc with ⟨Hpay, Hheld⟩
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑advN) $$ Hlc1 Hi with Hi
  unfold advInv
  icases Hi with ⟨%s, Hch, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hch
  rcases s with b | _ | _ | _ | _ | _ | d
  all_goals dsimp only
  case Idle =>
    iintro H
    imod Hmask with -
    imod Hclose $$ [H HP Hr1 Hpay] with -
    · inext
      iexists .SndPending ()
      isplitl [H]
      · iexact H
      isplitl [HP Hr1]
      · iexists L, x, n
        isplitl [HP]
        · iexact HP
        iexists ds
        iframe Hr1 Hlb
      iexact Hpay
    imodintro
    unfold sendNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    imod lc_fupd_elim_later (E := ⊤ \ ↑advN) $$ Hlc2 Hi with Hi
    icases Hi with ⟨%s, Hch, Hi⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists s
    iframe Hch
    rcases s with _ | _ | _ | _ | _ | _ | _
    all_goals dsimp only
    case RcvCommit =>
      iintro Hid
      imod Hmask with -
      icases Hi with ⟨⟨%q, Hr1, #Hw, Hans⟩, Hpay⟩
      ihave %Hk := dghostVar_agree _ _ _ _ _ $$ Hr1 Hr2
      subst Hk
      imod Hclose $$ [Hid] with -
      · inext
        iexists .Idle
        iframe
      -- (2026-11-12) at a traced node, the driver's swap, at `⊤`, from `run`'s answer
      imod esc_send_rcvCommit γ.raft γ.esc ms ⊤ (fun _ _ => CoPset.mem_full) $$ Hrtk Hpay Hheld
        with ⟨Ht, Hesc⟩
      imodintro
      iapply Hau $$ [] [Hans] [Hr1 Hr2] Hesc Ht
      · iexact Hw
      · iexact Hans
      · iexists _; iframe Hr1 Hr2
    all_goals first | itrivial | (iexfalso; iexact Hi)
  case RcvPending =>
    iintro Hsd
    imod Hmask with -
    iunfold advDep at Hi
    icases Hi with ⟨Hi, Hrun⟩
    imod advance_complete γ rn id ds L x n $$ Hlb Hi HP with ⟨Hret, #Hw, Hans⟩
    -- (2026-11-12) at a traced node, the driver's swap with `run`'s lent half, inside `advInv`
    imod esc_send_rcvPending γ.raft γ.esc ms (⊤ \ ↑advN) rtkN_sub_advN $$ Hrtk Hrun Hpay Hheld
      with ⟨Hrun, Ht, Hesc⟩
    imod Hclose $$ [Hsd Hret Hrun] with -
    · inext
      iexists .SndCommit ()
      isplitl [Hsd]
      · iexact Hsd
      iunfold advRet
      isplitl [Hret]
      · iexact Hret
      iexact Hrun
    imodintro
    iapply Hau $$ [] [Hans] [Hr1 Hr2] Hesc Ht
    · iexact Hw
    · iexact Hans
    · iexists _; iframe Hr1 Hr2
  all_goals first | itrivial | (iexfalso; iexact Hi)

/-- The protocol, on an idle channel. -/
theorem adv_start (γ : NodeNames) (rn : Loc) (id : w64) (ch : Loc) :
    ⊢ isChan ch γ.advancec Unit -∗ ownChan γ.advancec Unit .Idle -∗
      -- (2026-11-12, trace-check implementation step 1) at a traced node, the escrow
      gateTr γ.raft.reTrace (rtkInv γ.raft γ.esc) ={⊤}=∗ isAdvChan (GF := GF) γ rn id ch := by
  iintro #Hch Hchan #Hrtk
  unfold isAdvChan
  iframe Hch Hrtk
  iapply inv_alloc
  inext
  unfold advInv
  iexists .Idle
  iframe

theorem isAdvChan_isChan (γ : NodeNames) (rn : Loc) (id : w64) (ch : Loc) :
    ⊢ isAdvChan (GF := GF) γ rn id ch -∗ isChan ch γ.advancec Unit := by
  iintro H
  unfold isAdvChan
  icases H with ⟨$, -⟩

end adv

end EtcdGrove
end Perennial

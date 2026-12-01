/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/main/MainCLemmas.lean (241f27e).
-/
/-
Helper lemmas of the MAIN-C proofs (run, runFollower, runCandidate, electSelf, preElectSelf,
quorumSize).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.main.MainOwnAt
public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Laws
public import Perennial.Spec.sync.atomic.Bool__Load
public import Perennial.Spec.sync.atomic.Bool__Store

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft

open proto gprot

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- Access to `r.configurations.latest.Servers` in the `configurations` field. -/
theorem cfgsServers_acc (r : Loc) (ccfg cfg : Configuration) (cidx : w64) (dq : DFrac) :
    (r.[Raft, go!"configurations"] ↦{dq} configurations.mk ccfg cidx cfg (W64 1) : IProp GF) ⊢
      r.[Raft, go!"configurations"].[configurations, go!"latest"].[Configuration, go!"Servers"] ↦{dq}
        cfg.Servers' ∗
      (r.[Raft, go!"configurations"].[configurations, go!"latest"].[Configuration, go!"Servers"] ↦{dq}
        cfg.Servers' -∗
        r.[Raft, go!"configurations"] ↦{dq} configurations.mk ccfg cidx cfg (W64 1)) := by
  iintro H
  icases (configurations.configurations_access_load_latest (GF := GF) _
    (configurations.mk ccfg cidx cfg (W64 1)) dq).access_strict $$ H with ⟨H1, Hc1⟩
  icases (Configuration.Configuration_access_load_Servers (GF := GF) _ cfg dq).access_strict $$ H1
    with ⟨H2, Hc2⟩
  iframe H2
  iintro H2
  iapply Hc1
  iapply Hc2 $$ H2

/-- Every voter of the protocol is `isSrv` (from the invariant; an unfold of gprot's internals,
the converse of `gprot.isSrv_mem`). -/
theorem isSrv_of_mem [hRB : ReceiptBoundLe GF (2 ^ 62)] (γ : GNames) (E : CoPset)
    (hE : ↑gprotN ⊆ E) (j : SID) (hj : j ∈ γ.srvs) :
    Inv (GF := GF) γ ⊢ |={E}=> isSrv γ j := by
  have h := Inv_read (GF := GF) γ E hE iprop(True) (isSrv γ j) (fun σ => by
    unfold InvBody
    iintro ⟨⟨%hg, Hh, Hs, Hr, Hc⟩, -⟩
    have hj' : j ∈ σ.srvs := by rw [hg.2.1]; exact hj
    ihave ⟨Hh, #Hv⟩ := H_voter_get γ σ j hj' $$ Hh
    isplitl [Hh Hs Hr Hc]
    · iframe; ipureintro; exact hg
    iexact Hv)
  iintro #HI
  iapply h
  isplitl
  · iexact HI
  itrivial

theorem upToDate_refl (L : RLog) : upToDate L.length (lastTerm L) L := Or.inr ⟨rfl, Nat.le_refl _⟩

include sem in
/-- The `RaftState` observations other than `Leader` (for `obsArg_other`). -/
theorem obs_ne_leader (st : w32) (h : st ≠ stLeader) :
    interface.mkOk RaftState.ty #st ≠ leaderObs := by
  unfold leaderObs
  rw [Ne, interface_mkOk_inj]
  rintro ⟨-, hv⟩
  exact h (go.IntoValInj.intoVal_inj hv)

include sem package_sem in
theorem obsArg_follower {hk : RaftHooks GF} (γ : GNames) (i : SID) (s : SState) :
    ⊢ obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #stFollower) := by
  have h := obs_ne_leader (GF := GF) stFollower (by decide)
  exact obsArg_other γ i s _ h (fun v hv => ⟨_, ((interface_mkOk_inj _ _ _ _).1 hv).2.symm, Or.inl rfl⟩)

include sem package_sem in
theorem obsArg_candidate {hk : RaftHooks GF} (γ : GNames) (i : SID) (s : SState) :
    ⊢ obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #stCandidate) := by
  have h := obs_ne_leader (GF := GF) stCandidate (by decide)
  exact obsArg_other γ i s _ h (fun v hv => ⟨_, ((interface_mkOk_inj _ _ _ _).1 hv).2.symm, Or.inr rfl⟩)

instance hdrOk_persistent' (h : RPCHeader) (snd : SID) : Persistent (hdrOk (GF := GF) h snd) := by
  unfold hdrOk; infer_instance

instance rvReq_persistent' (γ : GNames) (rq : RequestVoteRequest) (c : SID) (T li lt : Nat) :
    Persistent (rvReq (GF := GF) γ rq c T li lt) := by
  unfold rvReq; infer_instance

instance pvReq_persistent' (rq : RequestPreVoteRequest) (c : SID) (T li lt : Nat) :
    Persistent (pvReq (GF := GF) rq c T li lt) := by
  unfold pvReq; infer_instance

/-! ## `candidateFromLeadershipTransfer` (holds any bool, stage 2) -/

theorem isRaft_cftCell (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) :
    isRaft r γ rc i ⊢ cftCell r rc.names.cft := by
  iintro #Hr
  ihave #Hc := isRaft_cells r γ rc i $$ Hr
  unfold raftCells
  icases Hc with ⟨-, -, -, -, -, #Hcft, -⟩
  iexact Hcft

theorem wp_cft_Load (wp_BoolLoad : sync.atomic.Bool.Load.spec (GF := GF) (hG := hG)) (r : Loc) (γf : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ cftCell r γf }}
      (App (Val ((r.[Raft, go!"candidateFromLeadershipTransfer"]) @!!
        go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Load")) (Val #()))
    {{ (b : Bool), RET #b; True }} := by
  wp_start_folded as #Hcft
  wp_apply (wp_BoolLoad (r.[Raft, go!"candidateFromLeadershipTransfer"]) (DFrac.own 1))
  unfold cftCell
  iinv Hcft with ⟨%b, Hi, HP⟩ Hclose
  iapply fupd_mask_intro (by solve_ndisj)
  iintro Hmask
  inext
  iexists b
  iframe Hi
  iintro Hi
  imod Hmask with -
  imod Hclose $$ [Hi HP] with -
  · inext; iexists b; iframe Hi; iexact HP
  imodintro
  iapply HΦ
  itrivial

/-- (#68 H2b, helper hk: X1) The main goroutine's load, with its half of the mirror: the value is the mirror's. -/
theorem wp_cft_LoadM (wp_BoolLoad : sync.atomic.Bool.Load.spec (GF := GF) (hG := hG)) (r : Loc) (rc : RCtx GF)
    (F : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ cftCell r rc.names.cft ∗ cftH rc F }}
      (App (Val ((r.[Raft, go!"candidateFromLeadershipTransfer"]) @!!
        go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Load")) (Val #()))
    {{ RET #F; cftH rc F }} := by
  wp_start_folded as ⟨#Hcft, HF⟩
  wp_apply (wp_BoolLoad (r.[Raft, go!"candidateFromLeadershipTransfer"]) (DFrac.own 1))
  unfold cftCell
  iinv Hcft with ⟨%b, Hi, >HP⟩ Hclose
  unfold cftH
  icombine HP HF gives %Hag
  have hb : b = F := Hag.2
  subst hb
  iapply fupd_mask_intro (by solve_ndisj)
  iintro Hmask
  inext
  iexists b
  iframe Hi
  iintro Hi
  imod Hmask with -
  imod Hclose $$ [Hi HP] with -
  · inext; iexists b; iframe Hi; iexact HP
  imodintro
  iapply HΦ
  iexact HF

/-- (#68 H2b, helper hk: X1) The main goroutine's store, with its half of the mirror (updated). -/
theorem wp_cft_StoreM (wp_BoolStore : sync.atomic.Bool.Store.spec (GF := GF) (hG := hG)) (r : Loc)
    (rc : RCtx GF) (F b : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ cftCell r rc.names.cft ∗ cftH rc F }}
      (App (Val ((r.[Raft, go!"candidateFromLeadershipTransfer"]) @!!
        go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Store")) (Val #b))
    {{ RET #(); cftH rc b }} := by
  wp_start_folded as ⟨#Hcft, HF⟩
  wp_apply (wp_BoolStore (r.[Raft, go!"candidateFromLeadershipTransfer"]) b)
  unfold cftCell
  iinv Hcft with ⟨%b0, Hi, >HP⟩ Hclose
  unfold cftH
  imod (ghostVar_update_halves b rc.names.cft _ _) $$ HP HF with ⟨HP, HF⟩
  iapply fupd_mask_intro (by solve_ndisj)
  iintro Hmask
  inext
  iexists b0
  iframe Hi
  iintro Hi
  imod Hmask with -
  imod Hclose $$ [Hi HP] with -
  · inext; iexists b; iframe Hi; iexact HP
  imodintro
  iapply HΦ
  iexact HF

/-! ## Select clauses -/

section clauses
variable {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
  [IntoValTyped (GF := GF) V t]

/-- A receive clause on a bag channel. -/
theorem bag_clause (γc : ChanNames) (ch : Loc) (P : V → IProp GF) (body : Expr)
    (Φ : val → IProp GF) :
    ⊢ £ 1 ∗ £ 1 -∗ isChanBag γc ch P -∗
      (▷ ∀ v : V, P v -∗ WP (App body (Val (PairV #v #true))) {{ Φ }}) -∗
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) body) Φ := by
  iintro Hlc #Hb Hbody
  simp only [chan.blockingClausePre]
  iexists V, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply is_bag_is_chan γc ch P $$ Hb
  iapply bag_recv_au γc ch P (fun v ok => WP (App body (Val (PairV #v #ok))) {{ Φ }}) $$ Hlc Hb Hbody

/-- A receive clause on a channel that is never sent on (a bag with predicate `False`). -/
theorem dead_clause (γc : ChanNames) (ch : Loc) (body : Expr) (Φ : val → IProp GF) :
    ⊢ £ 1 ∗ £ 1 -∗ isChanBag (V := V) γc ch (fun _ => iprop(False)) -∗
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) body) Φ := by
  iintro Hlc #Hb
  iapply bag_clause γc ch _ body Φ $$ Hlc Hb
  inext
  iintro %v H
  iexfalso
  iexact H

/-- `deadChan` gives the clause. -/
theorem deadChan_clause (ch : Loc) (body : Expr) (Φ : val → IProp GF) :
    ⊢ £ 1 ∗ £ 1 -∗ deadChan V ch -∗
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) body) Φ := by
  iintro Hlc #Hd
  unfold deadChan
  icases Hd with ⟨%γc, #Hb⟩
  iapply dead_clause γc ch body Φ $$ Hlc Hb

/-- A receive clause of a nonblocking select on a dead channel: never ready. -/
theorem dead_nb_clause (γc : ChanNames) (ch : Loc) (body : Expr) (Φ : val → IProp GF) :
    ⊢ £ 1 -∗ isChanBag (V := V) γc ch (fun _ => iprop(False)) -∗
      chan.nonblockingClausePre (.CommClause (.RecvCase t (Val #ch)) body) Φ := by
  iintro Hlc #Hb
  simp only [chan.nonblockingClausePre]
  iexists V, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply is_bag_is_chan γc ch _ $$ Hb
  unfold nonblockingRecvAu
  isplit
  · rw [isChanBag_unseal]; unfold isChanBagDef nonblockingRecvAuInner
    icases Hb with ⟨#Hch, #Hinv⟩
    iapply ncfupd_of_fupd  -- (port) channel AUs are `|NC=…` now
    iinv Hinv with Hi Hclose
    imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc Hi with Hi
    unfold chanBagInv
    icases Hi with ⟨%s, Hoc0, Hi⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists s
    iframe Hoc0
    rcases s with (_ | ⟨v0, buff'⟩) | _ | v | _ | _ | _ | _
    all_goals dsimp only
    all_goals first | itrivial | (iexfalso; iexact Hi) | skip
    all_goals first | (icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, -⟩; iexfalso; iexact HP) | skip
  · itrivial

end clauses

/-! ## Credit-free select clauses and `mainOwnAt` access (from the runFollower proof) -/

section clauses
variable {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
  [IntoValTyped (GF := GF) V t]

/-- `bag_recv_au` without later credits (the invariant's contents are only used under the
update's `▷`). -/
theorem bag_recv_au' (γ : ChanNames) (ch : Loc) (P : V → IProp GF) (Φ : V → Bool → IProp GF) :
    ⊢ isChanBag γ ch P -∗ (▷ ∀ v, P v -∗ Φ v true) -∗ recvAu γ V Φ := by
  rw [isChanBag_unseal]; unfold isChanBagDef recvAu
  iintro ⟨#Hch, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd  -- (port) channel AUs are `|NC=…` now
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold chanBagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iexists s
  iframe Hoc0
  rcases s with (_ | ⟨v0, buff'⟩) | _ | v | _ | _ | _ | _
  all_goals dsimp only
  case Buffered.cons =>
    iintro Hoc
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Buffered buff'; iframe
    imodintro
    iapply HΦ $$ HP
  case Idle =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvPending; iframe
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd  -- (port) channel AUs are `|NC=…` now
    iinv Hinv with Hi Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    icases Hi with ⟨%s, Hoc1, Hi⟩
    iexists s
    iframe Hoc1
    rcases s with _ | _ | _ | _ | v | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    case SndCommit =>
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc] with -
      · inext; iexists .Idle; iframe
      imodintro
      iapply HΦ $$ Hi
    all_goals first | itrivial | (iexfalso; iexact Hi)
  case SndPending =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvCommit; iframe
    imodintro
    iapply HΦ $$ Hi
  all_goals first | itrivial | (iexfalso; iexact Hi)

/-- A receive clause on a bag channel (no credits). -/
theorem bag_clause' (γc : ChanNames) (ch : Loc) (P : V → IProp GF) (body : Expr)
    (Φ : val → IProp GF) :
    ⊢ isChanBag γc ch P -∗
      (▷ ∀ v : V, P v -∗ WP (App body (Val (PairV #v #true))) {{ Φ }}) -∗
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) body) Φ := by
  iintro #Hb Hbody
  simp only [chan.blockingClausePre]
  iexists V, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply is_bag_is_chan γc ch P $$ Hb
  iapply bag_recv_au' γc ch P (fun v ok => WP (App body (Val (PairV #v #ok))) {{ Φ }}) $$ Hb Hbody

/-- A receive clause on a dead channel (no credits). -/
theorem dead_clause' (γc : ChanNames) (ch : Loc) (body : Expr) (Φ : val → IProp GF) :
    ⊢ isChanBag (V := V) γc ch (fun _ => iprop(False)) -∗
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) body) Φ := by
  iintro #Hb
  iapply bag_clause' γc ch _ body Φ $$ Hb
  inext
  iintro %v H
  iexfalso
  iexact H

/-- A receive clause on a dead field of `r` (no credits). -/
theorem deadField_clause' (r : Loc) (fld : GoString) (ch : Loc) (body : Expr) (Φ : val → IProp GF) :
    ⊢ r.[Raft, fld] ↦□ ch -∗ deadField V r fld -∗
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) body) Φ := by
  iintro #Hf #Hd
  unfold deadField deadChan
  icases Hd with ⟨%ch', #Hf', %γc, #Hb⟩
  icombine Hf Hf' gives %Heq
  subst Heq
  iapply bag_clause' γc ch _ body Φ $$ Hb
  inext
  iintro %v H
  iexfalso
  iexact H

end clauses

/-- The main goroutine's half of the `state` ghost variable, out of `mainOwnAt`. -/
theorem mainOwnAt_state' (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ ghostVar rc.dur.role (1 : Qp).half st ∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ mainOwnAt r γ rc i s st) := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, H4, H5, Hst, H7⟩
  iframe Hst
  iintro Hst
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe

/-- `mainOwnAt` split: the `configurations` field and (stage 4) the latest configuration's facts
(`cfgAtIs`, at the log's last configuration entry; stage 3: the bootstrap configuration), the `state`
ghost half, and the rest (which takes back a new state other than `Leader`, or the same). -/
theorem mainOwnAt_split (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ ∃ (cfg ccfg : Configuration) (cidx li : w64),
      r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
      cfgAtIs γ s.log (uint.nat li) cfg ∗ ⌜uint.nat li = lastCfgIdx s.log⌝ ∗
      ghostVar rc.dur.role (1 : Qp).half st ∗
      (∀ st' : w32, ⌜st' = stCandidate ∨ st' = st⌝ -∗
        r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li -∗
        ghostVar rc.dur.role (1 : Qp).half st' -∗ mainOwnAt r γ rc i s st') := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, H4, H5, Hst, Hl, Hp, Hv, H8, H9,
    H10, Hpd, Hcm, Hcc, Hc, #Hcfg, #Hccfg, %Hcf, #Hci, H13⟩
  iexists cfg, ccfg, cidx, li
  iframe Hc Hst
  iframe #
  isplitr; · ipureintro; exact Hcf.1
  iintro %st' %hst' Hc Hst
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  ihave Hp : mslot rc.hk i st' $$ [Hp]
  · rcases hst' with h | h
    · subst h; iapply mslot_cand $$ Hp
    · subst h; iexact Hp
  iframe
  iframe #
  isplitl [Hl]
  · rcases hst' with h | h
    · ileft; ipureintro; subst h; decide
    · subst h; iexact Hl
  ipureintro; exact Hcf

/-- (#68 H2b, helper fm: C3'') `mainOwnAt_split` with the pending-write record taken out too (the TimeoutNow
handler lends half of it to the client's response law). -/
theorem mainOwnAt_split_pw (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ∃ (cfg ccfg : Configuration) (cidx li : w64),
      r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
      cfgAtIs γ s.log (uint.nat li) cfg ∗ ⌜uint.nat li = lastCfgIdx s.log⌝ ∗
      ghostVar rc.dur.role (1 : Qp).half st ∗
      (∀ st' : w32, ⌜st' = stCandidate ∨ st' = st⌝ -∗
        r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li -∗
        ghostVar rc.dur.role (1 : Qp).half st' -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗
        mainOwnAt r γ rc i s st') := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, H4, H5, Hst, Hl, Hp, Hv, H8, H9,
    H10, Hpd, Hcm, Hcc, Hc, #Hcfg, #Hccfg, %Hcf, #Hci, H13⟩
  iframe H2
  iexists cfg, ccfg, cidx, li
  iframe Hc Hst
  iframe #
  isplitr; · ipureintro; exact Hcf.1
  iintro %st' %hst' Hc Hst H2
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  ihave Hp : mslot rc.hk i st' $$ [Hp]
  · rcases hst' with h | h
    · subst h; iapply mslot_cand $$ Hp
    · subst h; iexact Hp
  iframe
  iframe #
  isplitl [Hl]
  · rcases hst' with h | h
    · ileft; ipureintro; subst h; decide
    · subst h; iexact Hl
  ipureintro; exact Hcf

/-- (#68 H2b, helper hk: X1) `mainOwnAt_split` with the TimeoutNow token out too, given back (`setState` to a role
other than `Candidate` lends it to the client's role law). -/
theorem mainOwnAt_splitT (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ mslot rc.hk i st ∗ ∃ (cfg ccfg : Configuration) (cidx li : w64),
      r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
      cfgAtIs γ s.log (uint.nat li) cfg ∗ ⌜uint.nat li = lastCfgIdx s.log⌝ ∗
      ghostVar rc.dur.role (1 : Qp).half st ∗
      (∀ st' : w32, ⌜st' ≠ stLeader ∨ st' = st⌝ -∗
        r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li -∗
        ghostVar rc.dur.role (1 : Qp).half st' -∗ mslot rc.hk i st' -∗
        mainOwnAt r γ rc i s st') := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, H4, H5, Hst, Hl, Hp, Hv, H8, H9,
    H10, Hpd, Hcm, Hcc, Hc, #Hcfg, #Hccfg, %Hcf, #Hci, H13⟩
  iframe Hp
  iexists cfg, ccfg, cidx, li
  iframe Hc Hst
  iframe #
  isplitr; · ipureintro; exact Hcf.1
  iintro %st' %hst' Hc Hst Hp
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe
  iframe #
  isplitl [Hl]
  · rcases hst' with h | h
    · ileft; ipureintro; exact h
    · subst h; iexact Hl
  ipureintro; exact Hcf

/-- (#68 H2b, helper hk: X1) `mainOwnAt_split_pw` of `mainOwnAtG`, with its slot out too, taking a new one back (the
TimeoutNow handler lends the token to the client's response law and gets it back at `true`). -/
theorem mainOwnAtG_split_pwT (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (P : IProp GF) :
    mainOwnAtG r γ rc i s st P ⊢ P ∗ ghostVar rc.dur.pw 1 (none : Option Pend) ∗
      ∃ (cfg ccfg : Configuration) (cidx li : w64),
      r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li ∗
      cfgAtIs γ s.log (uint.nat li) cfg ∗ ⌜uint.nat li = lastCfgIdx s.log⌝ ∗
      ghostVar rc.dur.role (1 : Qp).half st ∗
      (∀ (st' : w32) (Q : IProp GF), ⌜st' ≠ stLeader ∨ st' = st⌝ -∗
        r.[Raft, go!"configurations"] ↦ configurations.mk ccfg cidx cfg li -∗
        ghostVar rc.dur.role (1 : Qp).half st' -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ Q -∗
        mainOwnAtG r γ rc i s st' Q) := by
  unfold mainOwnAtG
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, H4, H5, Hst, Hl, Hp, Hv, H8, H9,
    H10, Hpd, Hcm, Hcc, Hc, #Hcfg, #Hccfg, %Hcf, #Hci, H13⟩
  iframe H2 Hp
  iexists cfg, ccfg, cidx, li
  iframe Hc Hst
  iframe #
  isplitr; · ipureintro; exact Hcf.1
  iintro %st' %Q %hst' Hc Hst H2 HQ
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe
  iframe #
  isplitl [Hl]
  · rcases hst' with h | h
    · ileft; ipureintro; exact h
    · subst h; iexact Hl
  ipureintro; exact Hcf

theorem obsArg_candidate' {hk : RaftHooks GF} (γ : GNames) (i : SID) (s : SState) :
    ⊢ obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #(W32 1)) :=
  obsArg_candidate γ i s


end lemmas

/-! ## Elections: the response channels -/

section election
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- A `*voteResult` on the vote channel of candidate `i`'s election of term `T` (tokens `γv`):
its response (owned), the voter's exclusive token of this election, (stage 4) the voter one of the
candidate's configuration's voters `V` (`electSelf` asks only those; stage 3: one of the fixed
voters), its term an existing one, and the vote if granted; (#68 H2b, hook R2) the voter's response
annotation (`respAnn`) unless it is the candidate's own vote or a failed call's (term `T`, not
granted). -/
def voteP (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (V : List SID) (γv : GName) (p : Loc) :
    IProp GF :=
  iprop(∃ (rp : RequestVoteResponse) (j : SID),
    p.[voteResult, go!"RequestVoteResponse"] ↦ rp ∗ (j ↪[γv] () : IProp GF) ∗ ⌜j ∈ V⌝ ∗
    termOk γ (uint.nat rp.Term') ∗ (⌜rp.Granted' = false⌝ ∨ voteIs γ j T i) ∗
    (⌜uint.nat rp.Term' = T ∧ (rp.Granted' = false ∨ j = i)⌝ ∨
      ∃ li lt : Nat, respAnn hk j (.rv i T li lt) rp.Granted' (uint.nat rp.Term')))

/-- A `*preVoteResult` on the pre-vote channel of candidate `i`'s pre-election of term `T` (tokens `γp`):
its response (owned), (#68 H2 R3) the voter's exclusive token of this pre-election and the voter one of
the candidate's configuration's voters `V` (`preElectSelf` asks only those), whose term is `T` or an
existing one (#68 H2b, hook R2: then with its responder's annotation, `respAnn`, of candidate `i`'s
pre-vote request, unless it is the candidate's own pre-vote or a failed call's: term `T`, not
granted). -/
def pvP (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (V : List SID) (γp : GName) (e : Nat) (p : Loc) :
    IProp GF :=
  iprop(∃ (rp : RequestPreVoteResponse) (j : SID),
    p.[preVoteResult, go!"RequestPreVoteResponse"] ↦ rp ∗ (j ↪[γp] () : IProp GF) ∗ ⌜j ∈ V⌝ ∗
    (⌜uint.nat rp.Term' = T⌝ ∨ termOk γ (uint.nat rp.Term')) ∗
    (⌜uint.nat rp.Term' = T ∧ (rp.Granted' = false ∨ j = i)⌝ ∨
      ∃ li lt : Nat, respAnn hk j (.pv i T li lt e) rp.Granted' (uint.nat rp.Term')))

/-- The granted votes counted so far by candidate `i` in term `T`: distinct voters (their
tokens), each with its vote and (#68 H2 R3) its report (`voteAnn`: the candidate's own vote, or the voter's
response annotation). -/
def voteTally (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γv : GName) (G : List SID) : IProp GF :=
  iprop(([∗list] j ∈ G, (j ↪[γv] () : IProp GF) ∗ voteIs γ j T i ∗ voteAnn hk i T j) ∗
    ⌜G.Nodup ∧ ∀ j ∈ G, j ∈ γ.srvs⌝)

theorem voteTally_nil (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γv : GName) :
    ⊢ voteTally (GF := GF) γ hk i T γv [] := by
  unfold voteTally
  isplitl
  · iapply BigSepL.bigSepL_nil.2; iempintro
  ipureintro; exact ⟨List.nodup_nil, by simp⟩

theorem voteTally_add (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γv : GName) (G : List SID) (j : SID)
    (hj : j ∈ γ.srvs) :
    voteTally (GF := GF) γ hk i T γv G ∗ (j ↪[γv] () : IProp GF) ∗ voteIs γ j T i ∗ voteAnn hk i T j ⊢
      voteTally γ hk i T γv (j :: G) := by
  unfold voteTally
  iintro ⟨⟨HG, %hG⟩, Hj, #Hv, #Ha⟩
  ihave %hnot : ⌜j ∉ G⌝ $$ [HG Hj]
  · iintro %hmem
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem
    icases BigSepL.bigSepL_lookup_acc hk $$ HG with ⟨⟨Hk, -⟩, -⟩
    ihave %hne := ghostMapElem_ne γv j j (DFrac.own 1) () () $$ Hj Hk
    exact absurd rfl hne
  isplitl
  · iapply BigSepL.bigSepL_cons.2
    iframe
    iframe #
  ipureintro
  refine ⟨List.nodup_cons.2 ⟨hnot, hG.1⟩, ?_⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hj
  · exact hG.2 x hx

theorem voteTally_votes (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γv : GName) (G : List SID) :
    voteTally (GF := GF) γ hk i T γv G ⊢
      ([∗list] j ∈ G, voteIs γ j T i ∗ voteAnn hk i T j) ∗ ⌜G.Nodup ∧ ∀ j ∈ G, j ∈ γ.srvs⌝ := by
  unfold voteTally
  iintro ⟨HG, %hG⟩
  isplitl
  · iapply BigSepL.bigSepL_mono (fun _ => sep_elim_right) $$ HG
  ipureintro; exact hG

/-- (#68 H2 R3) The granted pre-votes counted so far by candidate `i` in its pre-election of `T`: distinct
voters (their tokens), each with its report (`pgAnn`: the candidate's own pre-vote, or the voter's
response annotation). -/
def pvTally (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γp : GName) (e : Nat) (G : List SID) : IProp GF :=
  iprop(([∗list] j ∈ G, (j ↪[γp] () : IProp GF) ∗ pgAnn hk i T e j) ∗ ⌜G.Nodup⌝)

theorem pvTally_nil (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γp : GName) (e : Nat) :
    ⊢ pvTally (GF := GF) γ hk i T γp e [] := by
  unfold pvTally
  isplitl
  · iapply BigSepL.bigSepL_nil.2; iempintro
  ipureintro; exact List.nodup_nil

theorem pvTally_add (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γp : GName) (e : Nat) (G : List SID) (j : SID) :
    pvTally (GF := GF) γ hk i T γp e G ∗ (j ↪[γp] () : IProp GF) ∗ pgAnn hk i T e j ⊢
      pvTally γ hk i T γp e (j :: G) ∗ ⌜(j :: G).Nodup⌝ := by
  unfold pvTally
  iintro ⟨⟨HG, %hG⟩, Hj, #Ha⟩
  ihave %hnot : ⌜j ∉ G⌝ $$ [HG Hj]
  · iintro %hmem
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hmem
    icases BigSepL.bigSepL_lookup_acc hk $$ HG with ⟨⟨Hk, -⟩, -⟩
    ihave %hne := ghostMapElem_ne γp j j (DFrac.own 1) () () $$ Hj Hk
    exact absurd rfl hne
  isplitl
  · isplitl
    · iapply BigSepL.bigSepL_cons.2
      iframe
      iframe #
    ipureintro; exact List.nodup_cons.2 ⟨hnot, hG⟩
  ipureintro; exact List.nodup_cons.2 ⟨hnot, hG⟩

/-- (#68 H2 R3) A pre-election tally that is a quorum of the voters of `L`'s configuration: the
pre-election won, as reported. -/
theorem pvTally_quorum (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γp : GName) (e : Nat) (G : List SID)
    (L : RLog) (hQ : (∀ j ∈ G, j ∈ cfgOfC γ.cv L) ∧ (cfgOfC γ.cv L).length < 2 * G.length) :
    llogPre γ (lastTerm L) L ∗ pvTally (GF := GF) γ hk i T γp e G ⊢ pvQuorum γ hk i T e := by
  unfold pvTally pvQuorum
  iintro ⟨#Hlp, HG, %hnd⟩
  iexists L, G
  isplitr
  · ipureintro; exact ⟨hnd, hQ.1, hQ.2⟩
  iframe Hlp
  iapply BigSepL.bigSepL_mono (fun _ => sep_elim_right) $$ HG

end election

end github_com.hashicorp.raft

end Perennial

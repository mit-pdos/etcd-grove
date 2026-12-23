/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__leaderLoop.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).leaderLoop`.
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.Raft__leaderLoop
public import Hraft.Proof.github_com.hashicorp.raft.main.MainOwnAt
public import Hraft.Spec.github_com.hashicorp.raft.Raft__config
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getState
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processRPC
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setState
public import Hraft.Spec.github_com.hashicorp.raft.Raft__configurationChangeChIfStable
public import Hraft.Spec.github_com.hashicorp.raft.Raft__appendConfigurationEntry
public import Hraft.Spec.github_com.hashicorp.raft.Raft__getLeadershipTransferInProgress
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getCommitIndex
public import Hraft.Spec.github_com.hashicorp.raft.raftState__setCommitIndex
public import Hraft.Spec.github_com.hashicorp.raft.commitment__getCommitIndex
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setCommittedConfiguration
public import Hraft.Spec.github_com.hashicorp.raft.hasVote
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processLogs
public import Hraft.Spec.github_com.hashicorp.raft.Raft__dispatchLogs
public import Hraft.Spec.github_com.hashicorp.raft.Raft__checkLeaderLease
public import Hraft.Spec.github_com.hashicorp.raft.Raft__verifyLeader_
public import Hraft.Spec.github_com.hashicorp.raft.Raft__pickServer
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLeadershipTransferInProgress
public import Hraft.Spec.github_com.hashicorp.raft.Raft__leadershipTransfer_
public import Hraft.Spec.github_com.hashicorp.raft.followerReplication__cleanNotify
public import Hraft.Spec.github_com.hashicorp.raft.deferError__respond
public import Hraft.Proof.github_com.hashicorp.raft.leader.VerifyCase
public import Hraft.Proof.github_com.hashicorp.raft.leader.Futures
public import Hraft.Proof.github_com.hashicorp.raft.gprot.Snap
public import Hraft.Proof.github_com.hashicorp.raft.main.CfgReq
public import Hraft.Proof.github_com.hashicorp.raft.leader.MainCfg
public import Hraft.Proof.github_com.hashicorp.raft.core.CrashLaws
public import Spec.fmt.Errorf
public import Perennial.Proof.fmt.VisitModel
public import Perennial.Spec.time.After
public import Perennial.Spec.fmt.Errorf

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -12% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 1.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft
open proto gprot

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A select case receiving from a bag channel: its handler runs with the bag's predicate. -/
theorem bag_recv_clause {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [Pos.Countable V]
    {t : go.GoType} [IntoValTyped (GF := GF) V t]
    (ch : Loc) (γc : ChanNames) (P : V → IProp GF) (h : Expr) (Ψ : val → IProp GF) :
    £ 1 ∗ £ 1 ∗ isChanBag γc ch P ∗ ▷ (∀ v, P v -∗ WP (App h (Val (PairV #v #true))) {{ Ψ }}) ⊢
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) h) Ψ := by
  iintro ⟨Hl1, Hl2, #Hb, HΦ⟩
  simp only [chan.blockingClausePre]
  iexists V, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc
  isplitr; · ipureintro; rfl
  isplitr; · iapply is_bag_is_chan γc ch P $$ Hb
  iapply bag_recv_au γc ch P (fun v ok => iprop(WP (App h (Val (PairV #v #ok))) {{ Ψ }}))
    $$ [Hl1 Hl2] Hb HΦ
  iframe

/-- A nonblocking receive from a bag channel (Perennial's `bag_nb_recv_au_now`, with the
not-ready part `True`). -/
theorem bag_nb_recv_au {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [Pos.Countable V]
    (γc : ChanNames) (ch : Loc) (P : V → IProp GF) (Φ : V → Bool → IProp GF) :
    ⊢ isChanBag γc ch P -∗ (∀ v, P v -∗ Φ v true) -∗ nonblockingRecvAu γc V Φ iprop(True) := by
  unfold nonblockingRecvAu
  iintro #Hb HΦ
  isplit
  · iapply _root_.Perennial.bag_nb_recv_au_now γc ch P Φ $$ Hb HΦ
  · itrivial

/-- A select case receiving from a channel that is never sent on. -/
theorem dead_recv_clause {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [Pos.Countable V]
    {t : go.GoType} [IntoValTyped (GF := GF) V t]
    (ch : Loc) (γc : ChanNames) (h : Expr) (Ψ : val → IProp GF) :
    £ 1 ∗ £ 1 ∗ isChanBag (V := V) γc ch (fun _ => iprop(False)) ⊢
      chan.blockingClausePre (.CommClause (.RecvCase t (Val #ch)) h) Ψ := by
  iintro ⟨Hl1, Hl2, #Hb⟩
  iapply bag_recv_clause ch γc _ h Ψ
  iframe; iframe #
  inext; iintro %v Hf; iexfalso; iexact Hf

variable [package_sem : github_com.hashicorp.raft.Assumptions]

theorem ml_mainOwnAt_state (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ ghostVar rc.dur.role (1 : Qp).half st ∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ mainOwnAt r γ rc i s st) := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, %H4, H5, Hst, H7⟩
  iframe Hst
  iintro Hst
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe
  ipureintro; exact H4

/-- (stage 2) The leader loop's deferred functions (`defer func() { close(leftLeaderLoop) }()`,
one per leadership transfer started): the chain stored at `defer` runs safely. -/
def deferOk (defer : Loc) : IProp GF :=
  iprop(∃ f : GoFunc, defer ↦ f ∗ WP (App (Val #f) (Val #())) {{ v, ⌜v = #()⌝ }})


variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

theorem sorted_lt (fs : List InflightItem) (h : (fs.map InflightItem.k).Pairwise (· < ·))
    (t u : Nat) (x y : InflightItem) (ht : fs[t]? = some x) (hu : fs[u]? = some y) (htu : t < u) :
    x.k < y.k := by
  have htl : t < fs.length := (List.getElem?_eq_some_iff.mp ht).1
  have hul : u < fs.length := (List.getElem?_eq_some_iff.mp hu).1
  have := List.Pairwise.rel_getElem_of_lt (i := t) (j := u) (by simpa using htl) (by simpa using hul) h htu
  simp only [List.getElem_map] at this
  rw [(List.getElem?_eq_some_iff.mp ht).2, (List.getElem?_eq_some_iff.mp hu).2] at this
  exact this

/-- The commit step's group (the inflight prefix of indexes `≤ c`, of length `k`): an index past
`c` that is inflight is in the rest. -/
theorem commit_drop_cover (fs : List InflightItem) (k c : Nat)
    (hkc : ∀ t x, t < k → fs[t]? = some x → x.k ≤ c) (x' : Nat) (hx' : c < x')
    (hin : x' ∈ fs.map InflightItem.k) : x' ∈ (fs.drop k).map InflightItem.k := by
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hin
  rw [List.getElem?_map] at ht
  cases hft : fs[t]? with
  | none => rw [hft] at ht; cases ht
  | some y =>
    rw [hft] at ht; simp only [Option.map_some, Option.some.injEq] at ht
    by_cases htk : t < k
    · have := hkc t y htk hft; omega
    · rw [List.mem_iff_getElem?]
      refine ⟨t - k, ?_⟩
      rw [List.getElem?_map, List.getElem?_drop, show k + (t - k) = t by omega, hft]
      simp [ht]

/-- The commit step's group: if `c` is inflight, the group is not empty and its last index is at
least `c` (inflight indexes increase; the group stops at the first index past `c`). -/
theorem commit_in_group (fs : List InflightItem) (hs : (fs.map InflightItem.k).Pairwise (· < ·))
    (k c : Nat) (hkc : ∀ t x, t < k → fs[t]? = some x → x.k ≤ c)
    (hbrk : ∀ x, fs[k]? = some x → c < x.k) (hin : c ∈ fs.map InflightItem.k) :
    0 < k ∧ ∀ y, fs[k - 1]? = some y → c ≤ y.k := by
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hin
  rw [List.getElem?_map] at ht
  cases hft : fs[t]? with
  | none => rw [hft] at ht; cases ht
  | some x =>
    rw [hft] at ht; simp only [Option.map_some, Option.some.injEq] at ht
    have htk : t < k := by
      rcases Nat.lt_or_ge t k with hn | hn
      · exact hn
      exfalso
      have hlt : k < fs.length := by
        have := (List.getElem?_eq_some_iff.mp hft).1; omega
      obtain ⟨z, hz⟩ : ∃ z, fs[k]? = some z := ⟨fs[k], List.getElem?_eq_getElem hlt⟩
      have hcz := hbrk z hz
      rcases Nat.lt_or_eq_of_le hn with h | h
      · have := sorted_lt fs hs k t z x hz hft h; omega
      · subst h; rw [hz] at hft; cases hft; omega
    refine ⟨by omega, fun y hy => ?_⟩
    rcases Nat.lt_or_eq_of_le (show t ≤ k - 1 by omega) with h | h
    · have := sorted_lt fs hs t (k - 1) x y hft hy h; omega
    · subst h; rw [hy] at hft; cases hft; omega

/-- The leader's commit step (`setCommitIndex(commitment.getCommitIndex())`): publish and learn the
commitment's commit index `c` (`learnCommitLeader`, which raises the publications' bound to
`max m c`), then store it (`setCidx_upd`). -/
theorem commit_learn (rc : RCtx GF) (γ : GNames) (E : CoPset) (hE : ↑gprotN ∪ ↑durN ⊆ E) (i : SID)
    (s : SState) (c c0 m : Nat) :
    gprot.Inv (GF := GF) γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ∗
      (⌜c = 0⌝ ∨ ∃ k p, ⌜c ≤ k⌝ ∗ commitIs γ s.term k p) ∗ cidxV rc c0 ∗ pubOwn γ i s.term m ⊢
      |NC={E}=>
      ∃ s1 : SState, srvV rc s1 ∗ cidxV rc c ∗
        pubOwn γ i s.term (Max.max m c) ∗ (⌜c = 0⌝ ∨ pubIs γ s.term c) ∗ ⌜c0 = s.cidx⌝ ∗
        ⌜s1.term = s.term ∧ s1.log = s.log ∧ s1.vterm = s.vterm ∧ s1.vcand = s.vcand ∧
          s.dur.1 ≤ s1.dur.1 ∧ c ≤ s1.dur.1 ∧ s1.cidx = c⌝ := by
  iintro ⟨#HI, #Hd, Hs, #Hl, Hc, Hcc, Hpo⟩ Hnc
  icases Hc with (%Hc | #Hc)
  · subst Hc
    ihave H := setCidx_R γ rc i hE s 0 c0 (Nat.zero_le _) $$ [Hs Hcc]
    · iframe; iframe #
    imod H $$ Hnc with ⟨Hnc, Hs, Hcc, %hc0⟩
    imodintro
    iframe Hnc
    iexists { s with cidx := 0 }
    rw [Nat.max_zero]
    iframe
    isplitr; · ileft; ipureintro; rfl
    isplitr; · ipureintro; exact hc0
    ipureintro; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.zero_le _, rfl⟩
  · icases Hc with ⟨%k, %p, %hck, #Hc⟩
    ihave H := learnCommitLeader_R γ rc i hE s c k p m hck $$ [Hs Hpo]
    · iframe; iframe #
    imod H $$ Hnc with ⟨Hnc, %d, Hs, -, Hpo, #Hpub, %Hdd⟩
    ihave H := setCidx_R γ rc i hE { s with dur := d } c c0 (by simp only; omega) $$ [Hs Hcc]
    · iframe; iframe #
    imod H $$ Hnc with ⟨Hnc, Hs, Hcc, %hc0⟩
    imodintro
    iframe Hnc
    iexists { s with dur := d, cidx := c }
    iframe
    isplitr; · iright; iexact Hpub
    isplitr; · ipureintro; exact hc0
    ipureintro
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩ <;> simp only <;> omega

/-- (hub L1) `configurationChangeChIfStable`'s result gives back `mainOwnAt` (the select's other cases). -/
theorem cch_mainOwnAt (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (ch : Loc)
    (B C : IProp GF) :
    ((⌜ch = chan.nil⌝ ∗ mainOwnAt r γ rc i s stLeader) ∨ (mainOwnAtSt r γ rc i s ∗ B ∗ C)) ⊢
      mainOwnAt r γ rc i s stLeader := by
  iintro (⟨-, H⟩ | ⟨H, -, -⟩)
  · iexact H
  · iapply mainOwnAtSt_mainOwnAt $$ H

end defs
end github_com.hashicorp.raft

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft proto gprot

set_option maxHeartbeats 8000000 in
theorem github_com.hashicorp.raft.Raft.leaderLoop.wp_proof
    (wp_config : github_com.hashicorp.raft.Raft.config.spec (GF := GF) (hG := hG))
    (wp_After : time.After.spec (GF := GF) (hG := hG))
    (wp_getState : github_com.hashicorp.raft.raftState.getState.spec (GF := GF) (hG := hG))
    (wp_processRPC : github_com.hashicorp.raft.Raft.processRPC.spec (GF := GF) (hG := hG))
    (wp_setState : github_com.hashicorp.raft.Raft.setState.spec (GF := GF) (hG := hG))
    (wp_configurationChangeChIfStable :
      github_com.hashicorp.raft.Raft.configurationChangeChIfStable.spec (GF := GF) (hG := hG))
    (wp_getLeadershipTransferInProgress :
      github_com.hashicorp.raft.Raft.getLeadershipTransferInProgress.spec (GF := GF) (hG := hG))
    (wp_setLeadershipTransferInProgress :
      github_com.hashicorp.raft.Raft.setLeadershipTransferInProgress.spec (GF := GF) (hG := hG))
    (wp_getCommitIndex : github_com.hashicorp.raft.raftState.getCommitIndex.spec (GF := GF) (hG := hG))
    (wp_setCommitIndex : github_com.hashicorp.raft.raftState.setCommitIndex.spec (GF := GF) (hG := hG))
    (wp_cmGetCommitIndex : github_com.hashicorp.raft.commitment.getCommitIndex.spec (GF := GF) (hG := hG))
    (wp_setCommittedConfiguration :
      github_com.hashicorp.raft.Raft.setCommittedConfiguration.spec (GF := GF) (hG := hG))
    (wp_hasVote : github_com.hashicorp.raft.hasVote.spec (GF := GF) (hG := hG))
    (wp_processLogs : github_com.hashicorp.raft.Raft.processLogs.spec (GF := GF) (hG := hG))
    (wp_dispatchLogs : github_com.hashicorp.raft.Raft.dispatchLogs.spec (GF := GF) (hG := hG))
    (wp_checkLeaderLease : github_com.hashicorp.raft.Raft.checkLeaderLease.spec (GF := GF) (hG := hG))
    (wp_verifyLeader : github_com.hashicorp.raft.Raft.verifyLeader.spec (GF := GF) (hG := hG))
    (wp_pickServer : github_com.hashicorp.raft.Raft.pickServer.spec (GF := GF) (hG := hG))
    (wp_leadershipTransfer : github_com.hashicorp.raft.Raft.leadershipTransfer.spec (GF := GF) (hG := hG))
    (wp_cleanNotify : github_com.hashicorp.raft.followerReplication.cleanNotify.spec (GF := GF) (hG := hG))
    (wp_respond : github_com.hashicorp.raft.deferError.respond.spec (GF := GF) (hG := hG))
    (wp_Clone : github_com.hashicorp.raft.Configuration.Clone.spec (GF := GF) (hG := hG))
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_appendConfigurationEntry :
      github_com.hashicorp.raft.Raft.appendConfigurationEntry.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.leaderLoop.spec (GF := GF) (hG := hG) :=
  fun r γ rc i s tid => by
  wp_start as ⟨#Hr, Hm, Hcf, Hl, Htok, ⟨%n0v, #Hn0v, %Hn0vl⟩, #Hled⟩
  ihave ⟨#HInv, #Hvoter⟩ := isRaft_proto r γ rc i $$ Hr
  ihave ⟨%eNL, #HeNL⟩ := isRaftErr_of_init (GF := GF) RaftErr.notLeader $$ Hpkg
  ihave #HgNL0 := isRaftErr_global RaftErr.notLeader eNL $$ HeNL
  ihave #HgNL : (globalAddr ErrNotLeader ↦□ eNL : IProp GF) $$ []
  · have e : RaftErr.notLeader.var = ErrNotLeader := rfl
    rw [← e]; iexact HgNL0
  ihave %HeNLne := isRaftErr_nonnil RaftErr.notLeader eNL $$ HeNL
  ihave ⟨%eTP, #HeTP⟩ := isRaftErr_of_init (GF := GF) RaftErr.leadershipTransferInProgress $$ Hpkg
  ihave #HgTP0 := isRaftErr_global RaftErr.leadershipTransferInProgress eTP $$ HeTP
  ihave #HgTP : (globalAddr ErrLeadershipTransferInProgress ↦□ eTP : IProp GF) $$ []
  · have e : RaftErr.leadershipTransferInProgress.var = ErrLeadershipTransferInProgress := rfl
    rw [← e]; iexact HgTP0
  ihave %HeTPne := isRaftErr_nonnil RaftErr.leadershipTransferInProgress eTP $$ HeTP
  wp_apply wp_with_defer as %defer Hdefer
  ihave Hdefer : deferOk defer $$ [Hdefer]
  · unfold deferOk; iexists _; iframe
    wp_auto; ipureintro; rfl
  wp_apply (wp_config r γ rc i) $$ [$Hr] as %cfgv %Hcfgok
  ihave #HtimeI : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  wp_apply (time.After.spec_pkgInit wp_After _) $$ [$HtimeI] as %lc %γlc #Hlease
  ipersist r
  -- (#68 H2b, helper hk: X1, design G) or a TimeoutNow made it a candidate with the transfer flag set (the token
  -- `true`): the loop exits at its next check
  ihave HI : ((∃ (s' : SState) (st : w32) (lc : Loc) (γlc : ChanNames) (sdb : Bool),
      "Hm" ∷ mainOwnAt r γ rc i s' st ∗ "Hcf" ∷ cftH rc false ∗
      "%Hst" ∷ ⌜(st ≠ stLeader ∨ s'.term = s.term) ∧ (sdb = true → st ≠ stLeader)⌝ ∗
      "Hl" ∷ (∃ L : RLog, leaderOwnC r γ rc i s.term L ∗
        ⌜st = stLeader → L = s'.log ∧ n0v < s'.log.length⌝) ∗
      "Htok" ∷ rtok tid ∗
      "stepDown" ∷ stepDown_ptr ↦ sdb ∗
      "lease" ∷ lease_ptr ↦ lc ∗ "#Hlease" ∷ isChanBag γlc lc (fun _ => iprop(True)) ∗
      "Hdefer" ∷ deferOk defer) ∨
    (∃ (s' : SState) (st : w32), "%HstA" ∷ ⌜st = stCandidate⌝ ∗
      "Hm" ∷ mainOwnAtV r γ rc i s' st true none ∗ "Hcf" ∷ cftH rc true ∗
      "Hl" ∷ (∃ L : RLog, leaderOwnC r γ rc i s.term L) ∗ "Htok" ∷ rtok tid ∗
      "Hdefer" ∷ deferOk defer) : IProp GF)
    $$ [Hm Hcf Hl Htok stepDown lease Hdefer]
  · ileft; iexists s, stLeader, lc, γlc, false; iframe; iframe #
    isplitr; · ipureintro; exact ⟨Or.inr rfl, by simp⟩
    iexists s.log; iframe; ipureintro; intro _; exact ⟨rfl, Hn0vl⟩
  ihave #Hcells := isRaft_cells r γ rc i $$ Hr
  unfold raftCells
  icases Hcells with ⟨#HtermC, #HcidxC, #HlogC, #HstC, #HappC, -, -⟩
  imod gprot.isSrv_mem γ ⊤ (by solve_ndisj) i $$ [] with %Hivoter
  · iframe #
  ihave #Himm := isRaft_imm r γ rc i $$ Hr
  unfold raftImm
  icases Himm with ⟨-, #HlocalID, -, -, -, -⟩
  ihave #Hifs := isRaft_ifaces r γ rc i $$ Hr
  unfold raftIfaces
  icases Hifs with ⟨%logsI, %stableI, %snapsI, %transI, %fsmI, %rpcCh, %eof, -, -, -, -, -, -, -, -, -,
    #Htrans, -, #HrpcF, -⟩
  unfold isTransport
  icases Htrans with ⟨#HrpcCh, -⟩
  unfold isRpcChan
  icases HrpcCh with ⟨%γrpc, #HrpcBag⟩
  ihave #Hchans := isRaft_chans r γ rc i $$ Hr
  unfold raftChans deadField deadChan
  icases Hchans with ⟨⟨%applyCh, #HapplyF, %γap, #HapplyBag⟩, ⟨%vch, #HvchF, %γv, #HvBag⟩,
    ⟨%ltCh, #HltF, %γlt, #HltBag⟩, ⟨%fsmCh, #HfsmF, #HfsmSpsc⟩, -, -, -,
    ⟨%csCh, #HcsF, %γcs, #HcsBag⟩, -,
    ⟨%shCh, #HshF, %γsh, #HshBag⟩, ⟨%urCh, #HurF, %γur, #HurBag⟩,
    ⟨%bsCh, #HbsF, %γbs, #HbsBag⟩,
    ⟨%lnCh, #HlnF, %γln, #HlnBag⟩, ⟨%fnCh, #HfnF, %γfn, #HfnBag⟩⟩
  wp_for
  icases HI with (HI | HA)
  rotate_left
  · -- (helper hk: X1) armed: no longer the leader, the loop exits
    iNamed HA
    icases mainOwnAtG_state r γ rc i s' st _ $$ Hm with ⟨Hstv, Hmclose⟩
    wp_apply (wp_getState.1 r rc i st) $$ [$HstC $Hstv] as Hstv
    ihave Hm := Hmclose $$ Hstv
    subst HstA
    wp_if_destruct
    · exfalso; have h := go.intoVal_inj Hif; revert h; decide
    have hne : stCandidate ≠ W32 2 := by decide
    rw [decide_eq_false hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold deferOk
    icases Hdefer with ⟨%f, Hdf, Hwpf⟩
    wp_auto
    wp_bind (App (Val #f) (Val #()))
    iapply wp_wand $$ Hwpf
    iintro %v %hv
    subst hv
    wp_auto
    iapply HΦ
    iframe Hl Htok
    iapply mainOwnC_mainOwn r γ rc i s' stCandidate true hne
    iapply mainOwnP_armed $$ [$Hcf $Hm]
  iNamed HI
  ihave ⟨Hstv, Hmclose⟩ := ml_mainOwnAt_state r γ rc i s' st $$ Hm
  wp_apply (wp_getState.1 r rc i st) $$ [$HstC $Hstv] as Hstv
  ihave Hm := Hmclose $$ Hstv
  wp_if_destruct
  · have hst : st = stLeader := by
      have h := go.intoVal_inj Hif
      simpa [stLeader] using h
    subst hst
    obtain ⟨Hst, Hsdb⟩ := Hst
    have hsdb : sdb = false := by
      cases sdb
      · rfl
      · exact absurd rfl (Hsdb rfl)
    subst hsdb
    rcases Hst with Hst | Hterm
    · exact absurd rfl Hst
    clear Hif
    icases Hl with ⟨%L, Hl, %HL⟩
    obtain ⟨HL', Hlen⟩ := HL rfl
    subst HL'
    icases leaderOwnM_fieldsCm r γ rc i s.term _ _ $$ Hl with ⟨%cc, %sd, %cm, %n0c, %γcm, Hcc, #Hccn,
      Hsd, #Hsdn, Hcm, #Hcmi, Hlclose⟩
    wp_auto
    wp_apply (lc := 2) (wp_configurationChangeChIfStable r γ rc i s' cm)
      $$ [$Hr $Hm $Hcm] as %cch ⟨Hcm, Hcch⟩
    · rw [Hterm]; iexact Hcmi
    ihave Hl := Hlclose $$ Hcc Hsd Hcm
    unfold notifyChan cmChan
    icases Hsdn with ⟨%γsd, #Hsdb⟩
    icases Hccn with ⟨%γccn, #Hccb⟩
    wp_apply_core chan.wp_select_blocking_nil
    -- rpcCh
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause rpcCh γrpc (rpcP γ (raftAnn rc.hk i) rc.snapP i)
      iframe; iframe #
      inext
      iintro %v Hv
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
      wp_auto
      icases mainOwnAt_V r γ rc i s' stLeader $$ Hm with ⟨%b0, %o0, Hm⟩
      wp_apply (wp_processRPC (rpc := v) (s := s') (st := stLeader) (tid := tid) (F := false) (b := b0) (o := o0))
        $$ [$Hr $Hm $Hcf $Hv $Htok] as ⟨%s2, %st2, %F2, Hm, Htok, Hst2⟩
      · ipureintro; intro h; cases h
      iunfold mainOwnR at Hm
      icases Hm with ⟨Hcf, %b2, %o2, Hm, %hF2o, %hrel2⟩
      cases F2
      rotate_left
      · -- (helper hk: X1) a TimeoutNow made it a candidate, the flag set: the loop exits at its next check
        have hF2 : st2 = stCandidate ∧ b2 = true ∧ o2 = none := by
          rcases hrel2 with ⟨h, -⟩ | ⟨-, h2, h3⟩ | ⟨h, -⟩
          · cases h
          · exact ⟨h2, h3, hF2o rfl⟩
          · cases h
        obtain ⟨rfl, rfl, rfl⟩ := hF2
        wp_for_post
        iframe
        iright
        iexists s2, stCandidate
        iframe
        isplitr; · ipureintro; rfl
        iexists s'.log; iexact Hl
      ihave Hm := mainOwnAtV_at r γ rc i s2 st2 b2 o2 $$ Hm
      icases Hst2 with (%Hst2 | ⟨%Hc, -⟩)
      · wp_for_post
        iframe
        ileft
        iexists s2, st2, lc, γlc, false
        iframe; iframe #
        rcases Hst2 with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · isplitr; · ipureintro; exact ⟨Or.inl (by rw [h]; decide), by simp⟩
          iexists s'.log; iframe; ipureintro; intro h'; rw [h] at h'; exact absurd h' (by decide)
        · isplitr; · ipureintro; exact ⟨Or.inr (h2.trans Hterm), by simp⟩
          iexists s'.log; iframe; ipureintro; intro _; rw [h3]; exact ⟨rfl, Hlen⟩
        · isplitr; · ipureintro; exact ⟨Or.inl (by rw [h1]; decide), by simp⟩
          iexists s'.log; iframe; ipureintro; intro h'; rw [h1] at h'; exact absurd h' (by decide)
      · exfalso; exact absurd Hc.2.1 (by decide)
    -- stepDown
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause sd γsd (fun _ => iprop(True))
      iframe; iframe #
      inext
      iintro %v Hv
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
      wp_auto
      ihave ⟨Hstv, Htn, Hmclose⟩ := ml_mainOwnAt_state' r γ rc i s' stLeader $$ Hm
      rw [show (Follower : val) = #stFollower from rfl]
      wp_apply (wp_setState r γ rc i stLeader stFollower s' tid) $$ [$Hr $Hstv $Htok Htn] as ⟨Hstv, -, Htok, Htn⟩
      · isplitr; · unfold ldrArg; ileft; ipureintro; left; rfl
        isplitr; · iapply ml_obsArg_follower γ i s'
        iapply tnIn_of $$ Htn
      ihave Htn := tnOut_ne rc.hk i stFollower (by decide) $$ Htn
      ihave Hm := Hmclose $$ %stFollower Hstv %(by decide) Htn
      wp_for_post
      iframe
      ileft
      iexists s', stFollower, lc, γlc, false
      iframe; iframe #
      isplitr; · ipureintro; exact ⟨Or.inl (by decide), by simp⟩
      iexists s'.log; iframe; ipureintro; intro h'; exact absurd h' (by decide)
    -- leadershipTransferCh
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause ltCh γlt (ltfP γ i)
      iframe; iframe #
      inext
      iintro %fut Hfut
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
      unfold ltfP
      icases Hfut with ⟨%idp, %ap, HID, HAddr, Htarget, Hresp⟩
      wp_auto
      wp_apply (wp_getLeadershipTransferInProgress r γ rc i) $$ [$Hr] as %b -
      wp_if_destruct
      · -- start a transfer
        wp_apply (chan.wp_make1 (V := Unit)) as %llc %γll ⟨#Hllch, %Hllcap, Hllown⟩
        imod (alloc_broadcast_chan (E := ⊤) iprop(True) γll llc) $$ Hllch Hllown with Hllb
        iunfold deferOk at Hdefer
        icases Hdefer with ⟨%f, Hdf, Hwpf⟩
        wp_auto
        ipersist leftLeaderLoop
        icases ownBroadcastChan_open _ _ _ _ $$ Hllb with ⟨%γi, #Hint, Hown⟩
        ihave #HllU : ownBroadcastChan llc γll iprop(True) .Unknown $$ []
        · iapply ownBroadcastChan_close _ _ _ .Unknown γi; iframe #
        ihave Hllb : ownBroadcastChan llc γll iprop(True) .Pending $$ [Hown]
        · iapply ownBroadcastChan_close _ _ _ .Pending γi; iframe; iframe #
        ihave Hdefer : deferOk defer $$ [Hdf Hwpf Hllb]
        · unfold deferOk; iexists _; iframe Hdf
          wp_auto
          wp_apply (wp_broadcast_chan_close llc γll iprop(True)) $$ [$Hllb] as -
          · imodintro; itrivial
          wp_bind (App (Val #f) (Val #()))
          iapply wp_wand $$ Hwpf
          iintro %v' %hv'
          subst hv'
          ipureintro; rfl
        wp_apply (chan.wp_make1 (V := Unit)) as %stc %γst ⟨#Hstch, %Hstcap, Hstown⟩
        imod (alloc_broadcast_chan (E := ⊤) iprop(True) γst stc) $$ Hstch Hstown with Hstb
        icases ownBroadcastChan_open _ _ _ _ $$ Hstb with ⟨%γi2, #Hint2, Hown2⟩
        ihave #HstU : ownBroadcastChan stc γst iprop(True) .Unknown $$ []
        · iapply ownBroadcastChan_close _ _ _ .Unknown γi2; iframe #
        ihave Hstb : ownBroadcastChan stc γst iprop(True) .Pending $$ [Hown2]
        · iapply ownBroadcastChan_close _ _ _ .Pending γi2; iframe; iframe #
        wp_apply (chan.wp_make2 (V := GoInterface) (W64 1)) as %dch %γd ⟨#Hdch, %Hdcap, Hdown⟩
        · ipureintro; decide
        imod (start_bag (fun _ => iprop(True)) _ dch γd trivial) $$ Hdch Hdown with #Hdb
        ipersist stopCh
        ipersist doneCh
        ipersist future
        wp_apply wp_fork $$ [Hresp Hstb]
        · -- the transfer's other goroutine (timeout, leader loop left, or done)
          wp_auto
          wp_apply wp_with_defer as %gd Hgd
          wp_apply (wp_config r γ rc i) $$ [$Hr] as %c2 %Hc2
          ihave #HtimeI : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
          · iPkgInit
          wp_apply (lc := 2) (time.After.spec_pkgInit wp_After _) $$ [$HtimeI] as %tc %γtc #Htc
          wp_join (v := executeVal) iprop(True) at (SelectStmt _) with [Hresp Hstb Hlc1 Hlc2]
          · wp_apply_core chan.wp_select_blocking
            -- the timer
            iapply BigAndL.bigAndL_cons.2
            isplit
            · iapply bag_recv_clause tc γtc (fun _ => iprop(True))
              iframe; iframe #
              inext
              iintro %tv -
              wp_auto
              wp_apply (wp_broadcast_chan_close stc γst iprop(True)) $$ [$Hstb] as -
              · imodintro; itrivial
              ihave #HfmtS : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
              · first | iPkgInit | iframe
              wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) $$ [$HfmtS] as %e -
              · isplitr
                · iapply ownSlice_nil
                · iapply (_root_.Perennial.fmt.argsOk_of_argsWf (by intro ii h; simp at h))
              wp_apply (_root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (fut.[leadershipTransferFuture, go!"deferError"]) (fun _ => iprop(True)) (interface.ok e)) $$ [Hresp] as -
              · ileft; iframe
              wp_apply (wp_bag_receive γd dch (fun _ => iprop(True))) $$ [$Hdb] as %dv -
              wp_join_done
              itrivial
            -- the leader loop left
            iapply BigAndL.bigAndL_cons.2
            isplit
            · dsimp only [chan.blockingClausePre]
              iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, llc, γll
              isplitr; · ipureintro; rfl
              isplitr; · iapply ownBroadcastChan_is_chan $$ HllU
              iapply broadcast_chan_receive _ _ _ _ .Unknown $$ HllU
              iintro -
              wp_auto
              wp_apply (wp_broadcast_chan_close stc γst iprop(True)) $$ [$Hstb] as -
              · imodintro; itrivial
              wp_apply (_root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (fut.[leadershipTransferFuture, go!"deferError"]) (fun _ => iprop(True)) interface.nil) $$ [Hresp] as -
              · ileft; iframe
              wp_apply (wp_bag_receive γd dch (fun _ => iprop(True))) $$ [$Hdb] as %dv -
              wp_join_done
              itrivial
            -- done
            iapply BigAndL.bigAndL_cons.2
            isplit
            · iapply bag_recv_clause dch γd (fun _ => iprop(True))
              iframe; iframe #
              inext
              iintro %err -
              wp_auto
              cases err with
              | ok e =>
                wp_auto
                wp_apply (_root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (fut.[leadershipTransferFuture, go!"deferError"]) (fun _ => iprop(True)) (GoInterface.ok e)) $$ [Hresp]
                  as -
                · ileft; iframe
                wp_join_done
                itrivial
              | nil =>
                wp_auto
                wp_apply (wp_config r γ rc i) $$ [$Hr] as %c3 %Hc3
                ihave #HtimeI : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
                · iPkgInit
                wp_apply (lc := 2) (time.After.spec_pkgInit wp_After _) $$ [$HtimeI] as %tc2 %γtc2 #Htc2
                wp_apply_core chan.wp_select_blocking
                iapply BigAndL.bigAndL_cons.2
                isplit
                · iapply bag_recv_clause tc2 γtc2 (fun _ => iprop(True))
                  iframe; iframe #
                  inext
                  iintro %tv -
                  wp_auto
                  ihave #HfmtS : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
                  · first | iPkgInit | iframe
                  wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) $$ [$HfmtS] as %e -
                  · isplitr
                    · iapply ownSlice_nil
                    · iapply (_root_.Perennial.fmt.argsOk_of_argsWf (by intro ii h; simp at h))
                  wp_apply (_root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (fut.[leadershipTransferFuture, go!"deferError"]) (fun _ => iprop(True)) (interface.ok e)) $$ [Hresp]
                    as -
                  · ileft; iframe
                  wp_join_done
                  itrivial
                iapply BigAndL.bigAndL_cons.2
                isplit
                · dsimp only [chan.blockingClausePre]
                  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, llc, γll
                  isplitr; · ipureintro; rfl
                  isplitr; · iapply ownBroadcastChan_is_chan $$ HllU
                  iapply broadcast_chan_receive _ _ _ _ .Unknown $$ HllU
                  iintro -
                  wp_auto
                  wp_apply (_root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (fut.[leadershipTransferFuture, go!"deferError"]) (fun _ => iprop(True)) interface.nil) $$ [Hresp] as -
                  · ileft; iframe
                  wp_join_done
                  itrivial
                iapply BigAndL.bigAndL_nil.2; itrivial
            iapply BigAndL.bigAndL_nil.2; itrivial
          iintro -
          wp_auto
          wp_apply (wp_setLeadershipTransferInProgress r γ rc i false) $$ [$Hr]
          ipureintro; trivial
        icases leaderOwnM_repl r γ rc i s.term _ _ $$ Hl with ⟨%rs, %rmap, Hrs, Hrsm, #Hshared, %Hcov,
          Hlclose⟩
        wp_if_destruct
        · -- no target: the most up-to-date follower
          iapply wp_ncmod _ _ rfl (mainOwnAt_leader_cfg r γ rc i s')
          isplitl [Hm]; · iframe; iframe #
          iintro ⟨Hm, %Hl1⟩
          icases mainOwnAt_conf r γ rc i s' stLeader $$ Hm with ⟨%ccfg, %cfg, %cidx, %li, Hconf, #Hcfg,
            -, %Hli, Hmclose⟩
          iunfold cfgAtIs at Hcfg
          icases Hcfg with (⟨%h0, -⟩ | ⟨%ss, %ec, #Hcv0, -⟩)
          · exfalso; omega
          wp_apply (wp_pickServer r γ rc i s.term ccfg cfg cidx li ss rs rmap)
            $$ [$Hr $Hconf $Hcv0 $Hrs $Hrsm $Hshared] as %p ⟨Hconf, Hrs, Hrsm, Hp⟩
          ihave Hm := Hmclose $$ Hconf
          icases Hp with (%Hpn | ⟨%j, %st, Hpj, %hst⟩)
          · subst Hpn
            wp_auto
            ihave #HfmtS : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
            · first | iPkgInit | iframe
            wp_apply (wp_Errorf _ slice.nil [] (DFrac.own 1)) $$ [$HfmtS] as %e -
            · isplitr
              · iapply ownSlice_nil
              · iapply (_root_.Perennial.fmt.argsOk_of_argsWf (by intro ii h; simp at h))
            wp_apply (wp_bag_send γd dch (interface.ok e) (fun _ => iprop(True))) $$ [$Hdb]
            ihave Hl := Hlclose $$ Hrs Hrsm
            wp_for_post
            iframe
            ileft
            iexists s', stLeader, lc, γlc, false; iframe; iframe #
            isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
            iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
          · ihave %Hpnn := typedPointsto_not_null _ _ _ $$ Hpj
            iStructNamed Hpj
            ipersist ID
            ipersist Address
            wp_if_destruct
            · exact absurd rfl Hpnn
            · wp_apply (wp_map_lookup2 ServerID.ty (go.GoType.PointerType followerReplication.ty) rs rmap
                j (DFrac.own 1)) $$ [$Hrsm] as Hrsm
              rw [hst.1]
              simp only [Option.getD_some, Option.isSome_some]
              wp_auto
              wp_apply (wp_setLeadershipTransferInProgress r γ rc i true) $$ [$Hr]
              ihave #Hsh := BigSepM.bigSepM_lookup hst.1 $$ Hshared
              wp_bind (Fork _)
              iapply wp_fork_rtok
              · inext
                iintro %t Htk
                wp_apply (wp_leadershipTransfer r γ rc i s.term j st stc dch γst γd iprop(True) t)
                  $$ [$Hr $Hsh $HstU $Hdb $Htk $Hled] as Htk
                iframe; ipureintro; simp
              inext
              wp_auto
              ihave Hl := Hlclose $$ Hrs Hrsm
              wp_for_post
              iframe
              ileft
              iexists s', stLeader, lc, γlc, false; iframe; iframe #
              isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
              iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
        · -- a target given (any server `j ≠ i`; stage 4: maybe without a replication goroutine)
          icases Htarget with (⟨%h1, %h2⟩ | ⟨%j, #Hidp, #Hap, #Hjv, %Hji⟩)
          · exact absurd h1 Hif
          wp_auto
          wp_apply (wp_map_lookup2 ServerID.ty (go.GoType.PointerType followerReplication.ty) rs rmap
            j (DFrac.own 1)) $$ [$Hrsm] as Hrsm
          cases hst : rmap !! j with
          | none =>
            simp only [Option.getD_none, Option.isSome_none]
            wp_auto
            wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.any))))
              (Val (LiteralValueV _)))
            iapply wp_slice_literal (V := GoInterface) (t := go.any)
              [interface.mkOk ServerID.ty #j]
            wp_auto
            isplitl []; · ipureintro; rfl
            iintro %asl ⟨Hasl, -⟩
            wp_auto
            -- `%s` of the `ServerID` (a named string with no methods): Perennial's `fmt.Errorf`
            ihave #HfmtS : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
            · first | iPkgInit | iframe
            wp_apply (wp_Errorf _ _ [interface.mkOk ServerID.ty #j] (DFrac.own 1)) $$ [$HfmtS $Hasl]
              as %e2 -
            · iapply _root_.Perennial.fmt.argsOk_intro (by rfl)
              simp only [_root_.Perennial.fmt.argsOkAt]
              isplitr
              · iapply _root_.Perennial.fmt.argOkAt_of_argWf
                intro ii hii
                cases hii
                refine EtcdGrove.fmt.argWf_of_argsWf
                  (_root_.Perennial.fmt.ArgsWf.cons_named_string _ _ _ ?_ ?_ ?_ ?_ _root_.Perennial.fmt.ArgsWf.nil)
                · unfold ServerID.ty; intro h; cases h
                · unfold ServerID.ty
                  simp only [_root_.Perennial.fmt.IsIntType]
                  simp only [not_or]
                  repeat' apply And.intro
                  all_goals first | (intro h; cases h) | (intro h; injection h with h1; simp at h1) | simp
                · exact go.IsUnderlying.is_underlying
                · exact _root_.Perennial.fmt.NoFmtMethods.of_methodSetIs_nil _
              · itrivial
            wp_apply (wp_bag_send γd dch (interface.ok e2) (fun _ => iprop(True))) $$ [$Hdb]
            ihave Hl := Hlclose $$ Hrs Hrsm
            wp_for_post
            iframe
            ileft
            iexists s', stLeader, lc, γlc, false; iframe; iframe #
            isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
            iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
          | some st =>
            simp only [Option.getD_some, Option.isSome_some]
            wp_auto
            wp_apply (wp_setLeadershipTransferInProgress r γ rc i true) $$ [$Hr]
            ihave #Hsh := BigSepM.bigSepM_lookup hst $$ Hshared
            wp_bind (Fork _)
            iapply wp_fork_rtok
            · inext
              iintro %t Htk
              wp_apply (wp_leadershipTransfer r γ rc i s.term j st stc dch γst γd iprop(True) t)
                $$ [$Hr $Hsh $HstU $Hdb $Htk $Hled] as Htk
              iframe; ipureintro; simp
            inext
            wp_auto
            ihave Hl := Hlclose $$ Hrs Hrsm
            wp_for_post
            iframe
            ileft
            iexists s', stLeader, lc, γlc, false; iframe; iframe #
            isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
            iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩

      · -- a transfer is in progress
        wp_apply (_root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (fut.[leadershipTransferFuture, go!"deferError"]) (fun _ => iprop(True)) eTP) $$ [Hresp] as -
        · ileft; iframe
        wp_for_post
        iframe
        ileft
        iexists s', stLeader, lc, γlc, false; iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
        iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
    -- commitCh
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause cc γccn (fun _ => monoNatLbOwn γcm (n0c + 1))
      iframe; iframe #
      inext
      iintro %v #Hv
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      wp_auto
      iunfold mainOwnAt at Hm
      icases Hm with ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %cp, Hsrv, Hdur, HownS, %Hvm, HlastLog,
        Hstv, Hldr0, HlogPend, Hreg, Happ, %Ha, Hprod, Hpdn, Hcomp, %Hcp, Hconf, #Hcfg, #Hccfg, %Hli, #Hcmt,
        #Hlch, #Hlchan, Hlown, %Hlcap⟩
      icases Hldr0 with (%Hc | ⟨#Hldr, ⟨%m, Hpo, %Hma⟩, Hccm, %n0m, #Hn0m, Hcix, #Hcl⟩)
      · exact absurd rfl Hc
      unfold leaderOwnMat
      icases Hl with ⟨%cc', %cm', %infl, %fs, %rs, %rmap, %nt, %sd', %n0, #Hldr', #Hlen0, Hcc, #Hccn',
        Hcm, #Hcmi', Hinfl, Hinfls, Hinflc, %Hfs, Hfs, Hrs, Hrsm, Hrmap, Hnt, HNMp, Hsd, #Hsdn', %Hcov,
        %pb, #Hpb, %Hpbc, Hlca, %Hn0eq⟩
      ihave %Hnn := len0Is_agree γ s'.term n0m n0 $$ [Hn0m Hlen0]
      · rw [Hterm]; iframe #
      subst Hnn
      subst Hn0eq
      -- (#68 H2b, helper ci) the publications' bound whole (the arm's half and the leader state's), the commit
      -- index within the election part or a publication, so within the bound
      unfold leaderCmAt
      icases Hlca with ⟨%pm, #Hcmg, #Hcch', Hph, Hpml⟩
      ihave Hph : pubHalf γ i s'.term pm $$ [Hph]
      · rw [Hterm]; iexact Hph
      ihave ⟨Hpo, %Hpmm⟩ := pubHalf_combine γ i s'.term pm m $$ [Hph Hpo]
      · iframe
      subst Hpmm
      ihave Hcixm : (|={⊤}=> pubOwn γ i s'.term m ∗ ⌜s'.cidx ≤ n0m ∨ s'.cidx ≤ m⌝ : IProp GF) $$ [Hpo Hcix]
      · icases Hcix with (%h | ⟨%k, %p, -, -, #Hpl⟩)
        · imodintro; iframe; ipureintro; left; exact h
        · unfold pubLe
          icases Hpl with ⟨%k', #Hpk, %hk'⟩
          imod pubIs_le γ ⊤ (by solve_ndisj) i s'.term k' m $$ [Hpo] with ⟨Hpo, %hkm⟩
          · iframe; iframe #
          imodintro; iframe; ipureintro; right; omega
      imod Hcixm with ⟨Hpo, %Hcixm⟩
      ihave ⟨%k0, #Hk0, %Hk0⟩ : (∃ k0 : Nat, monoNatLbOwn γcm k0 ∗ ⌜n0m + 1 ≤ k0 ∧ m ≤ k0⌝ : IProp GF)
        $$ [Hpml]
      · icases Hpml with (%h | #Hlbm)
        · iexists (n0m + 1); iframe Hv; ipureintro; omega
        · by_cases hmn : m ≤ n0m + 1
          · iexists (n0m + 1); iframe Hv; ipureintro; omega
          · iexists m; iframe Hlbm; ipureintro; omega
      ihave Hpo : pubOwn γ i s.term m $$ [Hpo]
      · rw [← Hterm]; iexact Hpo
      imod pb_le (γ := γ) ⊤ (by solve_ndisj) i s.term pb m $$ [Hpo] with ⟨Hpo, %Hpbm⟩
      · iframe; iframe #
      wp_apply (wp_getCommitIndex.1 r γ rc i s') $$ [$Hsrv $HInv $HcidxC $HlogC] as Hsrv
      iapply wp_ncmod _ _ rfl (srvV_facts γ rc i s')
      isplitl [Hsrv]; · iframe; iframe #
      iintro ⟨Hsrv, -, %Hfacts0⟩
      wp_apply (wp_cmGetCommitIndex γ rc i s.term cm' γcm k0) $$ [$Hcmg $Hk0] as %c ⟨%Hck0, #Hlbc, Hc⟩
      ihave #Hc := Hc
      ihave %Hcn0 : ⌜uint.nat c = 0 ∨ n0m < uint.nat c⌝ $$ []
      · icases Hc with (%Hc | ⟨%n0', %k, %pk, #Hn0', %Hk, -⟩)
        · ipureintro; left; rw [Hc]; rfl
        · ihave %He := len0Is_agree γ s.term n0m n0' $$ [$Hlen0 $Hn0']
          ipureintro; right; omega
      -- (#68 R4) the commit index's provenance: a leader commit of `s.term` with its quorum
      ihave #Hcl0 : ⌜uint.nat c = 0⌝ ∨ ∃ n0 : Nat, leaderIs γ s.term i ∗ len0Is γ s.term n0 ∗
          ⌜n0 < uint.nat c⌝ ∗ (∃ k p, ⌜uint.nat c ≤ k⌝ ∗ commitIs γ s.term k p) ∗
          ledCommit γ rc i s.term (uint.nat c) $$ []
      · icases Hc with (%Hc | ⟨%n0', %k, %pk, #Hn0', %Hk, #Hck, #Hlq⟩)
        · ileft; ipureintro; rw [Hc]; rfl
        · iright
          iexists n0'
          iframe #
          isplitr; · ipureintro; exact Hk.1
          ipureintro; exact Hk.2
      wp_apply (wp_setCommitIndex r γ rc i c (iprop(∃ s1 : SState, srvV rc s1 ∗
          pubOwn γ i s.term (Max.max m (uint.nat c)) ∗
          (⌜uint.nat c = 0⌝ ∨ pubIs γ s.term (uint.nat c)) ∗
          ⌜s1.term = s'.term ∧ s1.log = s'.log ∧ s1.vterm = s'.vterm ∧ s1.vcand = s'.vcand ∧
            s'.dur.1 ≤ s1.dur.1 ∧ uint.nat c ≤ s1.dur.1 ∧ s1.cidx = uint.nat c⌝)))
        $$ [Hsrv Hpo] as ⟨⟨%s1, Hsrv, Hpo, #Hpubc, %Hs1⟩, #HcLc⟩
      · iframe #
        iintro %c0 Hcc Hnc
        rw [← Hterm]
        ihave H := commit_learn rc γ (⊤ \ ↑cidxN) (by unfold gprotN durN cidxN raftN; solve_ndisj) i s' (uint.nat c) c0 m
          $$ [Hsrv Hcc Hpo]
        · iframe; iframe #
          rw [Hterm]
          icases Hc with (%Hc | ⟨%n0', %k, %pk, -, %Hk, #Hc, -⟩)
          · ileft; ipureintro; rw [Hc]; rfl
          · iright; iexists k, pk; iframe Hc; ipureintro; exact Hk.2
        imod H $$ Hnc with ⟨Hnc, %s1, Hsrv, Hcc, Hpo, Hpubc, %hc0, %Hs1⟩
        -- (#68 H2b, helper rx) the commit index is durable after the step (`durLb`)
        ihave Hdl := srvOwn_durLb_R γ rc i gd_diff_cidxN s1 $$ [$HInv $HlogC $Hsrv]
        imod Hdl $$ Hnc with ⟨Hnc, Hsrv, #Hdl⟩
        -- (#68 H2b, helper rb: sd's finding 2) the snapshot of the commit's setting (`cidxLead`)
        ihave HS0 : iprop([∗list] s0 ∈ ([] : List Snap), histLb (GF := GF) γ s0) $$ []
        · iapply BigSepL.bigSepL_nil.2; iempintro
        ihave Hds0 : iprop([∗list] p ∈ ([] : List (SID × Nat)), durLb (GF := GF) γ p.1 p.2) $$ []
        · iapply BigSepL.bigSepL_nil.2; iempintro
        imod histLb_now γ (⊤ \ ↑cidxN) (by unfold gprotN cidxN raftN; solve_ndisj) [] [] (by simp)
          $$ [HInv HS0 Hds0] with ⟨%s0, #Hs0, -⟩
        · iframe #; iframe
        ihave Hsnw := srvOwn_now_R γ rc i gd_diff_cidxN s1 s0 $$ [$HInv $HlogC $Hsrv $Hs0]
        imod Hsnw $$ Hnc with ⟨Hnc, Hsrv, %sn, #Hsn, %Hsn⟩
        ihave #Hcwhy : ⌜uint.nat c = 0⌝ ∨ cidxWhy γ rc i (uint.nat c) $$ []
        · icases Hcl0 with (%h | ⟨%n0', #Hx1, #Hx2, %Hx3, #Hx4, #Hx5⟩)
          · ileft; ipureintro; exact h
          · iright; unfold cidxWhy; ileft; iexists s'.term; unfold cidxLead; iexists n0'
            iframe Hx1 Hx2 Hx4 Hx5
            isplitr; · ipureintro; exact Hx3
            iexists sn; iframe Hsn
            ipureintro
            exact ⟨by rw [Hsn.2.1, Hs1.1], by rw [Hsn.2.2]; exact Hs1.2.2.2.2.2.1⟩
        imodintro
        iframe Hnc Hcc
        -- (#68 H2b, helper ci) the commit index does not decrease: the commitment's index is at least `k0`
        isplitr; · ipureintro; rw [hc0]; omega
        isplitr
        · iapply cidxProv_intro γ rc i (uint.nat c) $$ [$Hcwhy]
          iapply durLb_mono γ i s1.dur.1 (uint.nat c) Hs1.2.2.2.2.2.1 $$ Hdl
        iframe
        ipureintro; exact Hs1
      iapply wp_ncmod _ _ rfl (srvV_facts γ rc i s1)
      isplitl [Hsrv]; · iframe; iframe #
      iintro ⟨Hsrv, -, %Hfacts1⟩
      obtain ⟨hs1t, hs1l, hs1vt, hs1vc, hs1d, hcd, hs1c⟩ := Hs1
      have hsc63 : s'.cidx < 2 ^ 62 := by
        have := Hfacts0.2.2.1; have := Hfacts0.2.1; have := Hfacts0.2.2.2.2.2.2.1; omega
      have hli63 : uint.nat li ≤ s'.log.length := by rw [Hli.1]; exact (lastCfgIdx_spec s'.log).1
      wp_join iprop(∃ (ccfg' : Configuration) (cidx' : w64) (sdb' : Bool),
          r.[Raft, go!"configurations"] ↦ configurations.mk ccfg' cidx' cfg li ∗
          cfgAtIs γ s'.log (uint.nat cidx') ccfg' ∗ cmtIdx γ s'.term s'.log (uint.nat cidx') ∗
          (⌜cidx' ≠ li ∨ uint.nat li ≤ n0m⌝ ∨
            ∃ k p : Nat, commitIs γ s'.term k p ∗ ⌜uint.nat li ≤ k⌝) ∗
          ⌜cidx' = li ∨ (uint.nat cidx' = lastCfgIdx (s'.log.take (uint.nat li - 1)) ∧ a < uint.nat li ∧
              uint.nat c < uint.nat li)⌝ ∗
          stepDown_ptr ↦ sdb' ∗ commitIndex_ptr ↦ c ∗ srvV rc s1) with [Hconf stepDown commitIndex Hsrv]
        as ⟨%ccfg', %cidx', %sdb', Hconf, #Hccfg', #Hcmt', #Hcl', %Hcfg', stepDown, commitIndex, Hsrv⟩
      · wp_if_destruct
        · -- the latest configuration becomes the committed one
          have hlic : uint.nat li ≤ uint.nat c := by word
          have hli1 : 1 ≤ uint.nat li := by word
          wp_apply (wp_setCommittedConfiguration r ccfg cfg cidx li cfg li) $$ [$Hconf] as Hconf
          ihave Hcfg2 := Hcfg
          iunfold cfgAtIs at Hcfg2
          icases Hcfg2 with (⟨%h0, -⟩ | ⟨%ss, %ec, Hcv0, %Hec⟩)
          · exfalso; omega
          iunfold cfgVal at Hcv0
          icases Hcv0 with ⟨#Hss, %Hssok⟩
          wp_apply (wp_hasVote cfg ss DFrac.discard i) $$ [$Hss] as -
          · ipureintro; exact Hssok.1
          iapply wp_ncmod _ _ rfl (durFact γ rc i (E := ⊤) (by solve_ndisj) s1 iprop(gprot.Inv γ) _
            (cmtIdx_dur γ (⊤ \ ↑durN) dvN_gprot_dur i s1 (uint.nat li) (by omega)))
          isplitl [Hsrv]; · iframe; iframe #
          iintro ⟨Hsrv, #Hcmtl⟩
          ihave #Hclc : (⌜li ≠ li ∨ uint.nat li ≤ n0m⌝ ∨
              ∃ k p : Nat, commitIs γ s'.term k p ∗ ⌜uint.nat li ≤ k⌝ : IProp GF) $$ []
          · icases Hc with (%Hc0 | ⟨%n0', %k, %pk, -, %Hk, #Hck, -⟩)
            · exfalso; subst Hc0; have : uint.nat (W64 0) = 0 := rfl; omega
            · iright; iexists k, pk; rw [Hterm]; iframe #; ipureintro; omega
          wp_if_destruct
          · isplitr; · ipureintro; trivial
            iexists cfg, li, false; iframe
            rw [← hs1t, ← hs1l]
            iframe #
            ipureintro; exact Or.inl rfl
          · isplitr; · ipureintro; trivial
            iexists cfg, li, true; iframe
            rw [← hs1t, ← hs1l]
            iframe #
            ipureintro; exact Or.inl rfl
        · have hcl : uint.nat c < uint.nat li := by word
          isplitr; · ipureintro; trivial
          iexists ccfg, cidx, false; iframe; iframe #
          ipureintro
          rcases Hli.2 with h | ⟨h1, h2⟩
          · left; exact h
          · right; exact ⟨h1, h2, hcl⟩
      · -- `latestIndex ≤ oldCommitIndex`: the latest configuration is the committed one
        have hle : uint.nat li ≤ s'.cidx := by word
        iexists ccfg, cidx, false; iframe; iframe #
        have hcidx : cidx = li := by
          rcases Hli.2 with h | ⟨-, h⟩
          · exact h
          · exfalso; omega
        ipureintro
        exact Or.inl hcidx
      wp_apply (wp_map_make1 (K := w64) (V := Loc) go.uint64 (go.GoType.PointerType logFuture.ty))
        as %gfm Hgfm
      wp_join iprop(∃ (k : Nat) (M : GMap w64 Loc) (lidx : w64),
          groupReady_ptr ↦ W64 k ∗ gfm ↦$ M ∗ lastIdxInGroup_ptr ↦ lidx ∗
          ⌜k ≤ fs.length ∧ (∀ t x, t < k → fs[t]? = some x → x.k ≤ uint.nat c) ∧
            (k = 0 → lidx = W64 0) ∧ (0 < k → ∃ x, fs[k - 1]? = some x ∧ uint.nat lidx = x.k) ∧
            (∀ x, fs[k]? = some x → uint.nat c < x.k)⌝ ∗
          ([∗map] key ↦ f ∈ M, ∃ e, futResp γ rc i f (uint.nat key) e ∗
            ⌜ent s1.log (uint.nat key) = some e⌝) ∗
          ([∗list] x ∈ fs.drop k, futResp γ rc i x.f x.k x.e ∗ llogIdx γ s.term x.k x.e) ∗
          commitIndex_ptr ↦ c ∗ infl ↦* fs.map InflightItem.f ∗
          r.[Raft, go!"leaderState"].[leaderState, go!"inflight"] ↦ infl ∗ srvV rc s1 ∗
          groupFutures_ptr ↦ gfm)
        at next with [groupReady Hgfm lastIdxInGroup Hfs commitIndex Hinfls Hinfl Hsrv groupFutures
          commitLog i]
        as ⟨%k, %M, %lidx, groupReady, Hgfm, lastIdxInGroup, %Hk, HM, Hfs, commitIndex, Hinfls,
          Hinfl, Hsrv, groupFutures⟩
      · ihave HI2 : (∃ (k : Nat) (M : GMap w64 Loc) (lidx : w64) (cl : Loc),
            "i" ∷ i_ptr ↦ W64 k ∗ "groupReady" ∷ groupReady_ptr ↦ W64 k ∗ "Hgfm" ∷ gfm ↦$ M ∗
            "lastIdxInGroup" ∷ lastIdxInGroup_ptr ↦ lidx ∗ "commitLog" ∷ commitLog_ptr ↦ cl ∗
            "%Hk" ∷ ⌜k ≤ fs.length ∧ (∀ t x, t < k → fs[t]? = some x → x.k ≤ uint.nat c) ∧
              (k = 0 → lidx = W64 0) ∧ (0 < k → ∃ x, fs[k - 1]? = some x ∧ uint.nat lidx = x.k) ∧
              (∀ key f, M !! key = some f → ∃ t x, t < k ∧ fs[t]? = some x ∧ uint.nat key = x.k)⌝ ∗
            "HM" ∷ ([∗map] key ↦ f ∈ M, ∃ e, futResp γ rc i f (uint.nat key) e ∗
              ⌜ent s1.log (uint.nat key) = some e⌝) ∗
            "Hfs" ∷ ([∗list] x ∈ fs.drop k, futResp γ rc i x.f x.k x.e ∗ llogIdx γ s.term x.k x.e) : IProp GF)
          $$ [i groupReady Hgfm lastIdxInGroup commitLog Hfs]
        · iexists 0, ∅, (W64 0), _; iframe
          isplitr
          · ipureintro
            refine ⟨Nat.zero_le _, fun t x ht => absurd ht (Nat.not_lt_zero _), fun _ => rfl,
              fun h => absurd h (Nat.lt_irrefl _), fun key f h => by simp at h⟩
          iapply BigSepM.bigSepM_empty.2; iempintro
        wp_for HI2
        wp_if_destruct
        · have Hif' : sint.Z (W64 (k : Int)) < sint.Z infl.len := by
            first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
          obtain ⟨Hkle, Hkc, Hk0, Hkpos, HMk⟩ := Hk
          ihave %Hinfllen := ownSlice_len $$ Hinfls
          simp only [List.length_map] at Hinfllen
          have hlen63 : sint.nat infl.len < 2 ^ 63 := by word
          have hk : k < fs.length := by word
          have hk63 : k < 2 ^ 63 := by omega
          list_elem fs k as x
          rw [if_pos (show 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) < sint.Z infl.len from
            ⟨by word, Hif'⟩)]
          wp_apply (wp_load_slice_index infl (sint.Z (W64 k)) (fs.map InflightItem.f) (DFrac.own 1)
            x.f (by word)) $$ [$Hinfls] as Hinfls
          · ipureintro; rw [show (sint.Z (W64 (k : Int))).toNat = k by word]; simp [Hx_lookup]
          have hdrop : fs.drop k = x :: fs.drop (k + 1) := by
            rw [List.drop_eq_getElem_cons hk]; congr; exact (List.getElem?_eq_some_iff.mp Hx_lookup).2
          rw [hdrop]
          icases Hfs with ⟨⟨Hxr, #Hxl⟩, Hfs⟩
          unfold futResp
          icases Hxr with ⟨#Hlp, Hresp, Hde⟩
          unfold logPtr logIs
          icases Hlp with ⟨%lv, #Hlv, %Hlvi, #Hd, #Hext⟩
          ihave Hlv2 := Hlv
          iStructNamed Hlv2
          wp_auto
          wp_if_destruct
          · wp_for_post
            isplitr; · ipureintro; rfl
            iexists k, M, lidx
            rw [hdrop]
            iframe
            isplitr
            · ipureintro
              refine ⟨Hkle, Hkc, Hk0, Hkpos, fun y hy => ?_⟩
              rw [Hx_lookup] at hy; cases hy
              have := Hlvi.1; word
            iframe #
            ipureintro; exact Hlvi
          · iapply wp_ncmod _ _ rfl (srvV_llogIdx_leader γ rc i s1 x.k x.e)
            isplitl [Hsrv]; · iframe; iframe #; rw [hs1t, Hterm]; iframe #
            iintro ⟨Hsrv, %Hent⟩
            wp_apply (wp_mapInsert go.uint64 gfm M lv.Index' x.f) $$ [$Hgfm] as Hgfm
            wp_for_post
            have hxk : uint.nat lv.Index' = x.k := Hlvi.1
            have hxc : x.k ≤ uint.nat c := by word
            have hfresh : M !! lv.Index' = none := by
              cases hM : M !! lv.Index' with
              | none => rfl
              | some f =>
                obtain ⟨t, y, ht, hy, hyk⟩ := HMk _ _ hM
                have := sorted_lt fs Hfs t k y x hy Hx_lookup ht
                omega
            iframe
            iexists (k + 1), <[lv.Index' := x.f]> M, lv.Index', x.f
            rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
            iframe
            isplitr
            · ipureintro
              refine ⟨by omega, fun t y ht hy => ?_, fun h => absurd h (Nat.succ_ne_zero _),
                fun _ => ⟨x, by simpa using Hx_lookup, hxk⟩, fun key f hkf => ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
                · exact Hkc t y ht hy
                · subst ht; rw [Hx_lookup] at hy; cases hy; exact hxc
              · by_cases hkey : key = lv.Index'
                · subst hkey; exact ⟨k, x, Nat.lt_succ_self _, Hx_lookup, hxk⟩
                · rw [GMap.lookup_insert_ne _ _ (Ne.symm hkey)] at hkf
                  obtain ⟨t, y, ht, hy, hyk⟩ := HMk _ _ hkf
                  exact ⟨t, y, by omega, hy, hyk⟩
            iapply (BigSepM.bigSepM_insert hfresh).2
            iframe
            iexists x.e
            isplitl [Hde]
            · isplitr
              · iexists lv; iframe #; ipureintro; exact ⟨rfl, Hlvi.2⟩
              rw [hxk]; iexact Hde
            ipureintro; rw [hxk]; exact Hent
        · obtain ⟨Hkle, Hkc, Hk0, Hkpos, -⟩ := Hk
          have hnP : ¬ (sint.Z (W64 (k : Int)) < sint.Z infl.len) := by
            intro h; apply Hif; first | exact h | rw [decide_eq_true h]
          have hc : decide ((#(decide (sint.Z (W64 (k : Int)) < sint.Z infl.len)) : val) = #false) = true := by
            rw [decide_eq_false hnP]; exact decide_eq_true rfl
          try rw [if_pos hc]
          try simp only [decide_eq_false hnP, _root_.decide_true, ↓reduceIte]
          ihave %Hinfllen := ownSlice_len $$ Hinfls
          simp only [List.length_map] at Hinfllen
          isplitr; · ipureintro; trivial
          iexists k, M, lidx; iframe
          ipureintro
          refine ⟨Hkle, Hkc, Hk0, Hkpos, fun y hy => ?_⟩
          exfalso
          have := (List.getElem?_eq_some_iff.mp hy).1
          apply Hif; word
      obtain ⟨Hkle, Hkc, Hk0, Hkpos, Hkbrk⟩ := Hk
      have hcdur : uint.nat c ≤ s1.dur.1 := hcd
      wp_join iprop(∃ (a' : Nat) (infl' : GoSlice) (fs' : List InflightItem),
          monoNatAuthOwn rc.dur.applied (1 : Qp).half a' ∗ fsmProd γ rc a' ∗ ⌜a' ≤ s1.dur.1⌝ ∗
          monoNatAuthOwn rc.dur.comp (1 : Qp).half cp ∗
          r.[Raft, go!"leaderState"].[leaderState, go!"inflight"] ↦ infl' ∗
          infl' ↦* fs'.map InflightItem.f ∗ ownSliceCap Loc infl' (DFrac.own 1) ∗
          ⌜(fs'.map InflightItem.k).Pairwise (· < ·)⌝ ∗
          ([∗list] x ∈ fs', futResp γ rc i x.f x.k x.e ∗ llogIdx γ s.term x.k x.e) ∗
          srvV rc s1 ∗ rtok tid ∗
          ⌜a ≤ a' ∧ uint.nat lidx ≤ a' ∧ fs' = fs.drop k ∧ a' ≤ Max.max a (uint.nat c)⌝)
        with [Happ Hprod Hinfl Hinfls Hinflc Hfs HM Hgfm Hsrv Htok groupReady lastIdxInGroup
          groupFutures Hcomp]
        as ⟨%a', %infl', %fs', Happ, Hprod, %Ha', Hcomp, Hinfl, Hinfls, Hinflc, %Hfs', Hfs, Hsrv, Htok,
          %Haa⟩
      · ihave %Hil := ownSlice_len $$ Hinfls
        simp only [List.length_map] at Hil
        have hk0 : k = 0 := by word
        subst hk0
        rw [List.drop_zero]
        iexists a, infl, fs; iframe
        ipureintro; refine ⟨by omega, Hfs, Nat.le_refl _, ?_, rfl, Nat.le_max_left _ _⟩
        rw [Hk0 rfl]; simp
      · have hk0 : k ≠ 0 := by intro h; subst h; simp at Hif
        obtain ⟨y, hy, hlidx⟩ := Hkpos (Nat.pos_of_ne_zero hk0)
        have hyc : y.k ≤ uint.nat c := Hkc (k - 1) y (by omega) hy
        wp_apply (wp_processLogs r γ rc i lidx gfm M s1 a cp tid)
          $$ [$Hr $Hsrv $Hprod $Happ $Htok $Hcomp HM Hgfm]
          as ⟨Hsrv, Hprod, Happ, Hcomp, Htok, -⟩
        · isplitr; · ipureintro; omega
          isplitr; · iapply cidxLb_le rc (uint.nat c) (uint.nat lidx) (by omega) $$ HcLc
          isplitr; · ipureintro; exact Hcp
          iframe
        ihave %Hil := ownSlice_len $$ Hinfls
        ihave %Hcw := ownSliceCap_wf $$ Hinflc
        simp only [List.length_map] at Hil
        have hk63 : k < 2 ^ 63 := by have : sint.nat infl.len < 2 ^ 63 := by word
                                     omega
        rw [if_pos (show 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) ≤ sint.Z infl.len ∧
          sint.Z infl.len ≤ sint.Z infl.cap from ⟨by word, by word, Hcw.2⟩)]
        wp_auto
        ihave ⟨-, Hinfls⟩ := (ownSlice_split_all (W64 k) infl (DFrac.own 1) _ ⟨by word, by word⟩).1
          $$ Hinfls
        ihave Hinflc := (ownSliceCap_slice infl (W64 k) (DFrac.own 1) ⟨by word, by word, Hcw.2⟩).1
          $$ Hinflc
        rw [show sint.nat (W64 (k : Int)) = k by word, ← List.map_drop]
        isplitr; · ipureintro; rfl
        iexists (Max.max a (uint.nat lidx)), _, fs.drop k
        iframe
        isplitr; · ipureintro; have := hs1d; omega
        ipureintro
        refine ⟨?_, by omega, by omega, rfl, by omega⟩
        rw [List.map_drop]; exact Hfs.sublist (List.drop_sublist _ _)
      obtain ⟨haa, hlidxa, hfs', ha'c⟩ := Haa
      subst hfs'
      obtain ⟨-, Hdurlen1, -⟩ := Hfacts1
      -- the publications' bound stays within what was handed to the FSM
      have hcL : uint.nat c ≤ s'.log.length := by rw [← hs1l]; omega
      have hma' : Max.max m (uint.nat c) ≤ a' := by
        rcases Hcn0 with hc0 | hcn
        · rw [hc0]; omega
        · by_cases hcp : uint.nat c ≤ pb
          · omega
          · have hin : uint.nat c ∈ fs.map InflightItem.k := Hpbc.2 _ (by omega) hcL
            obtain ⟨hk0, hy⟩ := commit_in_group fs Hfs k (uint.nat c) Hkc Hkbrk hin
            obtain ⟨y, hy1, hy2⟩ := Hkpos hk0
            have := hy y hy1
            omega
      ihave Hpbn : (⌜Max.max pb (uint.nat c) = 0⌝ ∨ pubIs γ s.term (Max.max pb (uint.nat c)) : IProp GF)
        $$ [Hpb Hpubc]
      · by_cases hcp : uint.nat c ≤ pb
        · rw [Nat.max_eq_left hcp]; iexact Hpb
        · rw [Nat.max_eq_right (by omega)]; iexact Hpubc
      have hmc : m ≤ uint.nat c := by omega
      ihave Hcix1 : (⌜s1.cidx ≤ n0m⌝ ∨ ∃ k p : Nat, commitIs γ s1.term k p ∗ ⌜s1.cidx ≤ k⌝ ∗
          pubLe γ s1.term s1.cidx : IProp GF) $$ []
      · rw [hs1c, hs1t, Hterm]
        icases Hc with (%Hc0 | ⟨%n0', %k, %pk, #Hn0', %Hk, #Hck, -⟩)
        · ileft; ipureintro; rw [Hc0]; exact Nat.zero_le _
        · iright; iexists k, pk; iframe #
          isplitr; · ipureintro; exact Hk.2
          unfold pubLe
          icases Hpubc with (%hc0' | #Hpc)
          · exfalso; omega
          iexists (uint.nat c); iframe Hpc; ipureintro; omega
      icases (pubOwn_halves γ i s.term (Max.max m (uint.nat c))).1 $$ Hpo with ⟨Hpo, Hph⟩
      ihave Hlcm : leaderCm γ rc i s.term n0m cm' cc' $$ [Hph]
      · unfold leaderCm leaderCmAt; iexists γcm, (Max.max m (uint.nat c)); iframe; iframe #
        iright; rw [Nat.max_eq_right hmc]; iexact Hlbc
      ihave Hldr0 : (⌜stLeader ≠ stLeader⌝ ∨ leaderIs γ s1.term i ∗
          (∃ m', pubHalf γ i s1.term m' ∗ ⌜m' ≤ a'⌝) ∗ ccfgOwn γ i s1.term (lastCfgIdx s1.log) ∗
          ∃ n0 : Nat, len0Is γ s1.term n0 ∗
            (⌜s1.cidx ≤ n0⌝ ∨ ∃ k p : Nat, commitIs γ s1.term k p ∗ ⌜s1.cidx ≤ k⌝ ∗ pubLe γ s1.term s1.cidx) ∗
            (⌜cidx' ≠ li ∨ uint.nat li ≤ n0⌝ ∨
              ∃ k p : Nat, commitIs γ s1.term k p ∗ ⌜uint.nat li ≤ k⌝) : IProp GF) $$ [Hpo Hccm Hcix1]
      · iright; rw [hs1l]; rw [hs1t]; iframe #
        isplitl [Hpo]; · rw [Hterm]; iexists (Max.max m (uint.nat c)); iframe; ipureintro; exact hma'
        iframe Hccm
        rw [← hs1t]; iframe
      have hcov' : inflCover (fs.drop k) (Max.max pb (uint.nat c)) n0m s1.log.length := by
        rw [hs1l]
        refine ⟨Hpbc.1, fun x hx1 hx2 => ?_⟩
        exact commit_drop_cover fs k (uint.nat c) Hkc x (by omega) (Hpbc.2 x (by omega) hx2)
      ihave HownS : (∃ g : w64, stVS rc sst g ∗ ⌜uint.nat g ≤ s1.dur.1⌝ : IProp GF) $$ [HownS]
      · icases HownS with ⟨%g, Hstg, %Hg⟩; iexists g; iframe; ipureintro; omega
      ihave Hm : mainOwnAt r γ rc i s1 stLeader $$ [HownS HlastLog Hstv Hlown Hdur Hconf Happ Hprod Hsrv Hldr0
          HlogPend Hreg Hpdn Hcomp]
      · unfold mainOwnAt
        iexists a', sst, cfg, ccfg', cidx', li, lch, γl, bs, cp
        rw [hs1l]
        iframe; iframe #
        rw [← hs1l]
        ihave #Hcfg1 : cfgAtIs γ s1.log (uint.nat li) cfg $$ []
        · rw [hs1l]; iexact Hcfg
        ihave #Hccfg1 : cfgAtIs γ s1.log (uint.nat cidx') ccfg' $$ []
        · rw [hs1l]; iexact Hccfg'
        ihave #Hcmt1 : cmtIdx γ s1.term s1.log (uint.nat cidx') $$ []
        · rw [hs1l, hs1t]; iexact Hcmt'
        iframe #
        ipureintro
        refine ⟨?_, ⟨Ha', by rw [hs1c]; omega⟩, by omega, ⟨by rw [hs1l]; exact Hli.1, ?_⟩, Hlcap⟩
        · unfold voteMatches at Hvm ⊢; rw [hs1vt, hs1vc, hs1t]; exact Hvm
        · rcases Hcfg' with h | ⟨h1, h2, h3⟩
          · left; exact h
          · right; refine ⟨by rw [hs1l]; exact h1, by omega⟩
      ihave Hl : leaderOwnC r γ rc i s.term s1.log $$ [Hcc Hcm Hinfl Hinfls Hinflc Hfs Hrs Hrsm Hrmap Hnt HNMp Hsd Hpbn Hlcm]
      · unfold leaderOwnC leaderOwnM
        iexists cc', cm', infl', fs.drop k, rs, rmap, nt, sd', n0m
        iframe; iframe #
        ipureintro; exact ⟨Hfs', by rw [hs1l]; exact Hcov, hcov'⟩
      wp_if_destruct
      rotate_left
      · -- removed or demoted: step down (`ShutdownOnRemove` is off)
        wp_apply (wp_config r γ rc i) $$ [$Hr] as %c4 %Hc4
        rw [Hc4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        wp_auto
        ihave ⟨Hstv, Htn, Hmclose⟩ := ml_mainOwnAt_state' r γ rc i s1 stLeader $$ Hm
        rw [show (Follower : val) = #stFollower from rfl]
        wp_apply (wp_setState r γ rc i stLeader stFollower s1 tid) $$ [$Hr $Hstv $Htok Htn] as ⟨Hstv, -, Htok, Htn⟩
        · isplitr; · unfold ldrArg; ileft; ipureintro; left; rfl
          isplitr; · iapply ml_obsArg_follower γ i s1
          iapply tnIn_of $$ Htn
        ihave Htn := tnOut_ne rc.hk i stFollower (by decide) $$ Htn
        ihave Hm := Hmclose $$ %stFollower Hstv %(by decide) Htn
        wp_for_post
        iframe
        ileft
        iexists s1, stFollower, lc, γlc, true
        iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inl (by decide), fun _ => by decide⟩
        iexists s1.log; iframe; ipureintro; intro h; exact absurd h (by decide)
      · wp_for_post
        iframe
        ileft
        iexists s1, stLeader, lc, γlc, false
        iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (hs1t.trans Hterm), by simp⟩
        iexists s1.log; iframe; ipureintro; intro _; exact ⟨rfl, by rw [hs1l]; exact Hlen⟩
    -- verifyCh
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause vch γv (verifyP γ rc i vch)
      iframe; iframe #
      inext
      iintro %v Hv
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
      unfold verifyP
      icases Hv with (Hnew | Hvoted)
      · -- a fresh future: register it (verifyLeader)
        iunfold verifyNew at Hnew
        icases Hnew with ⟨%sc, #Hsc, Hnc, Hqs, Hvotes, Hvl, Hresp⟩
        wp_auto
        wp_apply (wp_verifyLeader r γ rc i s' v) $$ [$Hr $Hm Hl Hnc Hqs Hvotes Hvl Hresp] as ⟨Hm, Hl⟩
        · rw [Hterm]; iframe
          isplitl [Hnc Hqs Hvotes Hvl Hresp]
          · unfold verifyNew; iexists sc; iframe; iframe #
          iexists n0v; iframe #; ipureintro; exact Hlen
        wp_for_post
        iframe
        ileft
        iexists s', stLeader, lc, γlc, false; iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
        iexists s'.log; rw [Hterm]; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
      · -- a voted future
        iunfold verifyVoted at Hvoted
        icases Hvoted with ⟨%T', %sv, %Lr, %n, %q, #HvR, Hback, #Hqs, Hvotes, Hq⟩
        iunfold verifyReg at HvR
        icases HvR with ⟨%q', #Hvreg, #Hqs', #HLpre, #Hrw, ⟨%n0r, #Hn0r, %Hn0rL⟩, %Hq', #Hlock⟩
        icombine Hqs Hqs' gives %Hqq
        subst Hqq
        wp_auto
        wp_if_destruct
        · exfalso; obtain ⟨-, h2, -⟩ := Hq'; simp at h2
        wp_if_destruct
        · -- a voter answered `false`: step down, answer `ErrNotLeader`
          ihave ⟨Hstv, Htn, Hmclose⟩ := ml_mainOwnAt_state' r γ rc i s' stLeader $$ Hm
          rw [show (Follower : val) = #stFollower from rfl]
          wp_apply (wp_setState r γ rc i stLeader stFollower s' tid) $$ [$Hr $Hstv $Htok Htn]
            as ⟨Hstv, -, Htok, Htn⟩
          · isplitr; · unfold ldrArg; ileft; ipureintro; left; rfl
            isplitr; · iapply ml_obsArg_follower γ i s'
            iapply tnIn_of $$ Htn
          ihave Htn := tnOut_ne rc.hk i stFollower (by decide) $$ Htn
          ihave Hm := Hmclose $$ %stFollower Hstv %(by decide) Htn
          imod leader_retire r γ rc i s' stFollower s.term s'.log v T' sv
            $$ [Hm Hl Hback Hvreg] with ⟨%nt, %NM, Hnt, Hntm, Hclose, Hst⟩
          · iframe; iframe #
          wp_auto
          wp_apply (wp_mapDelete nt NM v) $$ [$Hntm] as Hntm
          ihave ⟨Hm, Hl⟩ := Hclose $$ Hntm Hnt
          ipersist v
          icases leaderOwnM_repl r γ rc i s.term _ _ $$ Hl with ⟨%rs, %rmap, Hrs, Hrsm, #Hshared, %Hcov,
            Hlclose⟩
          wp_auto
          wp_func_lits
          wp_bind (App (App (Val (map.forRange _ _)) _) _)
          iapply (wp_map_for_range (fun _ _ => iprop(∃ rp : Loc, repl_ptr ↦ rp))) $$ Hrsm
          iintro %keys %hkeys
          isplitl [repl]
          · iexists _; iframe
          isplitl []
          · imodintro
            iintro %_j %key %u ⟨%hk1, %hk2⟩ ⟨%rp, Hrp⟩
            ihave #Hsh := BigSepM.bigSepM_lookup hk2 $$ Hshared
            wp_auto
            wp_apply (wp_cleanNotify r γ rc i s.term key u v) $$ [$Hsh]
            unfold forMapPostcondition
            iright; ileft
            isplit
            · ipureintro; rfl
            · iexists _; iframe
          iintro ⟨%rp, Hrp⟩ Hrsm
          ihave Hl := Hlclose $$ Hrs Hrsm
          wp_auto
          ihave ⟨%Q, HQ⟩ : (∃ Q : GoInterface → IProp GF,
              (deferResp (v.[verifyFuture, go!"deferError"]) Q ∗ Q eNL) ∨
                deferDone (v.[verifyFuture, go!"deferError"])) $$ [Hst]
          · icases Hst with (⟨%sc, -, -, -, Hresp⟩ | Hd)
            · iexists (verifyQ γ rc i sc); ileft; iframe; unfold verifyQ; ileft; ipureintro
              exact HeNLne
            · iexists (fun _ => iprop(True)); iright; iexact Hd
          wp_apply (_root_.Perennial.github_com.hashicorp.raft.deferError.respond.wp_proofQ (v.[verifyFuture, go!"deferError"]) Q eNL) $$ [$HQ] as -
          wp_for_post
          iframe
          ileft
          iexists s', stFollower, lc, γlc, false; iframe; iframe #
          isplitr; · ipureintro; exact ⟨Or.inl (by decide), by simp⟩
          iexists s'.log; iframe; ipureintro; intro h; exact absurd h (by decide)
        · -- a quorum: hand the future to the FSM goroutine
          icases Hq with (%Hlt | ⟨%Q, %HQ, #HQs⟩)
          · exfalso
            obtain ⟨-, -, -, hq63⟩ := Hq'
            apply Hif
            word
          imod leader_retire r γ rc i s' stLeader s.term s'.log v T' sv
            $$ [Hm Hl Hback Hvreg] with ⟨%nt, %NM, Hnt, Hntm, Hclose, Hst⟩
          · iframe; iframe #
          wp_auto
          wp_apply (wp_mapDelete nt NM v) $$ [$Hntm] as Hntm
          ihave ⟨Hm, Hl⟩ := Hclose $$ Hntm Hnt
          ipersist v
          icases leaderOwnM_repl r γ rc i s.term _ _ $$ Hl with ⟨%rs, %rmap, Hrs, Hrsm, #Hshared, %Hcov,
            Hlclose⟩
          wp_auto
          wp_func_lits
          wp_bind (App (App (Val (map.forRange _ _)) _) _)
          iapply (wp_map_for_range (fun _ _ => iprop(∃ rp : Loc, repl_ptr ↦ rp))) $$ Hrsm
          iintro %keys %hkeys
          isplitl [repl]
          · iexists _; iframe
          isplitl []
          · imodintro
            iintro %_j %key %u ⟨%hk1, %hk2⟩ ⟨%rp, Hrp⟩
            ihave #Hsh := BigSepM.bigSepM_lookup hk2 $$ Hshared
            wp_auto
            wp_apply (wp_cleanNotify r γ rc i s.term key u v) $$ [$Hsh]
            unfold forMapPostcondition
            iright; ileft
            isplit
            · ipureintro; rfl
            · iexists _; iframe
          iintro ⟨%rp, Hrp⟩ Hrsm
          ihave Hl := Hlclose $$ Hrs Hrsm
          ihave ⟨Hl, #Hldr, %n0, #Hlen0, %Hn0⟩ := leaderOwnM_facts r γ rc i s.term _ _ $$ Hl
          obtain ⟨hqQ, hnd, hQv⟩ := HQ
          iapply wp_ncmod _ _ rfl (leader_verify_send r γ rc i s' v)
          isplitl [Hm Hst]
          · iframe #; iframe Hm
            icases Hst with (⟨%sc, #Hsc, #Hsv, %Hscv, Hresp⟩ | Hd)
            · ileft
              obtain ⟨h1, h2⟩ := Hscv
              subst h2
              iexists sc, sv, Lr, Q, n0r
              rw [Hterm]
              iframe; iframe #
              ipureintro
              exact ⟨h1, Hq'.1, Hn0rL, ⟨hnd, hQv, by have := Hq'.2.2.1; omega⟩⟩
            · iright; iexact Hd
          iintro ⟨%sent, Hp, HP, Hk⟩
          wp_auto_lc 3
          wp_apply_core chan.wp_select_blocking
          iapply BigAndL.bigAndL_cons.2
          isplit
          · dsimp only [chan.blockingClausePre]
            iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, fsmCh,
              rc.names.fsmCh.chanName, (interface.mkOk (go.GoType.PointerType verifyFuture.ty) #v)
            isplitr
            · ipureintro
              exact ⟨rfl, rfl⟩
            ihave #Hch : isChan fsmCh rc.names.fsmCh.chanName GoInterface $$ [HfsmSpsc]
            · unfold isSpsc; icases HfsmSpsc with ⟨$, -⟩
            iframe Hch
            iapply spsc_send_au $$ HfsmSpsc [$Hlc1 $Hlc2 $Hlc3] [$Hp $HP]
            inext
            iintro Hp
            ihave Hm := Hk $$ Hp
            wp_auto
            wp_for_post
            iframe
            ileft
            iexists s', stLeader, lc, γlc, false; iframe; iframe #
            isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
            iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
          iapply BigAndL.bigAndL_cons.2
          isplit
          · iapply dead_recv_clause shCh γsh
            iframe; iframe #
          iapply BigAndL.bigAndL_nil.2
          itrivial
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply dead_recv_clause urCh γur
      iframe; iframe #
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause csCh γcs (cfgReqP γ rc i)
      iframe; iframe #
      inext
      iintro %f Hf
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
      unfold cfgReqP
      icases Hf with ⟨%x, %mx, %hx, #Hbx, ⟨%cf0, Hcf⟩, Hde⟩
      wp_auto
      wp_apply (wp_getLeadershipTransferInProgress r γ rc i) $$ [$Hr] as %b -
      wp_if_destruct
      · iapply wp_ncmod _ _ rfl (mainOwnAt_cfgReq r γ rc i s' stLeader mx x hx)
        isplitl [Hm]; · iframe; iframe #
        iintro ⟨%ccfg, %cfg, %cidx, %li, %ss, Hcfgs, #Hccv, #Hlat, #Hsnap, #Hdx, #Hax, #Hcx, Hm⟩
        ihave #Hccv' := Hccv
        iunfold cfgVal at Hccv'
        icases Hccv' with ⟨#Hss, %Hssok⟩
        iunfold cfgOpt at Hlat
        icases Hlat with ⟨%ss2, #Hss2, -⟩
        wp_apply (configurations.Clone.wp_proof wp_Clone _ ccfg cfg cidx li ss ss2 DFrac.discard
          DFrac.discard) $$ [$Hcfgs $Hss $Hss2] as %cf ⟨Hcfgs, -, -, Hcs, %Hci⟩
        ihave Hm := Hm $$ Hcfgs
        imod ownSlice_persist $$ Hcs with #Hcs
        wp_apply (wp_respond (f.[configurationsFuture, go!"deferError"]) (cfgReqQ γ rc i f x) interface.nil)
          $$ [Hde Hcf] as -
        · ileft; iframe
          unfold cfgReqQ
          ileft
          isplitr; · ipureintro; rfl
          iexists cf
          iframe
          iframe Hdx Hax Hcx
          iexists ss
          unfold cfgVal
          iframe Hcs
          isplitr; · ipureintro; exact Hssok
          rw [Hci]; iexact Hsnap
        wp_for_post
        iframe
        ileft
        iexists s', stLeader, lc, γlc, false; iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
        iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
      · -- a transfer is in progress
        wp_apply (wp_respond (f.[configurationsFuture, go!"deferError"]) (cfgReqQ γ rc i f x) eTP) $$ [Hde Hcf] as -
        · ileft; iframe
          unfold cfgReqQ
          iright
          iframe HeTP
          iexists cf0; iframe
        wp_for_post
        iframe
        ileft
        iexists s', stLeader, lc, γlc, false; iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
        iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
    iapply BigAndL.bigAndL_cons.2
    isplit
    · icases Hcch with (⟨%Hnil, -⟩ | ⟨HmSt, ⟨%γcch, #HcchBag⟩, Hstab⟩)
      · iright; iapply chan.nilClausePre_recv Loc _ _ Hnil
      · ileft
        iapply bag_recv_clause cch γcch (ccfP γ)
        iframe; iframe #
        inext
        iintro %f Hf
        ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
        wp_auto
        wp_apply (wp_getLeadershipTransferInProgress r γ rc i) $$ [$Hr] as %b -
        wp_if_destruct
        · -- a configuration change: appendConfigurationEntry
          ihave #Hled' : rc.hk.elect.led i s'.term $$ []
          · rw [Hterm]; iexact Hled
          wp_apply (wp_appendConfigurationEntry r γ rc i s' f tid) $$ [$Hr $HmSt Hl $Hf $Hstab $Htok $Hled']
            as ⟨%s2, Hm, %Hs2, Hl, Htok⟩
          · rw [Hterm]; iexact Hl
          wp_for_post
          iframe
          ileft
          iexists s2, stLeader, lc, γlc, false
          iframe; iframe #
          isplitr; · ipureintro; exact ⟨Or.inr (Hs2.1.trans Hterm), by simp⟩
          iexists s2.log; rw [← Hterm]; iframe; ipureintro; intro _; exact ⟨rfl, by omega⟩
        · -- a transfer is in progress
          ihave Hm := mainOwnAtSt_mainOwnAt r γ rc i s' $$ HmSt
          unfold ccfP
          icases Hf with ⟨%rq, %lv, %t, %v', Hreq, %Hrq, Hlog, Hresp, Hdisp, Hde⟩
          wp_apply (wp_respond ((f.[configurationChangeFuture, go!"logFuture"]).[logFuture, go!"deferError"]) cfgChangeQ eTP) $$ [Hde] as -
          · ileft; iframe; unfold cfgChangeQ; iright; ileft; iexists _; iexact HeTP
          wp_for_post
          iframe
          ileft
          iexists s', stLeader, lc, γlc, false; iframe; iframe #
          isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
          iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply dead_recv_clause bsCh γbs
      iframe; iframe #
    -- applyCh
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause applyCh γap (applyP γ rc i)
      iframe; iframe #
      inext
      iintro %v Hv
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
      wp_auto
      wp_apply (wp_getLeadershipTransferInProgress r γ rc i) $$ [$Hr] as %b -
      wp_if_destruct
      · wp_bind (App (Val (GoInstruction (CompositeLiteral
          (go.GoType.SliceType (go.GoType.PointerType logFuture.ty))))) (Val (LiteralValueV _)))
        iapply wp_slice_literal (V := Loc) (t := go.GoType.PointerType logFuture.ty) [v]
        wp_auto
        isplitl []; · ipureintro; rfl
        iintro %rsl ⟨Hrsl, Hrcap⟩
        wp_auto
        wp_join iprop(∃ (sl : GoSlice) (fs1 : List Loc),
            ready_ptr ↦ sl ∗ sl ↦* fs1 ∗ ownSliceCap Loc sl (DFrac.own 1) ∗ ⌜fs1 ≠ [] ∧ fs1.length ≤ 65⌝ ∗
            ([∗list] f ∈ fs1, applyP γ rc i f))
          at next with [ready Hrsl Hrcap Hv i]
          as ⟨%sl, %fs1, ready, Hsl, Hslc, %Hfs1, Hfs1⟩
        · ihave HI3 : (∃ (j : Nat) (sl : GoSlice) (fs1 : List Loc),
              "i" ∷ i_ptr ↦ W64 j ∗ "ready" ∷ ready_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* fs1 ∗
              "Hslc" ∷ ownSliceCap Loc sl (DFrac.own 1) ∗ "%Hfs1" ∷ ⌜fs1 ≠ [] ∧ j ≤ 64 ∧ fs1.length = j + 1⌝ ∗
              "Hfs1" ∷ ([∗list] f ∈ fs1, applyP γ rc i f) : IProp GF) $$ [i ready Hrsl Hrcap Hv]
          · iexists 0, _, [v]; iframe
            ipureintro; exact ⟨by simp, by omega, by simp⟩
          wp_for HI3
          wp_apply (wp_config r γ rc i) $$ [$Hr] as %c2 %Hc2
          wp_if_destruct
          · obtain ⟨Hfs1ne, Hj, Hjl⟩ := Hfs1
            have hP := of_decide_eq_true (go.intoVal_inj Hif)
            have hmax : uint.nat c2.MaxAppendEntries' ≤ 64 := Hc2.2.2.2.2.2.2.2.2.1
            wp_apply_core chan.wp_select_nonblocking
            isplit
            · iapply BigAndL.bigAndL_cons.2
              isplit
              · simp only [chan.nonblockingClausePre]
                iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, applyCh, γap
                isplitr; · ipureintro; rfl
                isplitr; · iapply is_bag_is_chan γap applyCh _ $$ HapplyBag
                iapply bag_nb_recv_au γap applyCh (applyP γ rc i) _ $$ HapplyBag
                iintro %f Hf
                wp_auto
                wp_bind (App (Val (GoInstruction (CompositeLiteral
                  (go.GoType.SliceType (go.GoType.PointerType logFuture.ty))))) (Val (LiteralValueV _)))
                iapply wp_slice_literal (V := Loc) (t := go.GoType.PointerType logFuture.ty) [f]
                wp_auto
                isplitl []; · ipureintro; rfl
                iintro %fsl ⟨Hfsl, -⟩
                wp_auto
                wp_apply (wp_slice_append (V := Loc)) $$ [$Hsl $Hslc $Hfsl] as %sl2 ⟨Hsl, Hslc, -⟩
                wp_for_post
                iframe
                iexists (j + 1), sl2, fs1 ++ [f]
                rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
                iframe
                ipureintro; refine ⟨by simp, ?_, by simp [Hjl]⟩; word
              · iapply BigAndL.bigAndL_nil.2; itrivial
            · wp_auto
              wp_for_post
              isplitr; · ipureintro; rfl
              iexists sl, fs1; iframe; ipureintro; exact ⟨Hfs1ne, by omega⟩
          · have hnP : ¬ (sint.Z (W64 (j : Int)) < sint.Z c2.MaxAppendEntries') := by
              intro h; apply Hif; rw [decide_eq_true h]
            simp only [decide_eq_false hnP, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
            isplitr; · ipureintro; trivial
            iexists sl, fs1; iframe; ipureintro; exact ⟨Hfs1.1, by have := Hfs1.2.1; have := Hfs1.2.2; omega⟩
        wp_apply (wp_dispatchLogs r γ rc i s' sl (DFrac.own 1) fs1)
          $$ [$Hr $Hm $Hsl Hl Hfs1] as ⟨%s2, Hm, %Hs2, Hl, -⟩
        · rw [Hterm]; iframe
          isplitr; · ipureintro; exact Hfs1
          iapply (BigSepL.bigSepL_mono (fun {k x} _ => ?_)) $$ Hfs1
          unfold dispP; iintro H; ileft; iexact H
        wp_for_post
        iframe
        ileft
        iexists s2, stLeader, lc, γlc, false
        iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hs2.1.trans Hterm), by simp⟩
        iexists s2.log; rw [← Hterm]; iframe; ipureintro; intro _; exact ⟨rfl, by omega⟩
      · -- a transfer is in progress
        ihave ⟨%Q, HQ⟩ : (∃ Q : GoInterface → IProp GF,
            (deferResp (v.[logFuture, go!"deferError"]) Q ∗ Q eTP) ∨
              deferDone (v.[logFuture, go!"deferError"])) $$ [Hv]
        · unfold applyP
          icases Hv with (⟨%d, %n, %lv, %t, -, -, -, -, -, -, Hde, Htok⟩ |
            ⟨%lv, %t, %sc, -, -, -, -, -, -, -, Hde⟩)
          · iexists (futQ γ rc v d n); ileft; iframe; unfold futQ; ileft; iframe; iright; iexact HeTP
          · iexists (barrierQ γ rc i sc); ileft; iframe; unfold barrierQ; ileft; ipureintro
            exact HeTPne
        wp_apply (wp_respond (v.[logFuture, go!"deferError"]) Q eTP) $$ [$HQ] as -
        wp_for_post
        iframe
        ileft
        iexists s', stLeader, lc, γlc, false; iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
        iexists s'.log; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
    -- lease
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply bag_recv_clause lc γlc (fun _ => iprop(True))
      iframe; iframe #
      inext
      iintro %v Hv
      ihave Hm := cch_mainOwnAt r γ rc i s' cch _ _ $$ Hcch
      ihave Hl := leaderOwnMat_M r γ rc i s.term _ _ _ _ $$ Hl
      wp_auto
      wp_apply (wp_checkLeaderLease r γ rc i s' tid) $$ [$Hr $Hm $Htok Hl]
        as %md ⟨%st2, Hm, %Hst2, Hl, Htok⟩
      · rw [Hterm]; iexact Hl
      wp_apply (wp_config r γ rc i) $$ [$Hr] as %c3 %Hc3
      wp_if_destruct
      · try simp only [minCheckInterval]
        try wp_auto
        ihave #HtimeI : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
        · iPkgInit
        wp_apply (time.After.spec_pkgInit wp_After _) $$ [$HtimeI] as %lc2 %γlc2 #Hlease2
        wp_for_post
        iframe
        ileft
        iexists s', st2, lc2, γlc2, false
        iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
        iexists s'.log; rw [← Hterm]; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
      · ihave #HtimeI : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
        · iPkgInit
        wp_apply (time.After.spec_pkgInit wp_After _) $$ [$HtimeI] as %lc2 %γlc2 #Hlease2
        wp_for_post
        iframe
        ileft
        iexists s', st2, lc2, γlc2, false
        iframe; iframe #
        isplitr; · ipureintro; exact ⟨Or.inr (Hterm), by simp⟩
        iexists s'.log; rw [← Hterm]; iframe; ipureintro; intro _; exact ⟨rfl, Hlen⟩
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply dead_recv_clause lnCh γln
      iframe; iframe #
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply dead_recv_clause fnCh γfn
      iframe; iframe #
    iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      iapply dead_recv_clause shCh γsh
      iframe; iframe #
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · have hne : st ≠ W32 2 := by intro h; apply Hif; simp [h]
    rw [decide_eq_false hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold deferOk
    icases Hdefer with ⟨%f, Hdf, Hwpf⟩
    wp_auto
    wp_bind (App (Val #f) (Val #()))
    iapply wp_wand $$ Hwpf
    iintro %v %hv
    subst hv
    wp_auto
    iapply HΦ
    icases Hl with ⟨%L, Hl, -⟩
    iframe Hl Htok
    iapply mainOwnAt_mainOwn r γ rc i s' st hne $$ [$Hcf $Hm]

end proof

end Perennial

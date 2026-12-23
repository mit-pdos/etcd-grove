/-
(hraft_robust R4a: over the crash views.) Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__runCandidate.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).runCandidate`: a pre-election, then an election of term `s.term + 1`,
counting distinct granted votes (`voteTally`) up to a quorum (`becomeLeader_upd` before
`setState(Leader)`), or stepping down on a newer term (`setTerm_upd`), or timing out.
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.Raft__runCandidate
public import Hraft.Proof.github_com.hashicorp.raft.main.Respond
public import Hraft.Spec.github_com.hashicorp.raft.Raft__electSelf
public import Hraft.Spec.github_com.hashicorp.raft.Raft__preElectSelf
public import Hraft.Spec.github_com.hashicorp.raft.Raft__quorumSize
public import Hraft.Spec.github_com.hashicorp.raft.Raft__processRPC
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setCurrentTerm
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getState
public import Hraft.Spec.github_com.hashicorp.raft.raftState__getCurrentTerm
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setLeader
public import Hraft.Spec.github_com.hashicorp.raft.Raft__setState
public import Hraft.Spec.github_com.hashicorp.raft.Raft__config
public import Hraft.Spec.github_com.hashicorp.raft.randomTimeout
public import Hraft.Spec.github_com.hashicorp.raft.deferError__respond
public import Hraft.Proof.github_com.hashicorp.raft.main.CfgReq
public import Hraft.Proof.github_com.hashicorp.raft.handlers.Elect
public import Hraft.Proof.github_com.hashicorp.raft.DurHelpers
public import Hraft.Proof.github_com.hashicorp.raft.handlers.Base

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -9% of this module's CPU (2026-12-22; notes/STATUS.md, "Build performance (2026-12-22)").
set_option abstractBullets 20

set_option linter.deprecated false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft

open proto gprot

theorem nodup_len_le {α} [DecidableEq α] : ∀ {G L : List α}, G.Nodup → (∀ x ∈ G, x ∈ L) →
    G.length ≤ L.length
  | [], _, _, _ => Nat.zero_le _
  | x :: G, L, h1, h2 => by
    have hx : x ∈ L := h2 x (List.mem_cons_self ..)
    have hnd := List.nodup_cons.1 h1
    have ih := nodup_len_le (L := L.erase x) hnd.2 (fun y hy => by
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).2 (h2 y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hx] at ih
    have : 0 < L.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- The candidate loop's election state while still `Candidate` (entered at protocol state `s0`):
the pre-election (no vote channel, term unchanged, no vote counted, the votes' quorum `Lq`'s the
entry log's, the pre-vote channel, of the entry log's voters, and (#68 H2 R3) the distinct granted
pre-votes `G` counted in `pg`, `pvTally`) or the
election of `s.term` (no pre-vote channel, the vote channel, the distinct granted votes `G`
counted in `g`, (review T1-4) the election log `L` as a persistent fact (`llogPre`; the vote
channel's configuration is `L`'s, fixed at `electSelf`) with its recorded `candIs`, and either the
current log is `L`, with the term's publication bound (stage 2: `electTerm_upd`'s `pubOwn`, for the
leader state) and (stage 4, tier-2 2) both halves of the commitment's configuration at `0`
(`electTerm_upd`'s, for `becomeLeader_upd`), or (stage 2: a transfer candidate stored entries of the
term's leader) another leader of the term, so the election cannot be won (`leader_votes_agree`
over `L`)); (stage 4) the granted voters are of `L`'s configuration, and `L` is `Lq`, the log whose
configuration `votesNeeded` was last computed from (`quorumSize`; at the loop's start `s0.log`, after
the pre-vote the log at `electSelf`: fork fix 02f88d5, finding candidate-stale-quorum). -/
def candPhase (γ : GNames) (hk : RaftHooks GF) (i : SID) (s0 s : SState) (vch pch : Loc) (g pg : w64) (Lq : RLog)
    (F b : Bool) (o : Option (Nat × Nat × Nat × Nat)) : IProp GF :=
  iprop(⌜F = true → o = none⌝ ∗ ((⌜vch = chan.nil ∧ s.term = s0.term ∧ g = W64 0 ∧ Lq = s0.log⌝ ∗
      ∃ (γp : GName) (γpc : ChanNames) (G : List SID) (e : Nat),
        isChanBag (V := Loc) γpc pch (pvP γ hk i (s0.term + 1) (cfgOfC γ.cv s0.log) γp e) ∗
        pvTally γ hk i (s0.term + 1) γp e G ∗ ⌜uint.nat pg = G.length ∧ ∀ j ∈ G, j ∈ cfgOfC γ.cv s0.log⌝ ∗
        ⌜(F = false ∧ o = some (e, s0.term + 1, s0.log.length, lastTerm s0.log)) ∨ (F = true ∧ b = true)⌝) ∨
    (⌜pch = chan.nil⌝ ∗ ∃ (γv : GName) (γc : ChanNames) (G : List SID) (L : RLog),
      isChanBag (V := Loc) γc vch (voteP γ hk i s.term (cfgOfC γ.cv L) γv) ∗ voteTally γ hk i s.term γv G ∗
      candIs γ i s.term L.length (lastTerm L) ∗ llogPre γ (lastTerm L) L ∗
      (voteIs γ i s.term i ∨ ⌜i ∉ cfgOfC γ.cv L⌝) ∗ hk.elect.ran i s.term ∗
      ((⌜L = s.log⌝ ∗ pubOwn γ i s.term 0 ∗ ccfgOwn γ i s.term 0 ∗ ccfgOwn γ i s.term 0) ∨
       (∃ ℓ : SID, ⌜ℓ ≠ i⌝ ∗ leaderIs γ s.term ℓ)) ∗
      ⌜uint.nat g = G.length ∧ G.length ≤ γ.srvs.length ∧ (∀ j ∈ G, j ∈ cfgOfC γ.cv L) ∧
        L = Lq⌝)))

/-- (#68 H2b, helper hr: O5) The election tokens' values across `processRPC` in the candidate loop: kept, or armed by
a TimeoutNow (the flag and the TimeoutNow token set, the epoch closed). -/
def candRel (F b : Bool) (o : Option (Nat × Nat × Nat × Nat)) (F' b' : Bool) (o' : Option (Nat × Nat × Nat × Nat)) :
    Prop :=
  (F' = true → o' = none) ∧ ((F' = F ∧ b' = b ∧ o' = o) ∨ (F' = true ∧ b' = true))

/-- (helper hr) The flag set comes with the epoch closed. -/
theorem candPhase_pure (γ : GNames) (hk : RaftHooks GF) (i : SID) (s0 s : SState) (vch pch : Loc) (g pg : w64)
    (Lq : RLog) (F b : Bool) (o : Option (Nat × Nat × Nat × Nat)) :
    candPhase (GF := GF) γ hk i s0 s vch pch g pg Lq F b o ⊢
      ⌜F = true → o = none⌝ ∗ candPhase γ hk i s0 s vch pch g pg Lq F b o := by
  unfold candPhase
  iintro ⟨%h, H⟩
  isplitr; · ipureintro; exact h
  isplitr; · ipureintro; exact h
  iexact H

theorem candPhase_keep (γ : GNames) (hk : RaftHooks GF) (i : SID) (s0 s s' : SState) (vch pch : Loc) (g pg : w64)
    (Lq : RLog) (F b : Bool) (o : Option (Nat × Nat × Nat × Nat)) (F' b' : Bool) (o' : Option (Nat × Nat × Nat × Nat))
    (h : s'.term = s.term ∧ s'.log = s.log) (hr : candRel F b o F' b' o') :
    candPhase (GF := GF) γ hk i s0 s vch pch g pg Lq F b o ⊢ candPhase γ hk i s0 s' vch pch g pg Lq F' b' o' := by
  unfold candPhase
  rw [h.1, h.2]
  iintro ⟨-, (⟨%Hp, %γp, %γpc, %G, %e, Hb, Ht, %HG, %Hx⟩ | H)⟩
  · isplitr; · ipureintro; exact hr.1
    ileft; isplitr; · ipureintro; exact Hp
    iexists γp, γpc, G, e; iframe Hb Ht; ipureintro
    refine ⟨HG, ?_⟩
    rcases hr.2 with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2⟩
    · exact Hx
    · exact Or.inr ⟨h1, h2⟩
  · isplitr; · ipureintro; exact hr.1
    iright; iexact H

/-- The term has another leader (a transfer candidate stored its entries): the election is dead. -/
theorem candPhase_dead (γ : GNames) (hk : RaftHooks GF) (i : SID) (s0 s s' : SState) (vch pch : Loc) (g pg : w64)
    (Lq : RLog) (F b : Bool) (o : Option (Nat × Nat × Nat × Nat)) (F' b' : Bool) (o' : Option (Nat × Nat × Nat × Nat))
    (h : s'.term = s.term) (ℓ : SID) (hℓ : ℓ ≠ i) (hr : candRel F b o F' b' o') :
    leaderIs (GF := GF) γ s.term ℓ ∗ candPhase γ hk i s0 s vch pch g pg Lq F b o ⊢
      candPhase γ hk i s0 s' vch pch g pg Lq F' b' o' := by
  unfold candPhase
  iintro ⟨#Hl, -, (⟨%Hp, %γp, %γpc, %G, %e, Hb, Ht, %HG, %Hx⟩ | ⟨%Hp, %γv, %γc, %G, %L, Hb, Ht, #Hc, #Hlp, #Hov, #Hran, -, %Hg⟩)⟩
  · isplitr; · ipureintro; exact hr.1
    ileft; isplitr; · ipureintro; rw [h]; exact Hp
    iexists γp, γpc, G, e; iframe Hb Ht; ipureintro
    refine ⟨HG, ?_⟩
    rcases hr.2 with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2⟩
    · exact Hx
    · exact Or.inr ⟨h1, h2⟩
  · isplitr; · ipureintro; exact hr.1
    iright
    isplitr; · ipureintro; exact Hp
    iexists γv, γc, G, L
    rw [h]
    iframe
    iframe #
    isplitr
    · iright
      first | (iexists ℓ; iframe Hl; ipureintro; exact hℓ) | (ipureintro; exact hℓ)
    ipureintro; exact Hg

/-- The stable store and the protocol state out of `mainOwnAt`, given back after a term store
(`setCurrentTerm`) as a follower or candidate, (review T1-1) to a term at least the current one
(`mainOwnAt`'s committed index is committed by a commit of a term `≤ s.term`, `cmtIdx`). -/
theorem mainOwnAt_term (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ ∃ (sst : StableAbs) (g : w64), stVS rc sst g ∗ srvV rc s ∗
      ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half st ∗
      (∀ (t : w64), ⌜st ≠ stLeader⌝ -∗ ⌜s.term ≤ uint.nat t⌝ -∗
        stVS rc (StableAbs.mk (sst.ints.insert (go!"CurrentTerm" : List w8) t) sst.bytes) g -∗
        srvV rc { s with term := uint.nat t } -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗
        ghostVar rc.dur.role (1 : Qp).half st -∗
        mainOwnAt r γ rc i { s with term := uint.nat t } st) := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, Hs, Hpw, ⟨%g, HS, %Hg⟩, %Hvm, Hll, Hst, Hl, H⟩
  iexists sst, g
  iframe HS Hs Hpw Hst
  iintro %t %hst %hle HS Hs Hpw Hst
  iexists a, _, cfg, ccfg, cidx, li, lch, γl, bs, c
  icases H with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, Hcm, H13⟩
  ihave Hcm := cmtIdx_mono γ s.term (uint.nat t) s.log s.log (uint.nat cidx) hle rfl $$ Hcm
  isplitl [Hs]
  · iexact Hs
  isplitl [Hpw]
  · iexact Hpw
  isplitl [HS]
  · iexists g; iframe HS; ipureintro; exact Hg
  isplitr
  · ipureintro
    exact voteMatches_term sst s t (uint.nat t) Hvm hle
  iframe
  ileft; ipureintro; exact hst

include sem package_sem in
theorem obsArg_follower' {hk : RaftHooks GF} (γ : GNames) (i : SID) (s : SState) :
    ⊢ obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #(W32 0)) :=
  obsArg_follower γ i s

/-- The protocol state and the `state` ghost half out of `mainOwnAt`, given back with any state
(`Leader` with a `leaderIs` witness, the term's publication bound `0` and, stage 4, the main
goroutine's half of the commitment's configuration at the latest configuration and the election
log's length `len0Is`, which covers the commit index and the latest configuration's index). -/
theorem mainOwnAt_lead (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ srvV rc s ∗ ghostVar rc.dur.role (1 : Qp).half st ∗
      mslot rc.hk i st ∗
      (∀ st' : w32, srvV rc s -∗ ghostVar rc.dur.role (1 : Qp).half st' -∗
        (⌜st' ≠ stLeader⌝ ∨ leaderIs γ s.term i ∗ pubHalf γ i s.term 0 ∗
          ccfgOwn γ i s.term (lastCfgIdx s.log) ∗ len0Is γ s.term s.log.length ∗
          ⌜s.cidx ≤ s.log.length⌝) -∗ mslot rc.hk i st' -∗ mainOwnAt r γ rc i s st') := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, Hs, H2, H3, H4, H5, Hst, -, H⟩
  icases H with ⟨H6, H7, H8, %Ha, H10, H11, H12, H13, H14, H15, H16, %Hcc, H17⟩
  iframe Hs Hst H6
  iintro %st' Hs Hst Hl H6
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe
  isplitl [Hl]
  · icases Hl with (%Hl | ⟨Hl, Hp, Hcc0, #Hn0, %Hci⟩)
    · ileft; ipureintro; exact Hl
    · iright
      iframe Hl Hcc0
      isplitl [Hp]
      · iexists 0; iframe; ipureintro; omega
      iexists s.log.length
      iframe Hn0
      isplitr; · ileft; ipureintro; exact Hci
      ileft; ipureintro; right
      rw [Hcc.1]; exact (lastCfgIdx_spec s.log).1
  isplitr; · ipureintro; exact Ha
  ipureintro; exact Hcc

theorem voteTally_facts (γ : GNames) (hk : RaftHooks GF) (i : SID) (T : Nat) (γv : GName) (G : List SID) :
    voteTally (GF := GF) γ hk i T γv G ⊢ voteTally γ hk i T γv G ∗ ⌜G.Nodup ∧ ∀ j ∈ G, j ∈ γ.srvs⌝ := by
  unfold voteTally
  iintro ⟨H, %h⟩
  iframe H
  ipureintro; exact ⟨h, h⟩

include sem package_sem in
theorem obsArg_leader' {hk : RaftHooks GF} (γ : GNames) (i : SID) (s : SState) :
    obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #(W32 2)) ⊣⊢
      leaderIs γ s.term i ∗ voteQuorum γ hk i s.term ∗ (voteIs γ i s.term i ∨ ∃ (L : RLog) (G : List SID), ⌜i ∉ cfgOfC γ.cv L ∧ isQuorumOf (cfgOfC γ.cv L) G⌝ ∗ llogPre γ (lastTerm L) L) ∗
        hk.elect.ran i s.term :=
  obsArg_leader γ i s

/-- The protocol state out of `mainOwnAt` (and back). -/
theorem mainOwnAt_srv (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ srvV rc s ∗ (srvV rc s -∗ mainOwnAt r γ rc i s st) := by
  unfold mainOwnAt
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, Hs, H⟩
  iframe Hs
  iintro Hs
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe

/-- (#68 H2b, helper hk: X1) `mainOwnAt_srv` of `mainOwnAtG`. -/
theorem mainOwnAtG_srv (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (P : IProp GF) :
    mainOwnAtG r γ rc i s st P ⊢ srvV rc s ∗ (srvV rc s -∗ mainOwnAtG r γ rc i s st P) := by
  unfold mainOwnAtG
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, Hs, H⟩
  iframe Hs
  iintro Hs
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe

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

theorem github_com.hashicorp.raft.Raft.runCandidate.wp_proof
    (wp_getState : github_com.hashicorp.raft.raftState.getState.spec (GF := GF) (hG := hG))
    (wp_getCurrentTerm : github_com.hashicorp.raft.raftState.getCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_preElectSelf : github_com.hashicorp.raft.Raft.preElectSelf.spec (GF := GF) (hG := hG))
    (wp_electSelf : github_com.hashicorp.raft.Raft.electSelf.spec (GF := GF) (hG := hG))
    (wp_BoolLoad : sync.atomic.Bool.Load.spec (GF := GF) (hG := hG))
    (wp_BoolStore : sync.atomic.Bool.Store.spec (GF := GF) (hG := hG))
    (wp_config : github_com.hashicorp.raft.Raft.config.spec (GF := GF) (hG := hG))
    (wp_randomTimeout : github_com.hashicorp.raft.randomTimeout.spec (GF := GF) (hG := hG))
    (wp_quorumSize : github_com.hashicorp.raft.Raft.quorumSize.spec (GF := GF) (hG := hG))
    (wp_processRPC : github_com.hashicorp.raft.Raft.processRPC.spec (GF := GF) (hG := hG))
    (wp_setState : github_com.hashicorp.raft.Raft.setState.spec (GF := GF) (hG := hG))
    (wp_setCurrentTerm : github_com.hashicorp.raft.Raft.setCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_setLeader : github_com.hashicorp.raft.Raft.setLeader.spec (GF := GF) (hG := hG))
    (wp_respond : github_com.hashicorp.raft.deferError.respond.spec (GF := GF) (hG := hG))
    (wp_Clone : github_com.hashicorp.raft.Configuration.Clone.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.runCandidate.spec (GF := GF) (hG := hG) :=
  fun r γ rc i s0 tid F => by
  wp_start as ⟨#Hr, Hm, Htok⟩
  -- (#68 H2b, helper hk: X1, design G) the TimeoutNow token, `true` if the transfer flag is set
  icases mainOwnC_cand r γ rc i s0 stCandidate F $$ Hm with ⟨HF, %btn, %opv, Hm, %HFb⟩
  ihave ⟨#HInv, #Hvi⟩ := isRaft_proto r γ rc i $$ Hr
  ihave #Htc := isRaft_termCell r γ rc i $$ Hr
  ihave #Hdur := isRaft_durInv r γ rc i $$ Hr
  ihave #Hsc := isRaft_stateCell r γ rc i $$ Hr
  ihave #Hcft := isRaft_cftCell r γ rc i $$ Hr
  ihave #Himm := isRaft_imm r γ rc i $$ Hr
  unfold raftImm
  icases Himm with ⟨-, #HlocalID, #HlocalAddr, #Hpvd, -⟩
  generalize hpvd : rc.pvd = pvd at *
  wp_apply wp_with_defer as %defer Hdefer
  icases mainOwnAtG_srv r γ rc i s0 stCandidate _ $$ Hm with ⟨Hsrv, Hm⟩
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave H2 := srvOwn_facts_R γ rc i gd_top s0 $$ [$HInv $Hdur $Hsrv]
  imod H2 $$ Hnc with ⟨Hnc, Hsrv, -, %Hsf0⟩
  -- (#68 H2b, helper ev) the pre-election's log is known to the leader logs (`pvQuorum`'s `llogPre`)
  ihave H3 := llogPre_srv_R γ rc i gd_top s0 $$ [$HInv $Hdur $Hsrv]
  imod H3 $$ Hnc with ⟨Hnc, Hsrv, #Hlp0⟩
  iframe Hnc
  imodintro
  have hs0 : s0.term < 2 ^ 62 := Hsf0.2.2.2.2.2.1
  wp_apply (wp_getCurrentTerm.1 r γ rc i s0) $$ [Hsrv] with Hsrv
  · iframe; iframe #
  ihave Hm := Hm $$ Hsrv
  -- a candidate from a leadership transfer (stage 2), or one with pre-vote off (#68 H2 R7), skips
  -- the pre-vote: the condition's value is some `b`, either branch proved
  ipersist r
  -- (#68 H2 R3) and the condition false: pre-vote disabled, or the transfer flag, (helper hk: X1) read with its
  -- mirror: set, the TimeoutNow token is `true`
  wp_join (Q := fun v => iprop(∃ b : Bool, ⌜v = #b⌝ ∗ ⌜b = true → pvd = false ∧ F = false⌝ ∗
      ⌜b = true ∨ pvd = true ∨ btn = true⌝ ∗ cftH rc F : IProp GF))
    at (If _ _ (Val #false)) with [HF] as ⟨%b, %Hv, %Hbp, %Hwhy0, HF⟩
  · cases pvd
    · wp_auto
      wp_apply (wp_cft_LoadM wp_BoolLoad r rc F) $$ [$Hcft $HF] as HF
      try wp_auto
      iexists _; iframe HF; isplitr; · ipureintro; rfl
      isplitr; · ipureintro; intro h; exact ⟨rfl, by cases F <;> simp_all⟩
      ipureintro
      cases F
      · left; rfl
      · right; right; exact (HFb rfl).1
    · wp_auto
      iexists _; iframe HF; isplitr; · ipureintro; rfl
      isplitr; · ipureintro; intro h; cases h
      ipureintro; right; left; rfl
  subst Hv
  try wp_auto
  rw [show b = decide (b = true) by cases b <;> rfl]
  ihave %hcv := isRaft_cv r γ rc i $$ Hr
  -- (#68 H2b, helper hr: O5, P5) the election tokens' values (`bv`, `ov`) kept with the phase: a pre-election's epoch live,
  -- or (an election) closed
  wp_join iprop(∃ (s1 : SState) (vch1 pch1 : Loc) (b1 : Bool) (o1 : Option (Nat × Nat × Nat × Nat)),
      mainOwnAtV r γ rc i s1 stCandidate b1 o1 ∗
      voteCh_ptr ↦ vch1 ∗ prevoteCh_ptr ↦ pch1 ∗ rtok tid ∗
      candPhase γ rc.hk i s0 s1 vch1 pch1 (W64 0) (W64 0) s0.log F b1 o1 ∗
      ⌜s1.log = s0.log⌝)
    with [Hm Htok voteCh prevoteCh] as ⟨%s1, %vch1, %pch1, %b1, %o1, Hm, voteCh, prevoteCh, Htok, Hph1, %Hs1l⟩
  · wp_apply (wp_preElectSelf r γ rc i s0 tid btn opv) $$ [Hm Htok] as %pch ⟨%γp, %γpc, %pe, Hm, #Hpb, Htok⟩
    · iframe; iframe #
      ipureintro; rw [hpvd]; exact (Hbp rfl).1
    wp_join_done
    iexists s0, _, pch, btn, _
    iframe
    isplitl
    · try unfold candPhase
      have hF0 : F = false := (Hbp rfl).2
      isplitr; · ipureintro; intro h; rw [hF0] at h; cases h
      ileft
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      iexists γp, γpc, [], pe
      iframe #
      isplitr; · iapply pvTally_nil
      ipureintro; exact ⟨by simp, Or.inl ⟨hF0, rfl⟩⟩
    ipureintro; rfl
  · wp_apply (wp_electSelf r γ rc i s0 tid btn opv) $$ [Hm Htok]
      as %vch' ⟨%γv, %γc, %s2, Hm, %Hs2, #Hcand, #Hown0, #Hran, Hpub, #Hlp, Hc1, Hc2, #Hvb, Htok⟩
    · iframe; iframe #
      -- (#68 H2 R3) no pre-election: pre-vote disabled or (helper hk: X1) a leadership transfer (the token `true`)
      unfold electWhy
      rcases Hwhy0 with hb | hp | htn
      · exfalso; simp_all
      · ileft; ipureintro; rw [hpvd]; exact hp
      · iright; ileft; ipureintro; exact htn
    obtain ⟨hs2t, hs2l, -⟩ := Hs2
    ihave #Hown : (voteIs γ i (s0.term + 1) i ∨ ⌜i ∉ cfgOfC γ.cv s0.log⌝) $$ []
    · icases Hown0 with (#H | %h)
      · ileft; iexact H
      · iright; ipureintro; exact h
    wp_join_done
    iexists s2, vch', _, false, none
    iframe
    isplitl
    · try unfold candPhase
      rw [hs2t, hs2l]
      isplitr; · ipureintro; intro _; rfl
      iright
      isplitr; · ipureintro; rfl
      iexists γv, γc, [], s0.log
      iframe #
      isplitr; · iapply voteTally_nil
      isplitl [Hpub Hc1 Hc2]; · ileft; iframe; ipureintro; rfl
      ipureintro; simp
    ipureintro; exact hs2l
  wp_apply (wp_config r γ rc i) $$ [$Hr] with %c %Hc
  wp_apply wp_randomTimeout with %tch0 Htch0
  icases mainOwnAtG_split_pwT r γ rc i s1 stCandidate _ $$ Hm with ⟨Hsl, Hpw, %cfg, %ccfg, %cidx, %li, Hcfgs, #Hcfg, %Hli,
    Hst, Hm⟩
  icases cfgAtIs_srvsV γ s1.log _ cfg hcv Hli $$ Hcfg with ⟨%ss, #Hss, %Hsv⟩
  obtain ⟨Hsok, Hvs⟩ := Hsv
  rw [Hs1l] at Hvs
  have hvb : (srvVoters ss).length < 2 ^ 32 := Nat.lt_of_le_of_lt (srvVoters_length_le ss) Hsok.2.1
  wp_apply (wp_quorumSize r ccfg cfg cidx li ss (DFrac.own 1) DFrac.discard) $$ [Hcfgs Hss] with ⟨Hcfgs, -⟩
  · iframe; iframe #; ipureintro; have := Hsok.2.1; omega
  ihave Hm := Hm $$ %stCandidate %(mslotV rc.hk i stCandidate b1 o1) [] Hcfgs Hst Hpw Hsl
  · ipureintro; right; rfl
  ihave HI : (∃ (s : SState) (st : w32) (vch pch' tch : Loc) (et : time.Duration) (pg pr g : w64)
      (Lq : RLog) (vn : w64) (bv : Bool) (ov : Option (Nat × Nat × Nat × Nat)) (F1 : Bool),
      "Hm" ∷ mainOwnAtV r γ rc i s st bv ov ∗
      "voteCh" ∷ voteCh_ptr ↦ vch ∗ "prevoteCh" ∷ prevoteCh_ptr ↦ pch' ∗
      "electionTimer" ∷ electionTimer_ptr ↦ tch ∗ "electionTimeout" ∷ electionTimeout_ptr ↦ et ∗
      "preVoteGrantedVotes" ∷ preVoteGrantedVotes_ptr ↦ pg ∗
      "preVoteRefusedVotes" ∷ preVoteRefusedVotes_ptr ↦ pr ∗
      "grantedVotes" ∷ grantedVotes_ptr ↦ g ∗
      "Htimer" ∷ (⌜tch = chan.nil⌝ ∨ ∃ γt, isChanBag (V := time.Time) γt tch (fun _ => iprop(True))) ∗
      "Htok" ∷ rtok tid ∗ "votesNeeded" ∷ votesNeeded_ptr ↦ vn ∗
      "%Hvn" ∷ ⌜uint.nat vn = (cfgOfC γ.cv Lq).length / 2 + 1 ∧ (cfgOfC γ.cv Lq).length < 2 ^ 32⌝ ∗
      "Hphase" ∷ (⌜st ≠ stCandidate ∧ st ≠ stLeader⌝ ∨
        (⌜st = stCandidate⌝ ∗ candPhase γ rc.hk i s0 s vch pch' g pg Lq F1 bv ov)) ∗
      "Hcf" ∷ cftH rc F1 : IProp GF)
    $$ [Hm voteCh prevoteCh electionTimer electionTimeout preVoteGrantedVotes preVoteRefusedVotes
      grantedVotes Htch0 Htok Hph1 votesNeeded HF]
  · iexists s1, stCandidate, _, _, _, _, _, _, _, s0.log, _, b1, o1, F
    iframe
    isplitr; · ipureintro; rw [Hvs]; exact ⟨by word, hvb⟩
    iright
    isplitr; · ipureintro; rfl
    iexact Hph1
  ihave #Hch := isRaft_chans r γ rc i $$ Hr
  unfold raftChans
  unfold deadField deadChan
  icases Hch with ⟨⟨%applyCh, #HapplyCh, %γa, #Happly⟩, ⟨%vchn, #Hvf, %γvn, #Hvbn⟩,
    ⟨%ltch, #Hltf, %γlt, #Hltb⟩, -, -, -, -, ⟨%cch, #Hcchf, %γq, #Hcchb⟩, ⟨%c3, #Hf3, %γ3, #Hb3⟩,
    ⟨%c1, #Hf1, %γ1, #Hb1⟩, ⟨%c5, #Hf5, %γ5, #Hb5⟩, ⟨%c8, #Hf8, %γ8, #Hb8⟩,
    ⟨%c10, #Hf10, %γ10, #Hb10⟩, ⟨%c11, #Hf11, %γ11, #Hb11⟩⟩
  ihave ⟨%x, %rpcCh, #Htrans, #HrpcCh, #Htr⟩ := isRaft_transport r γ rc i $$ Hr
  unfold isTransport isRpcChan
  icases Htr with ⟨⟨%γrpc, #Hrpc⟩, -⟩
  ihave ⟨%eNL, #HeNL⟩ := isRaftErr_of_init (GF := GF) RaftErr.notLeader $$ Hpkg
  ihave #HgNL0 := isRaftErr_global RaftErr.notLeader eNL $$ HeNL
  ihave #HgNL : (globalAddr ErrNotLeader ↦□ eNL : IProp GF) $$ []
  · have e : RaftErr.notLeader.var = ErrNotLeader := rfl
    rw [← e]
    iexact HgNL0
  wp_for HI
  icases mainOwnAtG_state r γ rc i s st _ $$ Hm with ⟨Hst, Hm⟩
  wp_apply (wp_getState.1 r rc i st) $$ [$Hsc $Hst] with Hst
  ihave Hm := Hm $$ Hst
  wp_if_destruct
  · -- still a candidate
    have hst : st = stCandidate := of_decide_eq_true (go.IntoValInj.intoVal_inj Hif)
    subst hst
    icases Hphase with (%Hne | ⟨-, Hphase⟩)
    · exact absurd rfl Hne.1
    wp_apply_core chan.wp_select_blocking_nil
    -- rpcCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft
      iapply bag_clause' γrpc rpcCh (rpcP γ (raftAnn rc.hk i) rc.snapP i) _ _ $$ Hrpc
      inext
      iintro %v Hv
      wp_auto
      -- (#68 H2b, helper hr: O5) the election tokens kept, or armed by a TimeoutNow
      icases candPhase_pure γ rc.hk i s0 s _ _ _ _ _ F1 bv ov $$ Hphase with ⟨%HF1o, Hphase⟩
      wp_apply (wp_processRPC r γ rc i v s stCandidate tid F1 bv ov) $$ [Hm Hcf Hv Htok]
        with ⟨%s', %st', %F', Hm, Htok, Hkeep⟩
      · iframe; iframe #; ipureintro; exact HF1o
      iunfold mainOwnR at Hm
      icases Hm with ⟨Hcf, %bv', %ov', Hm, %HF', %Hrel⟩
      have hrel : st' = stCandidate → candRel F1 bv ov F' bv' ov' := by
        intro hst'
        refine ⟨HF', ?_⟩
        rcases Hrel with ⟨h1, -, h3, h4⟩ | ⟨h1, -, h3⟩ | ⟨-, h2, -⟩
        · exact Or.inl ⟨h1, h3, h4⟩
        · exact Or.inr ⟨h1, h3⟩
        · rw [hst'] at h2; exact absurd h2 (by decide)
      wp_for_post
      iframe
      iexists s', st', _, _, _, _, _, _, _, Lq, vn, bv', ov', F'
      iframe
      isplitr; · ipureintro; exact Hvn
      icases Hkeep with (%Hkeep | ⟨%hk, %ℓ, %hℓ, #Hl⟩)
      · rcases Hkeep with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · ileft; ipureintro; subst h; decide
        · iright
          isplitr; · ipureintro; rfl
          iapply candPhase_keep γ rc.hk i s0 s s' _ _ _ _ _ F1 bv ov F' bv' ov' h (hrel rfl) $$ Hphase
        · iright
          isplitr; · ipureintro; rfl
          iapply candPhase_keep γ rc.hk i s0 s s' _ _ _ _ _ F1 bv ov F' bv' ov' h (hrel rfl) $$ Hphase
      · have h1 := hk.1
        have h3 := hk.2
        subst h1
        iright
        isplitr; · ipureintro; rfl
        iapply candPhase_dead γ rc.hk i s0 s s' _ _ _ _ _ F1 bv ov F' bv' ov' h3 ℓ hℓ (hrel rfl) $$ [$Hl $Hphase]
    -- prevoteCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · unfold candPhase
      icases Hphase with ⟨%HF1o, (⟨%Hpa, %γp', %γpc', %Gp, %pe, #Hpb', Hpt, %HGp, %Hep⟩ | ⟨%Hpnil, Hrest⟩)⟩
      · obtain ⟨rfl, Hst0, rfl, hLq⟩ := Hpa
        ileft
        iapply bag_clause' γpc' pch' (pvP γ rc.hk i (s0.term + 1) (cfgOfC γ.cv s0.log) γp' pe) _ _ $$ Hpb'
        inext
        iintro %v Hv
        unfold pvP
        icases Hv with ⟨%rp, %pj, Hrp, Htokj, %Hpj, Hterm, #Hpann⟩
        wp_auto
        wp_if_destruct
        · -- a newer term: step down
          have hgt : s0.term + 1 < uint.nat rp.Term' := by word
          icases Hterm with (%Heq | #Hok)
          · exfalso; omega
          icases Hpann with (%Hpl | ⟨%pli, %plt, #Hpa⟩)
          · exfalso; have := Hpl.1; omega
          iunfold respAnn at Hpa
          icases Hpa with ⟨(%Hpeq | #HpT), -⟩
          · exfalso; omega
          ihave Hm := mainOwnAtV_at r γ rc i s stCandidate bv ov $$ Hm
          icases mainOwnAt_splitT r γ rc i s stCandidate $$ Hm with
            ⟨Htn, %cfg', %ccfg', %cidx', %li', Hcfgs, -, -, Hst, Hm⟩
          wp_apply (wp_setState r γ rc i stCandidate (W32 0) s) $$ [Hst Htok Htn] with ⟨Hst, -, Htok, Htn⟩
          · iframe; iframe #
            isplitr
            · unfold ldrArg; ileft; ipureintro; left; rfl
            isplitr; · iapply obsArg_follower' γ i s
            iapply tnIn_of $$ Htn
          ihave Htn := tnOut_ne rc.hk i (W32 0) (by decide) $$ Htn
          ihave Hm := Hm $$ %(W32 0) [] Hcfgs Hst Htn
          · ipureintro; left; decide
          icases mainOwnAt_term r γ rc i s (W32 0) $$ Hm with ⟨%sst, %g, HownS, Hsrv, Hpw, Hst, Hm⟩
          wp_apply (wp_setCurrentTerm r γ rc i s sst g rp.Term' (.set (uint.nat rp.Term'))) $$ [HownS Hsrv Hpw Hst]
              with ⟨Hsrv, Hpw, Hst, -, HownS, -⟩
          · iframe; iframe #
            isplitl []
            · simp only [tpRes]; iframe #
            isplitl []
            · unfold pendAnn; iright; iexists pj; iexact HpT
            isplitl []
            · unfold winElect; itrivial
            · ipureintro; left; exact ⟨rfl, by omega, fun _ => rfl, by decide⟩
          ihave Hm := Hm $$ %rp.Term' [] [] HownS Hsrv Hpw Hst
          · ipureintro; decide
          · ipureintro; omega
          wp_auto
          wp_for_post
          wp_apply (wp_cft_StoreM wp_BoolStore r rc F1 false) $$ [$Hcft $Hcf] as Hcf
          iapply HΦ; iframe; iapply mainOwnAt_mainOwn (st := W32 0) (h := by decide) $$ [$Hcf $Hm]
        -- (#68 H2 R3) a granted pre-vote is reported: the candidate's own, or its voter's response annotation
        ihave #Hpg : (⌜rp.Granted' = false⌝ ∨ pgAnn rc.hk i (s0.term + 1) pe pj : IProp GF) $$ [Hpann]
        · unfold pgAnn
          icases Hpann with (%Hpl | ⟨%pli, %plt, #Hpa⟩)
          · rcases Hpl.2 with h | h
            · ileft; ipureintro; exact h
            · iright; ileft; ipureintro; exact h
          · cases hgv : rp.Granted'
            · ileft; ipureintro; rfl
            · iright; iright; iexists pli, plt, (uint.nat rp.Term'); iexact Hpa
        generalize rp.Granted' = gr
        -- count the pre-vote
        wp_join iprop(∃ (pg' pr' : w64) (G' : List SID), preVoteGrantedVotes_ptr ↦ pg' ∗
            preVoteRefusedVotes_ptr ↦ pr' ∗ pvTally γ rc.hk i (s0.term + 1) γp' pe G' ∗
            ⌜uint.nat pg' = G'.length ∧ ∀ j ∈ G', j ∈ cfgOfC γ.cv s0.log⌝)
          with [preVoteGrantedVotes preVoteRefusedVotes Hpt Htokj]
          as ⟨%pg', %pr', %G', preVoteGrantedVotes, preVoteRefusedVotes, Hpt, %HG'⟩
        · iexists pg, _, Gp
          iframe
          ipureintro; exact HGp
        · icases Hpg with (%Hf | #Hpg)
          · exact absurd Hf (by decide)
          icases pvTally_add γ rc.hk i (s0.term + 1) γp' pe Gp pj $$ [Hpt Htokj Hpg] with ⟨Hpt, %Hnd⟩
          · iframe; iframe #
          have hsub : ∀ x ∈ pj :: Gp, x ∈ cfgOfC γ.cv s0.log := by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact Hpj
            · exact HGp.2 x hx
          have hlen := nodup_len_le Hnd hsub
          rw [hLq] at Hvn
          iexists _, _, (pj :: Gp)
          iframe
          ipureintro
          refine ⟨?_, hsub⟩
          simp only [List.length_cons] at hlen ⊢
          have := HGp.1; have := Hvn.2; word
        wp_if_destruct
        · -- the pre-vote is won: the election
          wp_apply wp_randomTimeout with %tch' Htch'
          -- (fork fix 02f88d5) the quorum of the latest configuration, the one `electSelf` asks
          icases mainOwnAtG_split_pwT r γ rc i s stCandidate _ $$ Hm with
            ⟨Hsl, Hpw, %cfg2, %ccfg2, %cidx2, %li2, Hcfgs, #Hcfg2, %Hli2, Hst, Hm⟩
          icases cfgAtIs_srvsV γ s.log _ cfg2 hcv Hli2 $$ Hcfg2 with ⟨%ss2, #Hss2, %Hsv2⟩
          obtain ⟨Hsok2, Hvs2⟩ := Hsv2
          wp_apply (wp_quorumSize r ccfg2 cfg2 cidx2 li2 ss2 (DFrac.own 1) DFrac.discard) $$ [Hcfgs Hss2]
            with ⟨Hcfgs, -⟩
          · iframe; iframe #; ipureintro; have := Hsok2.2.1; omega
          ihave Hm := Hm $$ %stCandidate %(mslotV rc.hk i stCandidate bv ov) [] Hcfgs Hst Hpw Hsl
          · ipureintro; right; rfl
          have hvb2 : (srvVoters ss2).length < 2 ^ 32 :=
            Nat.lt_of_le_of_lt (srvVoters_length_le ss2) Hsok2.2.1
          wp_apply (wp_electSelf r γ rc i s tid bv ov) $$ [Hm Htok Hpt]
            as %vch' ⟨%γv, %γc, %s2, Hm, %Hs2, #Hcand, #Hown0, #Hran, Hpub, #Hlp, Hc1, Hc2, #Hvb, Htok⟩
          · iframe; iframe #
            -- (#68 H2 R3) the pre-election won, as reported; (#68 H2b, helper hr: P5e, repair (a)) in its epoch, live
            -- (`ov`), or a TimeoutNow armed the token inside the round (`bv = true`, the transfer's election)
            unfold electWhy
            rcases Hep with ⟨-, hov⟩ | ⟨-, hbv⟩
            · iright; iright; iexists pe, s0.log.length, lastTerm s0.log
              rw [Hst0]
              isplitr; · ipureintro; exact hov
              iapply pvTally_quorum γ rc.hk i (s0.term + 1) γp' pe G' s0.log ?_ $$ [$Hlp0 $Hpt]
              refine ⟨HG'.2, ?_⟩
              rw [hLq] at Hvn
              have := HG'.1; have := Hvn.1; have := Hvn.2; word
            · iright; ileft; ipureintro; exact hbv
          obtain ⟨hs2t, hs2l, -⟩ := Hs2
          ihave #Hown : (voteIs γ i (s.term + 1) i ∨ ⌜i ∉ cfgOfC γ.cv s.log⌝) $$ []
          · icases Hown0 with (#H | %h)
            · ileft; iexact H
            · iright; ipureintro; exact h
          wp_if_destruct <;>
            (wp_for_post
             iframe
             iexists s2, stCandidate, vch', chan.nil, tch', _, _, _, W64 0, s.log,
               W64 ((srvVoters ss2).length / 2 + 1 : Nat), false, none, F1
             iframe
             isplitr; · ipureintro; rw [Hvs2]; exact ⟨by word, hvb2⟩
             iright
             isplitr; · ipureintro; rfl
             try unfold candPhase
             rw [hs2t, hs2l]
             isplitr; · ipureintro; intro _; rfl
             iright
             isplitr; · ipureintro; rfl
             iexists γv, γc, [], s.log
             iframe #
             isplitr; · iapply voteTally_nil
             isplitl [Hpub Hc1 Hc2]; · ileft; iframe; ipureintro; rfl
             ipureintro; exact ⟨by simp, by simp, by simp, rfl⟩)
        · wp_if_destruct <;>
            (wp_for_post
             iframe
             iexists s, stCandidate, chan.nil, pch', _, _, _, _, W64 0, Lq, vn, bv, ov, F1
             iframe
             isplitr; · ipureintro; exact Hvn
             iright
             isplitr; · ipureintro; rfl
             try unfold candPhase
             isplitr; · ipureintro; exact HF1o
             ileft
             isplitr; · ipureintro; exact ⟨rfl, Hst0, rfl, hLq⟩
             iexists γp', γpc', G', pe
             iframe #
             iframe
             ipureintro; exact ⟨HG', Hep⟩)
      · iright; iapply chan.nilClausePre_recv Loc _ _ Hpnil
    -- voteCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · try unfold candPhase
      icases Hphase with ⟨%HF1o, (⟨%Hpa, -⟩ | ⟨%Hpnil, %γv, %γc, %G, %L, #Hvb, Htally, #Hcand, #Hlp, #Hov, #Hran, Hcnd, %Hg⟩)⟩
      · obtain ⟨Hvnil, -, -, -⟩ := Hpa
        iright; iapply chan.nilClausePre_recv Loc _ _ Hvnil
      ileft
      iapply bag_clause' γc vch (voteP γ rc.hk i s.term (cfgOfC γ.cv L) γv) _ _ $$ Hvb
      inext
      iintro %v Hv
      unfold voteP
      icases Hv with ⟨%rp, %j, Hrp, Htokj, %Hj, #Hto, Hgr, #Hvann⟩
      wp_auto
      icases mainOwnAtG_srv r γ rc i s stCandidate _ $$ Hm with ⟨Hsrv, Hm⟩
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave H2 := srvOwn_facts_R γ rc i gd_top s $$ [$HInv $Hdur $Hsrv]
      imod H2 $$ Hnc with ⟨Hnc, Hsrv, -, %Hsf⟩
      iframe Hnc
      imodintro
      have hs : s.term < 2 ^ 62 := Hsf.2.2.2.2.2.1
      wp_apply (wp_getCurrentTerm.1 r γ rc i s) $$ [Hsrv] with Hsrv
      · iframe; iframe #
      ihave Hm := Hm $$ Hsrv
      wp_if_destruct
      · -- a newer term: step down
        have hgt : s.term < uint.nat rp.Term' := by word
        icases Hvann with (%Hvl | ⟨%vli, %vlt, #Hva⟩)
        · exfalso; have := Hvl.1; omega
        iunfold respAnn at Hva
        icases Hva with ⟨#HvT, -⟩
        ihave Hm := mainOwnAtV_at r γ rc i s stCandidate bv ov $$ Hm
        icases mainOwnAt_splitT r γ rc i s stCandidate $$ Hm with
          ⟨Htn, %cfg', %ccfg', %cidx', %li', Hcfgs, -, -, Hst, Hm⟩
        wp_apply (wp_setState r γ rc i stCandidate (W32 0) s) $$ [Hst Htok Htn] with ⟨Hst, -, Htok, Htn⟩
        · iframe; iframe #
          isplitr
          · unfold ldrArg; ileft; ipureintro; left; rfl
          isplitr; · iapply obsArg_follower' γ i s
          iapply tnIn_of $$ Htn
        ihave Htn := tnOut_ne rc.hk i (W32 0) (by decide) $$ Htn
        ihave Hm := Hm $$ %(W32 0) [] Hcfgs Hst Htn
        · ipureintro; left; decide
        icases mainOwnAt_term r γ rc i s (W32 0) $$ Hm with ⟨%sst, %g, HownS, Hsrv, Hpw, Hst, Hm⟩
        wp_apply (wp_setCurrentTerm r γ rc i s sst g rp.Term' (.set (uint.nat rp.Term'))) $$ [HownS Hsrv Hpw Hst]
            with ⟨Hsrv, Hpw, Hst, -, HownS, -⟩
        · iframe; iframe #
          isplitl []
          · simp only [tpRes]; iframe #
          isplitl []
          · unfold pendAnn; iright; iexists j; iexact HvT
          isplitl []
          · unfold winElect; itrivial
          · ipureintro; left; exact ⟨rfl, by omega, fun _ => rfl, by decide⟩
        ihave Hm := Hm $$ %rp.Term' [] [] HownS Hsrv Hpw Hst
        · ipureintro; decide
        · ipureintro; omega
        wp_auto
        wp_for_post
        wp_apply (wp_cft_StoreM wp_BoolStore r rc F1 false) $$ [$Hcft $Hcf] as Hcf
        iapply HΦ; iframe; iapply mainOwnAt_mainOwn (st := W32 0) (h := by decide) $$ [$Hcf $Hm]
      -- (#68 H2 R3) a granted vote is reported: the candidate's own, or its voter's response annotation
      ihave #Hann : (⌜rp.Granted' = false⌝ ∨ voteAnn rc.hk i s.term j : IProp GF) $$ [Hvann]
      · unfold voteAnn
        icases Hvann with (%Hvl | ⟨%vli, %vlt, #Hva⟩)
        · rcases Hvl.2 with h | h
          · ileft; ipureintro; exact h
          · iright; ileft; ipureintro; exact h
        · cases hgv : rp.Granted'
          · ileft; ipureintro; rfl
          · iright; iright; iexists vli, vlt, (uint.nat rp.Term'); iexact Hva
      -- count the vote
      generalize hgr : rp.Granted' = gr
      wp_join iprop(∃ (g' : w64) (G' : List SID), grantedVotes_ptr ↦ g' ∗
          voteTally γ rc.hk i s.term γv G' ∗ ⌜uint.nat g' = G'.length ∧ G'.length ≤ γ.srvs.length ∧
            (∀ j ∈ G', j ∈ cfgOfC γ.cv L)⌝)
        with [grantedVotes Htally Htokj Hgr Hann]
        as ⟨%g', %G', grantedVotes, Htally, %Hg'⟩
      · iexists g, G
        iframe
        ipureintro; exact ⟨Hg.1, Hg.2.1, Hg.2.2.1⟩
      · icases Hgr with (%Hf | #Hv)
        · exact absurd Hf (by decide)
        icases Hann with (%Hf' | #Hann)
        · first | exact absurd Hf' (by decide) | simp_all
        ihave Htally := voteTally_add γ rc.hk i s.term γv G j (mem_cfgOfC_srvs γ hcv L j Hj) $$ [Htally Htokj Hv Hann]
        · iframe; iframe #
        icases voteTally_facts γ rc.hk i s.term γv (j :: G) $$ Htally with ⟨Htally, %HG⟩
        have hlen := nodup_len_le HG.1 HG.2
        have hsub : ∀ x ∈ j :: G, x ∈ cfgOfC γ.cv L := by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Hj
          · exact Hg.2.2.1 x hx
        have hlenL := nodup_len_le HG.1 hsub
        rw [Hg.2.2.2] at hlenL
        iexists _, (j :: G)
        iframe
        ipureintro
        refine ⟨?_, hlen, ?_⟩
        · simp only [List.length_cons] at hlenL ⊢
          have := Hg.1; have := Hvn.2; word
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Hj
          · exact Hg.2.2.1 x hx
      wp_if_destruct
      · -- a quorum: become the leader
        icases voteTally_votes γ rc.hk i s.term γv G' $$ Htally with ⟨Hvs, %HG⟩
        icases (BigSepL.bigSepL_sep_eqv).1 $$ Hvs with ⟨#Hvotes, #Hanns⟩
        have hLq : L = Lq := Hg.2.2.2
        have hq : (cfgOfC γ.cv L).length < 2 * G'.length := by
          rw [hLq]; have := Hg'.1; have := Hvn.1; have := Hvn.2; word
        have hQ : isQuorumOf (cfgOfC γ.cv L) G' := ⟨HG.1, Hg'.2.2, hq⟩
        icases Hcnd with (⟨%HLs, Hpub, Hc1, Hc2⟩ | ⟨%ℓ, %hℓ, #Hl⟩)
        rotate_left
        · -- the term has another leader: no quorum of votes for `i` (election safety)
          imod leader_votes_agree γ ⊤ (by solve_ndisj) ℓ i s.term L.length (lastTerm L) L G' ⟨rfl, rfl⟩ hQ
            $$ [HInv Hcand Hlp Hl Hvotes] with %heq
          · iframe; iframe #
          exact absurd heq hℓ
        subst HLs
        ihave Hm := mainOwnAtV_at r γ rc i s stCandidate bv ov $$ Hm
        icases mainOwnAt_lead r γ rc i s stCandidate $$ Hm with ⟨Hsrv, Hst, Htn, Hm⟩
        iapply wp_ncfupd _ _ rfl
        iintro Hnc
        ihave H3 := becomeLeader_upd_R γ rc i gd_top s G' hQ (fun _ _ => CoPset.mem_full) $$ [$HInv $Hdur $Hsrv $Hcand $Hvotes $Hc1 $Hc2]
        imod H3 $$ Hnc with ⟨Hnc, Hsrv, #Hlead, #Hlen0, Hcc1, Hcc2⟩
        iframe Hnc
        imodintro
        wp_apply (wp_setState r γ rc i stCandidate (W32 2) s) $$ [Hst Htok Hsrv Htn]
          with ⟨Hst, ⟨Hobs, Hldr, #Hled⟩, Htok, Htn⟩
        · iframe; iframe #
          isplitl [Hsrv]
          · unfold ldrArg; iright; iframe Hsrv; ipureintro; exact ⟨rfl, rfl⟩
          isplitr; rotate_left; · iapply tnIn_of $$ Htn
          iapply (obsArg_leader' γ i s).2
          isplitr
          · iframe #
          isplitr
          · unfold voteQuorum
            iexists _, G'
            isplitr
            · ipureintro; exact hQ
            isplitr
            · iexact Hlp
            iapply (BigSepL.bigSepL_sep_eqv).2
            iframe #
          isplitr
          · icases Hov with (#Hv | %hn)
            · ileft; iexact Hv
            · iright; iexists _, G'; iframe Hlp; ipureintro; exact ⟨hn, hQ⟩
          iexact Hran
        ihave Hsrv : srvV rc s $$ [Hldr]
        · unfold ldrArg
          icases Hldr with (%h | ⟨-, Hs⟩)
          · exfalso; rcases h with h | h <;> cases h
          · iexact Hs
        icases (pubOwn_halves γ i s.term 0).1 $$ Hpub with ⟨Hpub, Hph⟩
        ihave Htn := tnOut_ne rc.hk i (W32 2) (by decide) $$ Htn
        ihave Hm := Hm $$ %(W32 2) Hsrv Hst [Hlead Hpub Hcc1] Htn
        · iright; iframe Hpub Hcc1; iframe #; ipureintro
          have := Hsf.2.1; have := Hsf.2.2.1; omega
        wp_apply (wp_setLeader r γ rc i) $$ [Htok] with Htok
        · iframe #; iexact Htok
        wp_for_post
        wp_apply (wp_cft_StoreM wp_BoolStore r rc F1 false) $$ [$Hcft $Hcf] as Hcf
        iapply HΦ; iframe Htok; iapply (mainOwn_intro r γ rc i s (W32 2) false)
        isplitl [Hm Hcf]; · iapply mainOwnC_false; iframe
        iright; iframe Hcc2 Hph; iframe Hlen0
        unfold ledIf
        icases Hled with (%hne | Hled)
        · exact absurd rfl hne
        iexact Hled
      wp_for_post
      iframe
      iexists s, stCandidate, _, _, _, _, _, _, g', Lq, vn, bv, ov, F1
      iframe
      isplitr; · ipureintro; exact Hvn
      iright
      isplitr; · ipureintro; rfl
      try unfold candPhase
      isplitr; · ipureintro; exact HF1o
      iright
      isplitr; · ipureintro; exact Hpnil
      iexists γv, γc, G', L
      iframe
      iframe #
      ipureintro; exact ⟨Hg'.1, Hg'.2.1, Hg'.2.2, Hg.2.2.2⟩
    -- configurationChangeCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft
      iapply bag_clause' γ3 c3 (ccfP γ) _ _ $$ Hb3
      inext
      iintro %f Hf
      unfold ccfP
      icases Hf with ⟨%rq, %lv, %t, %v0, -, -, -, -, -, Hde⟩
      wp_auto
      wp_apply (wp_respond ((f.[configurationChangeFuture, go!"logFuture"]).[logFuture, go!"deferError"]) cfgChangeQ eNL) $$ [Hde] with -
      · ileft; iframe
        unfold cfgChangeQ
        iright; ileft; iexists RaftErr.notLeader; iexact HeNL
      wp_for_post
      iframe
      iexists s, stCandidate, _, _, _, _, _, _, _, Lq, vn, bv, ov, F1
      iframe
      isplitr; · ipureintro; exact Hvn
      iright
      isplitr; · ipureintro; rfl
      iexact Hphase
    -- applyCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft
      iapply bag_clause' γa applyCh (applyP γ rc i) _ _ $$ Happly
      inext
      iintro %v Hv
      unfold applyP
      icases Hv with (⟨%d, %n, %lv, %tm, Hlog, %Hty, #Hdata, -, Hresp, Hdisp, Hde, Hop⟩ |
        ⟨%lv, %tm, %sc, Hlog, %Hty, #Hdata, -, Hresp, Hdisp, #Hsc, Hde⟩)
      · wp_auto
        wp_apply (wp_respond (v.[logFuture, go!"deferError"]) (futQ γ rc v d n) eNL) $$ [Hde Hop] with -
        · ileft; iframe
          unfold futQ
          ileft; iframe; ileft; iframe #
        wp_for_post
        iframe
        iexists s, stCandidate, _, _, _, _, _, _, _, Lq, vn, bv, ov, F1
        iframe
        isplitr; · ipureintro; exact Hvn
        iright
        isplitr; · ipureintro; rfl
        iexact Hphase
      ihave %HnNL := isRaftErr_nonnil RaftErr.notLeader eNL $$ HeNL
      wp_auto
      wp_apply (wp_respond (v.[logFuture, go!"deferError"]) (barrierQ γ rc i sc) eNL) $$ [Hde] with -
      · ileft; iframe
        unfold barrierQ
        ileft; ipureintro; exact HnNL
      wp_for_post
      iframe
      iexists s, stCandidate, _, _, _, _, _, _, _, Lq, vn, bv, ov, F1
      iframe
      isplitr; · ipureintro; exact Hvn
      iright
      isplitr; · ipureintro; rfl
      iexact Hphase
    -- verifyCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft
      iapply bag_clause' γvn vchn (verifyP γ rc i vchn) _ _ $$ Hvbn
      inext
      iintro %v Hv
      ihave %HnNL := isRaftErr_nonnil RaftErr.notLeader eNL $$ HeNL
      icases mainOwnAtG_registry r γ rc i s stCandidate _ $$ Hm with ⟨Hreg, Hm⟩
      wp_auto
      wp_apply (wp_verify_reject γ rc i vchn v eNL HnNL) $$ [Hreg Hv] with Hreg
      · iframe
      wp_for_post
      iframe
      iexists s, stCandidate, _, _, _, _, _, _, _, Lq, vn, bv, ov, F1
      iframe
      isplitl [Hm Hreg]
      · iapply Hm $$ Hreg
      isplitr; · ipureintro; exact Hvn
      iright
      isplitr; · ipureintro; rfl
      iexact Hphase
    -- userRestoreCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft; iapply dead_clause' γ5 c5 _ _ $$ Hb5
    -- leadershipTransferCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft
      iapply bag_clause' γlt ltch (ltfP γ i) _ _ $$ Hltb
      inext
      iintro %f Hf
      wp_auto
      wp_apply (wp_lt_reject γ i f eNL) $$ [Hf]
      · iframe
      wp_for_post
      iframe
      iexists s, stCandidate, _, _, _, _, _, _, _, Lq, vn, bv, ov, F1
      iframe
      isplitr; · ipureintro; exact Hvn
      iright
      isplitr; · ipureintro; rfl
      iexact Hphase
    -- configurationsCh (stage 3: takeSnapshot's request)
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft
      iapply bag_clause' γq cch (cfgReqP γ rc i) _ _ $$ Hcchb
      inext
      iintro %f Hf
      unfold cfgReqP
      icases Hf with ⟨%x, %m, %hx, #Hbx, ⟨%cf0, Hcf⟩, Hde⟩
      iapply wp_ncfupd _ _ rfl
      iintro Hnc
      ihave Hcq := mainOwnAtG_cfgReq r γ rc i s stCandidate m x hx _ $$ [$HInv $Hdur $Hbx $Hm]
      imod Hcq $$ Hnc
        with ⟨Hnc, %ccfg2, %cfg2, %cidx2, %li2, %ss2, Hcfgs, #Hcfg2, #Hlat, #Hsnap, #Hdx, #Hax, #Hcx, Hm⟩
      iframe Hnc
      imodintro
      ihave #Hcfg' := Hcfg2
      unfold cfgVal
      icases Hcfg' with ⟨#Hss2, %Hssok⟩
      unfold cfgOpt
      icases Hlat with ⟨%ls, #Hls, -⟩
      wp_auto
      wp_apply (configurations.Clone.wp_proof wp_Clone _ ccfg2 cfg2 cidx2 li2 ss2 ls DFrac.discard
        DFrac.discard) $$ [$Hcfgs $Hss2 $Hls] as %cf ⟨Hcfgs, -, -, Hcs, %Hci⟩
      ihave Hm := Hm $$ Hcfgs
      imod ownSlice_persist $$ Hcs with #Hcs
      wp_apply (wp_respond (f.[configurationsFuture, go!"deferError"]) (cfgReqQ γ rc i f x) interface.nil)
        $$ [Hde Hcf] with -
      · ileft; iframe
        unfold cfgReqQ
        ileft
        isplitr; · ipureintro; rfl
        iexists cf
        iframe
        iframe Hdx Hax Hcx
        iexists ss2
        rw [Hci]
        iframe Hsnap
        unfold cfgVal
        iframe Hcs
        ipureintro; exact Hssok
      wp_for_post
      iframe
      iexists s, stCandidate, _, _, _, _, _, _, _, Lq, vn, bv, ov, F1
      iframe
      isplitr; · ipureintro; exact Hvn
      iright
      isplitr; · ipureintro; rfl
      iexact Hphase
    -- bootstrapCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft; iapply dead_clause' γ8 c8 _ _ $$ Hb8
    -- leaderNotifyCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft; iapply dead_clause' γ10 c10 _ _ $$ Hb10
    -- followerNotifyCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft; iapply dead_clause' γ11 c11 _ _ $$ Hb11
    -- electionTimer
    iapply BigAndL.bigAndL_cons.2; isplit
    · icases Htimer with (%Hnil | ⟨%γt, #Ht⟩)
      · iright; iapply chan.nilClausePre_recv time.Time _ _ Hnil
      ileft
      iapply bag_clause' γt tch _ _ _ $$ Ht
      inext
      iintro %v -
      wp_auto
      wp_for_post
      wp_apply (wp_cft_StoreM wp_BoolStore r rc F1 false) $$ [$Hcft $Hcf] as Hcf
      iapply HΦ; iframe; iapply mainOwnAtV_mainOwn (st := stCandidate) (h := by decide) $$ [$Hcf $Hm]
    -- shutdownCh
    iapply BigAndL.bigAndL_cons.2; isplit
    · ileft; iapply dead_clause' γ1 c1 _ _ $$ Hb1
    iapply BigAndL.bigAndL_nil.2
    itrivial
  -- no longer a candidate: the deferred store, and return
  split
  · rename_i h; exfalso; exact Hif (by rw [h])
  wp_auto
  wp_apply (wp_cft_StoreM wp_BoolStore r rc F1 false) $$ [$Hcft $Hcf] as Hcf
  icases Hphase with (%Hne | ⟨%Heq, -⟩)
  · iapply HΦ; iframe; iapply mainOwnAtV_mainOwn r γ rc i s st bv ov Hne.2 $$ [$Hcf $Hm]
  · exfalso; subst Heq; exact Hif rfl

end proof

end Perennial

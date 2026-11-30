/-
Lean-first (no Rocq counterpart).

# #68 H2b: the leader report's facts, read from raft's crash state (helper lcc, 2026-11-30)

A holder of a part of raft's role at `Leader` (the observer of the change, its role quarter `roleW`; a sync, the
`state` cell's quarter) opens raft's crash state through the deployment's crash token (`antCrN`, as
`ant_durPeek`) and reads, by agreement with the crash state's role quarter (`tvOwn`, helper lc's route B), what a
leader's role says there (`ldrFacts`): no term step pending, the leadership of its term `t`, its own vote (or, as a
non-voter, a quorum of a configuration it is not in, which a fixed configuration refutes), the election won as
reported (`voteQuorum`) and the client's record of the election write (`hk.elect.ran`). With gprot's invariant
(`ICurrent`, `IVotes`) and the image (`imgDur`, `imgQ_peek`, `voteMatches`, `termDurOk`), the client's image of the
server is a candidate's at `t`: stored term `t`, vote term `t`, vote for itself, the leader log of `t`
(`ant_ldrPeek`) — what `sim_roleLeader` needs of the view (`LeadAcc`).

Proved here (no axiom, no `sorry`): `gprot.fixed_mem_cfg`, `gprot.leader_now`, `ant_ldrPeek`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerInv
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.AeBounds

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

set_option autoImplicit false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft
namespace gprot
open proto

/-- (helper lcc) **Under a fixed configuration, every server is in the configuration of a log the leader logs
know** (`llogPre`'s entries), when that configuration has a quorum (so the log has a configuration entry, the
bootstrap's). -/
theorem fixed_mem_cfg (σ : PState) (hP : PInv σ) (hF : FixedCfg σ) (T : Nat) (L : RLog) (G : List SID)
    (hL : ∀ (k : Nat) (e : Entry), L[k]? = some e → ent (σ.llog T) (k + 1) = some e)
    (hQ : isQuorumOf (cfgOfC σ.cv L) G) (i : SID) (hi : i ∈ σ.srvs) : i ∈ cfgOfC σ.cv L := by
  obtain ⟨hGnd, hGsub, hGlen⟩ := hQ
  obtain ⟨-, hor, -⟩ := lastCfgIdx_spec L
  have hne : cfgOfC σ.cv L ≠ [] := by
    intro h0; rw [h0] at hGsub hGlen
    cases G with
    | nil => simp at hGlen
    | cons x _ => exact absurd (hGsub x List.mem_cons_self) (by simp)
  rcases hor with h0 | ⟨e, he, hk⟩
  · exfalso; apply hne; unfold cfgOfC cfgAtC; rw [h0]; simp [ent]
  have hp1 : 1 ≤ lastCfgIdx L := by
    rcases Nat.eq_zero_or_pos (lastCfgIdx L) with h | h
    · rw [h] at he; simp [ent] at he
    · exact h
  have hLe : L[lastCfgIdx L - 1]? = some e := by
    have := he; simp only [ent, Nat.ne_of_gt hp1, ↓reduceIte] at this; exact this
  have hent := hL _ e hLe
  rw [Nat.sub_add_cancel hp1] at hent
  have hp : lastCfgIdx L = 1 := hF.2 T _ e hent hk
  rw [hp] at hent
  have hlen : 1 ≤ (σ.llog T).length := by
    have h1 := hent; simp only [ent, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at h1
    obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 h1
    omega
  have hg : ent (σ.llog T) 1 = some σ.g := proto.ent_one_g hP.1 hP.2.1 (hP.2.2.1.2.1 T) hlen
  have heg : e = σ.g := by rw [hent] at hg; exact Option.some.inj hg
  have hcfg : cfgOfC σ.cv L = σ.cv σ.g.data := by
    unfold cfgOfC cfgAtC; rw [he, heg]
  rw [hcfg]
  exact hF.1 i hi

section lead
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable (γ : GNames)

/-- (helper lcc) **A leader's state, now**: server `i` at `s`, leading its term (`leaderIs γ s.term i`) with its
own vote of it (or, a non-voter, a quorum of a configuration it is not in, refuted by a fixed configuration):
its log is the leader log of its term (`ICurrent`), it voted in its term for itself (`IVotes`), with a lower bound
of the protocol's state. -/
theorem leader_now (E : CoPset) (hE : ↑gprotN ⊆ E) (hfx : γ.cfgFixed = true) (i : SID) (s : SState) :
    Inv (GF := GF) γ ∗ srvOwn γ i s ∗ leaderIs γ s.term i ∗
      (voteIs γ i s.term i ∨ ∃ (L : RLog) (G : List SID),
        ⌜i ∉ cfgOfC γ.cv L ∧ isQuorumOf (cfgOfC γ.cv L) G⌝ ∗ llogPre γ (lastTerm L) L) ⊢
    |={E}=> srvOwn γ i s ∗ ∃ σ : PState, ⌜GInv γ σ ∧ σ.leader s.term = some i ∧ σ.llog s.term = s.log ∧
      s.vterm = s.term ∧ s.vcand = i⌝ ∗ psLb γ σ := by
  apply Inv_read γ E hE
  · intro σ
    iintro ⟨Hb, Ho, #Hl, #Hv⟩
    ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
    unfold InvBody
    icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
    ihave ⟨Hh, Hi, Hcl, Ho, %hh⟩ := srvOwn_peek γ σ hg i s $$ [Hh Hs Ho]
    · iframe
    obtain ⟨hi, hs⟩ := hh
    ihave Hs := Hcl $$ Hi
    have hi' : i ∈ σ.srvs := by rw [hg.2.1]; exact hi
    ihave ⟨Hh, %hl⟩ := H_leader_lookup γ σ s.term i $$ [Hh]
    · isplitl [Hh]; iexact Hh; iexact Hl
    have hcur := (PInv.current hg.1) i hi'
    have hvs := (PInv.votes hg.1)
    icases Hv with (#Hv | ⟨%L, %G, %hLG, #Hp⟩)
    · ihave ⟨Hh, %hv⟩ := H_vote_lookup γ σ i s.term i $$ [Hh]
      · isplitl [Hh]; iexact Hh; iexact Hv
      isplitl [Hh Hs Hr Hcc]
      · iframe; ipureintro; exact hg
      iframe Ho
      iexists σ
      iframe Hlb
      ipureintro
      obtain ⟨L, b, hv⟩ := hv
      obtain ⟨-, hT1, hTle, -⟩ := hvs.1 i s.term i L b hv
      obtain ⟨hvt, hvc⟩ := hvs.2.1 i hi'
      have ht : σ.term i = s.term := by unfold PState.term; rw [hs]
      rw [hs] at hTle hvt hvc
      rw [ht] at hvt
      have hveq : s.vterm = s.term := by omega
      obtain ⟨L', b', hv'⟩ := hvc (by omega)
      rw [hveq, hv] at hv'
      have hc : i = s.vcand := by simp only [Option.some.injEq, Prod.mk.injEq] at hv'; exact hv'.1
      refine ⟨hg, hl, ?_, hveq, hc.symm⟩
      have := hcur (by rw [ht]; exact hl)
      unfold PState.log at this
      rw [ht, hs] at this
      exact this.symm
    · iunfold llogPre at Hp
      ihave ⟨Hh, %hL⟩ := H_llog_lookup_list γ σ (lastTerm L) L (fun j => j + 1) $$ [Hh Hp]
      · iframe Hh; iexact Hp
      exfalso
      have hcv : σ.cv = γ.cv := hg.2.2.2.1
      obtain ⟨hn, hQ⟩ := hLG
      rw [← hcv] at hn hQ
      exact hn (fixed_mem_cfg σ hg.1 (hg.2.2.2.2.2.2.1 hfx) _ L G hL hQ i hi')

end lead

end gprot
end github_com.hashicorp.raft

namespace EtcdGrove
namespace HraftAnt

open HraftCheck HraftSim HraftCollect HraftTrace
open github_com.hashicorp.raft github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.gprot (GNames Img imgQ srvOwn gprotN)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **A leader's crash state, read** (helper lcc): with raft's crash token in the deployment's invariant, a quarter
of raft's role at `Leader` and the client's quarter of the image `m`: the image is a candidate's at some term `t`
(stored term `t`, vote term `t`, vote for itself) whose log is the leader log of `t`, which `i` leads (a lower
bound `σ` of the protocol's state says it), with the election won as reported and the client's record of the
election write of `t`. -/
theorem ant_ldrPeek [sem : go.Semantics] (γ : GNames) (hfx : γ.cfgFixed = true) (rc : RCtx GF) (i : SID)
    (E : CoPset) (hE1 : ↑antCrN ⊆ E) (hE2 : ↑durN ⊆ E \ ↑antCrN) (hE3 : ↑gprotN ⊆ (E \ ↑antCrN) \ ↑durN)
    (m : Img) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ gprot.Inv γ ∗ roleW rc stLeader ∗ imgQ γ i m ⊢
    |={E}=> roleW rc stLeader ∗ imgQ γ i m ∗ ∃ (t : Nat) (σ : PState),
      ⌜gprot.GInv γ σ ∧ σ.leader t = some i ∧ σ.llog t = m.log ∧ m.ub = t ∧ m.vterm = t ∧ m.sc = i ∧
        t < 2 ^ 62⌝ ∗ gprot.psLb γ σ ∗ voteQuorum γ rc.hk i t ∗ rc.hk.elect.ran i t := by
  iintro ⟨#Hc, #Hd, #Hg, Hw, Hq⟩
  imod inv_acc_timeless hE1 $$ Hc with ⟨Htok, Hccl⟩
  unfold srvDurInvRaw
  imod inv_acc hE2 $$ Hd with ⟨HB, Hdcl⟩
  icases later_or.1 $$ HB with (HX | HC)
  rotate_left
  · icases HC with ⟨-, >Htok2⟩
    unfold srvCrashTok
    icombine Htok Htok2 gives %h
    exact absurd h.1 (Qp_one_add_not_le _)
  imod later_exists_except0 $$ HX with ⟨%X, HX⟩
  iunfold durBody at HX
  icases HX with ⟨>Ho, H2, H3, H4, H5, H6, H7, >Htv, H9, H10, H11, H12, >%Hp, H14, H15, H16, H17, H18, H19,
    H20, H21, H22, H23, >Him⟩
  iunfold tvOwn at Htv
  icases Htv with ⟨Htv1, %st, Hr, Hf⟩
  ihave ⟨%hst, Hw, Hr⟩ := roleW_agree rc stLeader st $$ [Hw Hr]
  · iframe Hw; unfold roleW; iexact Hr
  iunfold roleW at Hr
  subst hst
  iunfold ldrFacts at Hf
  rw [if_pos rfl]
  icases Hf with ⟨%htp, #Hl, #Hv, #HQ, #Hran⟩
  iunfold imgDur at Him
  icases Him with ⟨%m', Hq', %hm'⟩
  ihave %hmm := (show imgQ (GF := GF) γ i m' ∗ imgQ γ i m ⊢ ⌜m' = m⌝ by
    unfold imgQ; iintro ⟨H1, H2⟩; iapply ghostVar_agree $$ H1 H2) $$ [Hq' Hq]
  · iframe Hq' Hq
  subst hmm
  imod gprot.imgQ_peek γ _ hE3 i X.s m' $$ [Hg Ho Hq'] with ⟨Ho, Hq', %hpk⟩
  · iframe Hg Ho Hq'
  imod gprot.srvOwn_facts γ _ hE3 i X.s $$ [Hg Ho] with ⟨Ho, -, %hf⟩
  · iframe Hg Ho
  imod gprot.leader_now γ _ hE3 hfx i X.s $$ [Hg Ho Hl Hv] with ⟨Ho, %σ, %hσ, #Hlb⟩
  · iframe Hg Ho Hl Hv
  imod gprot.leaderIs_pos γ _ hE3 X.s.term i $$ [Hg Hl] with %hT1
  · iframe Hg Hl
  imod Hdcl $$ [Ho H2 H3 H4 H5 H6 H7 Htv1 Hr H9 H10 H11 H12 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 Hq'] with -
  · inext
    ileft
    iexists X
    ihave Htv : tvOwn γ rc i X.s.term X.tp $$ [Htv1 Hr]
    · unfold tvOwn
      iframe Htv1
      iexists stLeader
      iframe Hr
      unfold ldrFacts
      rw [if_pos rfl]
      iframe #
      ipureintro; exact htp
    ihave Him : imgDur γ i X.D $$ [Hq']
    · unfold imgDur
      iexists m'
      iframe Hq'
      ipureintro; exact hm'
    iunfold durBody
    iframe
    ipureintro; exact Hp
  imod Hccl $$ Htok with -
  imodintro
  iframe Hw Hq
  iexists X.s.term, σ
  iframe Hlb HQ Hran
  ipureintro
  obtain ⟨hg, hl, hll, hvt, hvc⟩ := hσ
  have hdt : curTermD X.D = X.s.term := by
    have h := Hp.2.2.2.1
    rw [htp] at h
    unfold termDurOk at h; unfold curTermD
    rcases h with ⟨_, h⟩ | ⟨t, h, _⟩ | ⟨h, _⟩
    · exact h
    · cases h
    · cases h
  have hvm := Hp.2.2.1
  refine ⟨hg, hl, by rw [hll, hpk.1], by rw [hm'.1, hdt], by rw [hpk.2.1, hvt], ?_, hf.2.2.2.2.2.1⟩
  rw [hm'.2]
  unfold candD
  obtain ⟨-, hvm2⟩ := hvm
  rcases hvm2 with h0 | h0 | h0
  · omega
  · omega
  · rw [h0, hvc]; rfl

end defs

end HraftAnt
end EtcdGrove
end Perennial

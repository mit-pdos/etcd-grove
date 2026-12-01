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

Proved here (no axiom, no `sorry`): `gprot.fixed_mem_cfg`, `gprot.leader_now`, `ant_ldrPeek`; (helper lcd)
`gprot.quorum_fixed`, `ant_ldrView` (the crash state against the view), `ant_leadAccept` (`sim_roleLeader`, its log
premise from the term reached: `accOk_roleLeader'`), **the leader report's acceptance** by the observer (`ant_leadObs`)
and by a sync (`ant_leadSync`), and over them the role syncs (`ant_syncGen`, `ant_syncLaw`, `ant_syncDep`,
`ant_syncWin`) and the observer (`ant_obsLaw`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerInv
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Flight
public import Dsverify.Proof.github_com.hashicorp.raft.gprot.AeBounds
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Hooks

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
      s.vterm = s.term ∧ s.vcand = i ∧ σ.term i = s.term⌝ ∗ psLb γ σ := by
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
      refine ⟨hg, hl, ?_, hveq, hc.symm, ht⟩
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

/-- (helper lcd) **An election's quorum, under a fixed configuration**: the voters `G` of `T` for `i`, a quorum of
the configuration of a prefix `L` of a leader log (`voteQuorum`'s), are servers, and more than half of them. -/
theorem quorum_fixed (E : CoPset) (hE : ↑gprotN ⊆ E) (hfx : γ.cfgFixed = true) (T : Nat) (i : SID) (L : RLog)
    (G : List SID) (hQ : isQuorumOf (cfgOfC γ.cv L) G) :
    Inv (GF := GF) γ ∗ llogPre γ (lastTerm L) L ∗ ([∗list] j ∈ G, voteIs γ j T i) ⊢
      |={E}=> ⌜(∀ j ∈ G, j ∈ γ.srvs) ∧ γ.srvs.length < 2 * G.length⌝ := by
  apply Inv_read γ E hE
  intro σ
  iintro ⟨Hb, #Hp, #Hv⟩
  unfold InvBody
  icases Hb with ⟨%hg, Hh, Hs, Hr, Hcc⟩
  iunfold llogPre at Hp
  ihave ⟨Hh, %hL⟩ := H_llog_lookup_list γ σ (lastTerm L) L (fun j => j + 1) $$ [Hh Hp]
  · iframe Hh; iexact Hp
  ihave ⟨Hh, %hV⟩ := H_vote_lookup_list γ σ T i G $$ [Hh Hv]
  · iframe Hh; iexact Hv
  isplitl [Hh Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  ipureintro
  have hs : σ.srvs = γ.srvs := hg.2.1
  have hcv : σ.cv = γ.cv := hg.2.2.2.1
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨L', b, hv⟩ := hV j hj
    rw [← hs]; exact ((PInv.votes hg.1).1 j T i L' b hv).1
  · have hsub : ∀ j ∈ σ.srvs, j ∈ cfgOfC σ.cv L := fun j hj =>
      fixed_mem_cfg σ hg.1 (hg.2.2.2.2.2.2.1 hfx) _ L G hL (by rw [hcv]; exact hQ) j hj
    have hnd : σ.srvs.Nodup := hg.1.1.2.2.1
    have hle := (List.subperm_of_subset hnd hsub).length_le
    have hq := hQ.2.2
    rw [← hcv] at hq
    rw [← hs]; omega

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
    (m : Img) (T0 : Nat) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ gprot.Inv γ ∗ roleW rc stLeader ∗ imgQ γ i m ∗
      gprot.termLb γ i T0 ⊢
    |={E}=> roleW rc stLeader ∗ imgQ γ i m ∗ ∃ (t : Nat) (σ : PState),
      ⌜gprot.GInv γ σ ∧ σ.leader t = some i ∧ σ.llog t = m.log ∧ m.ub = t ∧ m.vterm = t ∧ m.sc = i ∧
        t < 2 ^ 62 ∧ σ.term i = t ∧ 1 ≤ t ∧ T0 ≤ t⌝ ∗ gprot.psLb γ σ ∗ voteQuorum γ rc.hk i t ∗ rc.hk.elect.ran i t ∗
      gprot.termLb γ i t := by
  iintro ⟨#Hc, #Hd, #Hg, Hw, Hq, #Ht0⟩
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
  -- (helper af) the term reached, now
  imod srvOwn_termLb_le γ _ hE3 i X.s T0 $$ [Hg Ho Ht0] with ⟨Ho, %hT0⟩
  · iframe Hg Ho Ht0
  imod gprot.leaderIs_termLb γ _ hE3 X.s.term i $$ [Hg Hl] with #HtX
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
  iframe Hlb HQ Hran HtX
  ipureintro
  obtain ⟨hg, hl, hll, hvt, hvc, htm⟩ := hσ
  have hdt : curTermD X.D = X.s.term := by
    have h := Hp.2.2.2.1
    rw [htp] at h
    unfold termDurOk at h; unfold curTermD
    rcases h with ⟨_, h⟩ | ⟨t, h, _⟩ | ⟨h, _⟩
    · exact h
    · cases h
    · cases h
  have hvm := Hp.2.2.1
  refine ⟨hg, hl, by rw [hll, hpk.1], by rw [hm'.1, hdt], by rw [hpk.2.1, hvt], ?_, hf.2.2.2.2.2.1, htm, hT1, hT0⟩
  rw [hm'.2]
  unfold candD
  obtain ⟨-, hvm2⟩ := hvm
  rcases hvm2 with h0 | h0 | h0
  · omega
  · omega
  · rw [h0, hvc]; rfl

/-! ## The leader report (helper lcd) -/

/-- (helper lcd) **A leader's election write, from raft's crash state**: with a quarter of raft's role at `Leader`,
the client's record of the election write of its term (`ran`). -/
theorem ant_ldrRan [sem : go.Semantics] (γ : GNames) (rc : RCtx GF) (i : SID) (E : CoPset) (hE1 : ↑antCrN ⊆ E)
    (hE2 : ↑durN ⊆ E \ ↑antCrN) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ roleW rc stLeader ⊢
    |={E}=> roleW rc stLeader ∗ ∃ t : Nat, rc.hk.elect.ran i t := by
  iintro ⟨#Hc, #Hd, Hw⟩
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
  icases HX with ⟨H1, H2, H3, H4, H5, H6, H7, >Htv, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19,
    H20, H21, H22, H23, H24⟩
  iunfold tvOwn at Htv
  icases Htv with ⟨Htv1, %st, Hr, Hf⟩
  ihave ⟨%hst, Hw, Hr⟩ := roleW_agree rc stLeader st $$ [Hw Hr]
  · iframe Hw; unfold roleW; iexact Hr
  iunfold roleW at Hr
  subst hst
  iunfold ldrFacts at Hf
  rw [if_pos rfl]
  icases Hf with ⟨%htp, #Hl, #Hv, #HQ, #Hran⟩
  imod Hdcl $$ [H1 H2 H3 H4 H5 H6 H7 Htv1 Hr H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24] with -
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
    iunfold durBody
    iframe
  imod Hccl $$ Htok with -
  imodintro
  iframe Hw
  iexists X.s.term
  iexact Hran

/-- (helper lcd) **A leader's crash state against the tracer's view** (`ant_ldrPeek` through the image the report
protocol's invariant holds, as `ant_winView`): with a quarter of raft's role at `Leader`, the view `v` is a
candidate's at its term `T` (vote term `T`, vote for itself, log the leader log of `T`, which `i` leads), with the
election won as reported and the client's record of the election write. -/
theorem ant_ldrView [sem : go.Semantics] (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (E : CoPset)
    (hE : ↑antN ⊆ E) (hE1 : ↑antCrN ⊆ E \ ↑antN) (hE2 : ↑durN ⊆ (E \ ↑antN) \ ↑antCrN)
    (hE3 : ↑gprotN ⊆ ((E \ ↑antN) \ ↑antCrN) \ ↑durN) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (rc : RCtx GF) (v : NodeV) (T0 : Nat) :
    antInv ac ∗ inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ viewH ac.γ i v ∗
      roleW rc stLeader ∗ gprot.termLb ac.γg i T0 ⊢
    |={E}=> viewH ac.γ i v ∗ roleW rc stLeader ∗ ∃ σ : PState,
      ⌜gprot.GInv ac.γg σ ∧ σ.leader v.dur.term = some i ∧ σ.llog v.dur.term = v.dur.log ∧
        σ.term i = v.dur.term ∧ v.dur.vterm = v.dur.term ∧ v.dur.vcand = i ∧ 1 ≤ v.dur.term ∧ T0 ≤ v.dur.term⌝ ∗
      gprot.psLb ac.γg σ ∗ voteQuorum ac.γg rc.hk i v.dur.term ∗ rc.hk.elect.ran i v.dur.term ∗
      gprot.termLb ac.γg i v.dur.term := by
  iintro ⟨#Hinv, #Hc, #Hd, #Hg, Hv, Hw, #Ht0⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, HM, %hM, Harm⟩
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  ihave ⟨Hq, Hqcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ HM
  ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
  ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
  iunfold nodeInv at Hk
  icases Hk with ⟨%n, %r, %w, %Rm, Hs, Ht, Hr, Hvi, Hep, %hn, Hcs⟩
  unfold viewH
  ihave %hvv := ghostVar_agree _ _ _ _ _ $$ Hvi Hv
  imod ant_ldrPeek ac.γg hfx rc i (E \ ↑antN) hE1 hE2 hE3 (M i) T0 $$ [Hc Hd Hg Hw Hq Ht0]
    with ⟨Hw, Hq, %t, %σ, %hpk, #HlbS, #HQ, #Hran, #HtX⟩
  · iframe Hc Hd Hg Hw Hq Ht0
  ihave HM := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M j)) %(fun _ _ => rfl) Hq
  ihave Hk : nodeAt ac X k i $$ [Hs Ht Hr Hvi Hep Hcs]
  · unfold nodeAt nodeInv viewH
    iexists x
    isplitr; · ipureintro; exact hx
    iexists n, r, w, Rm
    iframe Hs Ht Hr Hvi Hep Hcs
    ipureintro; exact hn
  ihave #Hf := nodes_frame (GF := GF) ac X X k i hik hp.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl) rfl
  ihave Hnodes := Hrest $$ %(nodeAt (GF := GF) ac X) Hf Hk
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Harm Hnodes] with -
  · iexists X
    iapply (antAt_lk ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    isplitr; · ipureintro; exact hp
    unfold lkC
    iexists M
    iframe HM Harm
    ipureintro; exact hM
  have hd := (hM i hi).2
  unfold ImgD durs at hd
  rw [hvv] at hd
  obtain ⟨d1, d2, d3, d4⟩ := hd
  obtain ⟨p0, p1, p2, p3, p4, p5, -, p7, p8, p9⟩ := hpk
  have hT : v.dur.term = t := d2.symm.trans p3
  subst hT
  imodintro
  iframe Hv Hw
  iexists σ
  iframe HlbS HQ Hran HtX
  ipureintro
  exact ⟨p0, p1, p2.trans d1, p7, d3.symm.trans p4, d4.symm.trans p5, p8, p9⟩

/-- (helper lcd) **role leader with a premise stable from a lower bound**: `accOk_roleLeader`'s log premise from
the leader's term reached (`Sim`'s term bound, `ICurrent`, `Sim`'s log). -/
theorem accOk_roleLeader' (h : sim_roleLeader.law) (cfg : HraftCheck.Config) (i : SID) (v : NodeV) (Q : List SID)
    (hann : v.ann = none) (hrole : v.role = candidate) (hQ : Q.Nodup) (hQi : ∀ j ∈ Q, j ≠ i) :
    AccOk cfg i v (atNode (nameOf i) (evRole leader)) { v with role := leader, xfer := false }
      (.ready (nameOf i) :: .vote (nameOf i) v.dur.term (nameOf i) ::
        Q.map (fun j => .fact (grantFactOf j i v.dur.term)))
      [.leader (nameOf i) v.dur.term]
      (fun σ => σ.leader v.dur.term = some i ∧ v.dur.term ≤ σ.term i ∧ i ∈ σ.srvs ∧
        (∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1)) := by
  intro S σ V hS hP hR hi hV htok hA
  have hle := (hS.term i hi).1
  rw [hV] at hle
  have ht : σ.term i = v.dur.term := by have := hA.2.1; omega
  have hcur := (gprot.PInv.current hP) i hi (by rw [ht]; exact hA.1)
  have hlog := hS.log i hi
  rw [hV] at hlog
  exact accOk_roleLeader h cfg i v Q hann hrole hQ hQi S σ V hS hP hR hi hV htok
    ⟨hA.1, by rw [← ht, ← hcur, hlog], hA.2.2.2.1, hA.2.2.2.2⟩

theorem aStableT_roleLeader' (i : SID) (v : NodeV) (Q : List SID) :
    AStableT i v (fun σ => σ.leader v.dur.term = some i ∧ v.dur.term ≤ σ.term i ∧ i ∈ σ.srvs ∧
      (∀ j ∈ Q, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * (Q.length + 1)) := by
  intro σ σ' h hg _ _
  obtain ⟨hs, _, hl, _, _, _, _, _, _, ht, _⟩ := hg
  refine ⟨hl _ _ h.1, ?_, by rw [hs]; exact h.2.2.1, fun j hj => by rw [hs]; exact h.2.2.2.1 j hj,
    by rw [hs]; exact h.2.2.2.2⟩
  have h1 := ht i h.2.2.1
  have := h.2.1
  omega

/-- The tokens of a view made leader: its leadership, and the vote's of the view. -/
theorem viewToks_lead (i : SID) (v : NodeV) (t : Tok) (ht : t ∈ viewToks i { v with role := leader, xfer := false }) :
    t = Tok.leader (nameOf i) (v.dur.term : Int) ∨ t ∈ viewToks i v := by
  have hc : ({ v with role := leader, xfer := false } : NodeV).role = leader := rfl
  unfold viewToks at ht ⊢
  rw [if_pos hc] at ht
  rcases List.mem_append.1 ht with h | h
  · exact Or.inl (List.mem_singleton.1 h)
  · exact Or.inr (List.mem_append_right _ h)

theorem ent_of_eq {P Q : IProp GF} (h : P = Q) : P ⊢ Q := by subst h; exact .rfl

/-- (helper tn) A view made leader holds its leadership's token. -/
theorem ldTok_lead (γ : AntNames) (i : SID) (v : NodeV) :
    tokSet (GF := GF) γ (viewToks i { v with role := leader, xfer := false }) ⊢ ldTok γ i := by
  have hc : ({ v with role := leader, xfer := false } : NodeV).role = leader := rfl
  have hm : Tok.leader (nameOf i) (v.dur.term : Int) ∈ viewToks i { v with role := leader, xfer := false } := by
    unfold viewToks; rw [if_pos hc]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  unfold tokSet ldTok
  iintro #H
  iexists v.dur.term
  iapply H; ipureintro; exact hm

/-- (helper lcd) **The grants of an election as tokens**: the voters other than `i` reported their grant
(`voteAnn`, the tracer's response tokens). -/
theorem grants_tok (γ : AntNames) (hk : RaftHooks GF) (hresp : hk.net.resp = fun j m ok _ => respTok γ j m ok)
    (i : SID) (T : Nat) (G : List SID) (hnd : G.Nodup) :
    ([∗list] j ∈ G, voteAnn hk i T j) ⊢ tokSet γ ((G.erase i).map (fun j => Tok.fact (grantFactOf j i T))) := by
  iintro #HG
  unfold tokSet
  iintro !> %t %ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  have hm := (hnd.mem_erase_iff).1 hj
  ihave #Hj := BigSepL.bigSepL_mem (Φ := fun j => voteAnn (GF := GF) hk i T j) hm.2 $$ HG
  iunfold voteAnn at Hj
  icases Hj with (%he | ⟨%li, %lt, %rt, #Hr⟩)
  · exact absurd he hm.1
  · simp only [respAnn]
    icases Hr with ⟨-, #Hr⟩
    iapply ent_of_eq (by rw [hresp]; try rfl : hk.net.resp j (.rv i T li lt) true rt = tokF γ (.fact (grantFactOf j i T)))
    iexact Hr

theorem lead_masks : (↑antN : CoPset) ⊆ ⊤ \ ↑stateN ∧ (↑antCrN : CoPset) ⊆ (⊤ \ ↑stateN) \ ↑antN ∧
    (↑durN : CoPset) ⊆ ((⊤ \ ↑stateN) \ ↑antN) \ ↑antCrN ∧
    (↑gprotN : CoPset) ⊆ (((⊤ \ ↑stateN) \ ↑antN) \ ↑antCrN) \ ↑durN ∧
    (↑antCrN : CoPset) ⊆ ⊤ \ ↑stateN ∧ (↑durN : CoPset) ⊆ (⊤ \ ↑stateN) \ ↑antCrN ∧
    (↑stateN : CoPset) ⊆ ⊤ := by
  unfold antN antCrN durN stateN raftN gprotN
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, CoPset.subseteq_top⟩ <;> solve_ndisj

theorem lead_masksT : (↑antN : CoPset) ⊆ ⊤ ∧ (↑antCrN : CoPset) ⊆ ⊤ \ ↑antN ∧
    (↑durN : CoPset) ⊆ (⊤ \ ↑antN) \ ↑antCrN ∧ (↑gprotN : CoPset) ⊆ ((⊤ \ ↑antN) \ ↑antCrN) \ ↑durN := by
  unfold antN antCrN durN raftN gprotN
  refine ⟨CoPset.subseteq_top, ?_, ?_, ?_⟩ <;> solve_ndisj

/-- (helper lcd) **The leader read's election write** (a sync's peek, at a read of `Leader`): the flag is synced. -/
theorem ant_ldrOr [sem : go.Semantics] (γ : GNames) (rc : RCtx GF) (i : SID) {γn : AntNames} {γg' : GNames} (γd : RoleD) (hel : ElAt rc i γn γg' γd)
    (st : w32) :
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw γ rc i ∗ ghostVar rc.dur.role (1 : Qp).half.half st ⊢
    |={⊤ \ ↑stateN}=> ghostVar rc.dur.role (1 : Qp).half.half st ∗ (⌜st ≠ stLeader⌝ ∨ synW γd) := by
  obtain ⟨-, -, -, -, m1, m2, -⟩ := lead_masks
  iintro ⟨#Hc, #Hd, Hw⟩
  by_cases h : st = stLeader
  · subst h
    imod ant_ldrRan γ rc i (⊤ \ ↑stateN) m1 m2 $$ [Hc Hd Hw] with ⟨Hw, %t, #Hran⟩
    · iframe Hc Hd; unfold roleW; iexact Hw
    imodintro
    unfold roleW
    iframe Hw
    iright
    iapply ent_of_eq (hel.ran t)
    iexact Hran
  · imodintro; iframe Hw; ileft; ipureintro; exact h

/-- (helper lcd) **The `state` cell opened**: its quarter of raft's role and the mirror's half, at its value. -/
theorem stateCell_mir [sem : go.Semantics] (r : Loc) (rc : RCtx GF) (nm : RNames) (i : SID) {γn : AntNames} {γg' : GNames} (γd : RoleD) (hel : ElAt rc i γn γg' γd)
    (P Q : IProp GF)
    (h : ∀ st : w32, ghostVar rc.dur.role (1 : Qp).half.half st ∗ ghostVar (mirN γd) (1 : Qp).half st ∗ P ⊢
      |={⊤ \ ↑stateN}=> ghostVar rc.dur.role (1 : Qp).half.half st ∗ ghostVar (mirN γd) (1 : Qp).half st ∗ Q) :
    stateCell r { rc with names := nm } i ∗ P ⊢ |={⊤}=> Q := by
  iintro ⟨#Hc, HP⟩
  unfold stateCell
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hc with ⟨HS, Hclose⟩
  imod later_exists_except0 $$ HS with ⟨%st, HS⟩
  icases HS with ⟨Hpt, >Hr, Hm, Hpur, Hco⟩
  ihave Hm : ▷ antRoleS γd st $$ [Hm]
  · rw [← hel.role st]; iexact Hm
  unfold antRoleS
  icases Hm with ⟨>%hst, >Hm⟩
  imod h st $$ [Hr Hm HP] with ⟨Hr, Hm, HQ⟩
  · iframe
  ihave Hm : ({ rc with names := nm } : RCtx GF).hk.elect.role i st $$ [Hm]
  · iapply ent_of_eq (hel.role st).symm
    unfold antRoleS
    iframe Hm
    ipureintro; exact hst
  imod Hclose $$ [Hpt Hr Hm Hpur Hco] with -
  · inext
    iexists st
    iframe
  imodintro
  iexact HQ

/-- (helper lcd) **The leader report's acceptance** from the view's facts (`ant_ldrView`): the role reported a
candidate's, the view a candidate's at its term `T` which `i` leads (`σ`), the election's quorum: `sim_roleLeader`
(its log premise from the term reached, `accOk_roleLeader'`), with the quorum's voters but `i` as the grants (the
tracer's response tokens), all servers in a fixed configuration (`quorum_fixed`). -/
theorem ant_leadAccept (ac : AntCtx GF) (hfx : ac.γg.cfgFixed = true) (i : SID) (rc : RCtx GF)
    (hresp : rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (v : NodeV) (σ : PState)
    (hann : v.ann = none) (hrole : v.role = candidate)
    (hσ : gprot.GInv ac.γg σ ∧ σ.leader v.dur.term = some i ∧ σ.term i = v.dur.term ∧ v.dur.vterm = v.dur.term ∧
      v.dur.vcand = i ∧ 1 ≤ v.dur.term) :
    gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ tokSet ac.γ (viewToks i v) ∗ gprot.psLb ac.γg σ ∗
      voteQuorum ac.γg rc.hk i v.dur.term ⊢
    |={⊤}=> ∃ (toks nt : List Tok) (A : PState → Prop) (c : CpIO) (σ1 : PState),
      ⌜AccOkC ac.cfg i v (atNode (nameOf i) (evRoleV leader)) { v with role := leader, xfer := false } toks nt A c.1 ∧
        AStableT i v A ∧ A σ1 ∧ CpOk (atNode (nameOf i) (evRoleV leader)) c ∧
        ({ v with role := leader, xfer := false } : NodeV).dur = v.dur⌝ ∗
      tokSet ac.γ toks ∗ cpTkO ac.γ c.1 ∗ gprot.psLb ac.γg σ1 ∗
      (tokSet ac.γ nt -∗ cpOut ac.γ c -∗ tokSet ac.γ (viewToks i { v with role := leader, xfer := false })) := by
  obtain ⟨hg, hl, htm, hvt, hvc, hT1⟩ := hσ
  iintro ⟨#Hg, #Hrd, #Hvt, #Hlb, #HQ⟩
  iunfold voteQuorum at HQ
  icases HQ with ⟨%L, %G, %hQ, #Hp, #HG⟩
  icases (BigSepL.bigSepL_sep_eqv).1 $$ HG with ⟨#Hvotes, #Hanns⟩
  imod gprot.quorum_fixed ac.γg ⊤ CoPset.subseteq_top hfx v.dur.term i L G hQ $$ [Hg Hp Hvotes] with %hG
  · iframe Hg Hp Hvotes
  ihave #Hgr := grants_tok ac.γ rc.hk hresp i v.dur.term G hQ.1 $$ Hanns
  have hs : σ.srvs = ac.γg.srvs := hg.2.1
  have hi : i ∈ σ.srvs := (hg.1.2.1.1 v.dur.term i hl).1
  have hne : i ≠ [] := hg.2.2.2.2.2.1 i (by rw [← hs]; exact hi)
  have hQnd : (G.erase i).Nodup := hQ.1.erase i
  have hQi : ∀ j ∈ G.erase i, j ≠ i := fun j hj => ((hQ.1.mem_erase_iff).1 hj).1
  have hQs : ∀ j ∈ G.erase i, j ∈ σ.srvs := fun j hj => by
    rw [hs]; exact hG.1 j ((hQ.1.mem_erase_iff).1 hj).2
  have hlen : G.length ≤ (G.erase i).length + 1 := by
    by_cases hm : i ∈ G
    · rw [List.length_erase_of_mem hm]; have := List.length_pos_of_mem hm; omega
    · rw [List.erase_of_not_mem hm]; omega
  have hlen' : σ.srvs.length < 2 * ((G.erase i).length + 1) := by rw [hs]; have := hG.2; omega
  have hvm : Tok.vote (nameOf i) (v.dur.term : Int) (nameOf i) ∈ viewToks i v := by
    unfold viewToks
    apply List.mem_append_right
    rw [if_pos ⟨hvt, by omega, by rw [hvc]; exact hne⟩, hvc]
    exact List.mem_singleton_self _
  imodintro
  iexists (.ready (nameOf i) :: .vote (nameOf i) v.dur.term (nameOf i) ::
      (G.erase i).map (fun j => .fact (grantFactOf j i v.dur.term))),
    [.leader (nameOf i) v.dur.term],
    (fun σ => σ.leader v.dur.term = some i ∧ v.dur.term ≤ σ.term i ∧ i ∈ σ.srvs ∧
      (∀ j ∈ G.erase i, j ∈ σ.srvs) ∧ σ.srvs.length < 2 * ((G.erase i).length + 1)), cpNone, σ
  isplitr
  · ipureintro
    refine ⟨?_, aStableT_roleLeader' i v (G.erase i), ⟨hl, by omega, hi, hQs, hlen'⟩, ?_, rfl⟩
    · rw [evRoleV_eq]
      exact (accOk_roleLeader' simLaws.roleLeader ac.cfg i v (G.erase i) hann hrole hQnd hQi).c _
    · have hk : (atNode (nameOf i) (evRoleV leader)).kind = [] := rfl
      have he : (atNode (nameOf i) (evRoleV leader)).e = go!"role" := rfl
      exact cpOk_none (by rw [hk]; decide) (by rw [he]; decide) (by rw [he]; decide)
  isplitr
  · unfold tokSet
    iintro !> %t %ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · iexact Hrd
    · iapply Hvt
      ipureintro; exact hvm
    · iapply Hgr
      ipureintro; exact ht
  isplitr
  · simp only [cpNone, cpTkO]; itrivial
  isplitr
  · iexact Hlb
  iintro #Hnt -
  unfold tokSet
  iintro !> %t %ht
  rcases viewToks_lead i v t ht with rfl | h
  · iapply Hnt
    ipureintro; simp
  · iapply Hvt
    ipureintro; exact h

/-- (helper af) A view made leader holds its leadership's token, of the view's term. -/
theorem ldAt_lead (γ : AntNames) (γg : GNames) (i : SID) (v : NodeV) :
    tokSet (GF := GF) γ (viewToks i { v with role := leader, xfer := false }) ∗ gprot.termLb γg i v.dur.term ⊢
      ldAt γ γg i v.dur.term := by
  have hc : ({ v with role := leader, xfer := false } : NodeV).role = leader := rfl
  have hm : Tok.leader (nameOf i) (v.dur.term : Int) ∈ viewToks i { v with role := leader, xfer := false } := by
    unfold viewToks; rw [if_pos hc]; exact List.mem_append_left _ (List.mem_singleton.2 rfl)
  unfold tokSet ldAt
  iintro ⟨#H, #Ht⟩
  iframe Ht
  iapply H; ipureintro; exact hm

/-- (helper lcd) **An observer's leader report, accepted** (`RepAccL`): with its quarter of raft's role at `Leader`
and the observation of the change (`due`), the view is a candidate's at the term `i` leads (`ant_ldrView`), whose
election write the client saw (`ran`: synced), so the role reported is `candidate` (`roleSI_obsLead`); the role
reported moved to `leader` and the observation settled (`roleSI_setObs`); (helper af) the report's term at least the
change's `T` (`roleSI_obsLead`'s term reached, against the crash state). -/
theorem ant_leadObs [sem : go.Semantics] (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (rc : RCtx GF) (hresp : rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok)
    (hel : ElAt rc i ac.γ ac.γg γd) (old : Str) (hold : old ≠ leader) (opn : Bool) (pin st0 : w32) (kd T lt : Nat) :
    RepAccL ac γr i (evRoleV leader) (fun v => { v with role := leader, xfer := false })
      iprop(roleQ γr i old ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleW rc stLeader ∗
        ghostVar (pndN γd) (1 : Qp).half ((some (st0, stLeader, kd), T) : PendV) ∗ antInv ac ∗
        inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗
        inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ∗ (⌜kd ≠ 1⌝ ∨ flTok (ac.γ.flo i)))
      (fun v => iprop(⌜({ v with role := leader, xfer := false } : NodeV).ann = none⌝ ∗
        roleG γr i ({ v with role := leader, xfer := false } : NodeV).role ∗
        tokSet ac.γ (viewToks i { v with role := leader, xfer := false }) ∗
        (roleQ γr i leader ∗ (∃ lt' : Nat, ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗
            ldAt ac.γ ac.γg i lt' ∗ ⌜T ≤ lt'⌝) ∗ roleW rc stLeader ∗
          ghostVar (pndN γd) (1 : Qp).half ((some (st0, stLeader, 2), T) : PendV)))) := by
  obtain ⟨m0, m1, m2, m3⟩ := lead_masksT
  obtain ⟨c1, c2, -⟩ := srvV_masks
  intro v
  iintro ⟨%hann, Hrole, #Hvt, Hv, Hq, Hx, Hw, Hd, #Hinv, #Hcr, #Hdi, #Hg, #Hrd, #Hsi, HP⟩
  imod ant_ldrRan ac.γg rc i ⊤ c1 c2 $$ [Hcr Hdi Hw] with ⟨Hw, %t, #Hran⟩
  · iframe Hcr Hdi Hw
  ihave #Hsw : synW γd $$ [Hran]
  · iapply ent_of_eq (hel.ran t); iexact Hran
  imod roleSI_obsLead ac.γ ac.γg γr γo γd rc i opn pin st0 kd T lt old hold ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hsi Hx Hd Hq Hsw] with ⟨Hx, Hd, Hq, %hc, #HtT⟩
  · iframe Hsi Hx Hd Hq Hsw
  imod ant_ldrView ac γa hlk hfx ⊤ m0 m1 m2 m3 k i hik rc v T $$ [Hinv Hcr Hdi Hg Hv Hw HtT]
    with ⟨Hv, Hw, %σ, %hσ, #Hlb, #HQ, -, #HtV⟩
  · iframe Hinv Hcr Hdi Hg Hv Hw HtT
  ihave ⟨%hvr, Hrole, Hq⟩ := roleGQ_agree γr i v.role old $$ [Hrole Hq]
  · iframe
  obtain ⟨p0, p1, -, p3, p4, p5, p6, p7⟩ := hσ
  imod ant_leadAccept ac hfx i rc hresp v σ hann (hvr.trans hc) ⟨p0, p1, p3, p4, p5, p6⟩ $$ [Hg Hrd Hvt Hlb HQ]
    with ⟨%toks, %nt, %A, %c, %σ1, %hacc, #Hts, Hcin, #Hlb1, Hpost⟩
  · iframe Hg Hrd Hvt Hlb HQ
  imod roleSI_setObs ac.γ ac.γg γr γo γd rc i opn pin stLeader st0 kd T lt v.dur.term v.role old
    $$ [Hsi Hx Hw Hd Hrole Hq HP] with ⟨Hx, Hw, Hd, Hrole, Hq⟩
  · iframe Hsi Hx Hw Hd Hrole Hq HP
  imodintro
  iexists toks, nt, A, c, σ1
  iframe Hts Hcin Hlb1 Hv
  isplitr
  · ipureintro; exact hacc
  iintro Hnt Hout
  ihave #Hvt' := Hpost $$ Hnt Hout
  ihave #Hld := ldAt_lead ac.γ ac.γg i v $$ [Hvt' HtV]
  · iframe Hvt' HtV
  dsimp only
  iframe Hvt' Hw Hd
  rw [roleNameV_stLeader]
  iframe Hrole Hq
  isplitr
  · ipureintro; exact hann
  iexists v.dur.term
  iframe Hx Hld
  ipureintro; exact p7

/-- (helper lcd) **A sync's leader report, accepted** (`RepAccL`): its read of `Leader` frozen (`f`: the change
to `Leader` awaits its observer, which the sync's holding of `roleMu` blocks), the mirror is still at `Leader`, so the
`state` cell's quarter is at `Leader` (`stateCell_mir`, `roleSI_frozen`), which reads raft's crash state against the
view (`ant_ldrView`); the role reported `candidate` (the read's); the role reported moved to `leader`, the sync's
window closed (`roleSI_setSync`); (helper af) the report's term at least the frozen change's `q`. -/
theorem ant_leadSync [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γr : SID → GName) (γo : GName) (γd : RoleD) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) (rc : RCtx GF) (hresp : rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok)
    (hel : ElAt rc i ac.γ ac.γg γd) (opn : Bool) (pin : w32) (q lt : Nat) (hp : opn = true → pin = stLeader) :
    RepAccL ac γr i (evRoleV leader) (fun v => { v with role := leader, xfer := false })
      iprop(roleQ γr i candidate ∗ ghostVar γo (1 : Qp).half ((opn, pin, some (stLeader, true, q), lt) : SyncRec) ∗
        (∃ (r : Loc) (nm : RNames), stateCell r { rc with names := nm } i) ∗ antInv ac ∗
        inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗
        inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ∗ flTok (ac.γ.fls i))
      (fun v => iprop(⌜({ v with role := leader, xfer := false } : NodeV).ann = none⌝ ∗
        roleG γr i ({ v with role := leader, xfer := false } : NodeV).role ∗
        tokSet ac.γ (viewToks i { v with role := leader, xfer := false }) ∗
        (roleQ γr i leader ∗ ∃ lt' : Nat, ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗
          ldAt ac.γ ac.γg i lt'))) := by
  obtain ⟨m0, m1, m2, m3, -, -, -⟩ := lead_masks
  intro v
  iintro ⟨%hann, Hrole, #Hvt, Hv, Hq, Hx, #Hcell, #Hinv, #Hcr, #Hdi, #Hg, #Hrd, #Hsi, Hft⟩
  icases Hcell with ⟨%r, %nm, #Hcell⟩
  ihave ⟨%hvr, Hrole, Hq⟩ := roleGQ_agree γr i v.role candidate $$ [Hrole Hq]
  · iframe
  imod stateCell_mir r rc nm i γd hel
    iprop(ghostVar γo (1 : Qp).half ((opn, pin, some (stLeader, true, q), lt) : SyncRec) ∗
      viewH ac.γ i v ∗ (inv roleRN (roleSI ac.γ ac.γg γr γo γd rc i) ∗ antInv ac ∗ inv antCrN (srvCrashTok rc) ∗
        srvDurInvRaw ac.γg rc i ∗ gprot.Inv ac.γg))
    iprop(ghostVar γo (1 : Qp).half ((opn, pin, some (stLeader, true, q), lt) : SyncRec) ∗ viewH ac.γ i v ∗
      ∃ σ : PState,
      ⌜gprot.GInv ac.γg σ ∧ σ.leader v.dur.term = some i ∧ σ.llog v.dur.term = v.dur.log ∧
        σ.term i = v.dur.term ∧ v.dur.vterm = v.dur.term ∧ v.dur.vcand = i ∧ 1 ≤ v.dur.term ∧ q ≤ v.dur.term⌝ ∗
      gprot.psLb ac.γg σ ∗ voteQuorum ac.γg rc.hk i v.dur.term ∗ gprot.termLb ac.γg i v.dur.term)
    (fun st => by
      iintro ⟨Hc, Hm, Hx, Hv, #Hsi, #Hinv, #Hcr, #Hdi, #Hg⟩
      imod roleSI_frozen ac.γ ac.γg γr γo γd rc i opn pin stLeader st q lt (⊤ \ ↑stateN) roleRN_stateN $$ [Hsi Hx Hm]
        with ⟨Hx, Hm, %hst, #Hq⟩
      · iframe Hsi Hx Hm
      subst hst
      ihave #HtQ : gprot.termLb ac.γg i q $$ []
      · icases Hq with (%h | #H)
        · exact absurd rfl h
        · iexact H
      imod ant_ldrView ac γa hlk hfx (⊤ \ ↑stateN) m0 m1 m2 m3 k i hik rc v q $$ [Hinv Hcr Hdi Hg Hv Hc HtQ]
        with ⟨Hv, Hc, %σ, %hσ, #Hlb, #HQ, -, #HtV⟩
      · iframe Hinv Hcr Hdi Hg Hv HtQ; unfold roleW; iexact Hc
      imodintro
      unfold roleW
      iframe Hc Hm Hx Hv
      iexists σ
      iframe Hlb HQ HtV
      ipureintro; exact hσ) $$ [Hcell Hx Hv] with ⟨Hx, Hv, %σ, %hσ, #Hlb, #HQ, #HtV⟩
  · iframe Hcell Hx Hv Hsi Hinv Hcr Hdi Hg
  obtain ⟨p0, p1, -, p3, p4, p5, p6, p7⟩ := hσ
  imod ant_leadAccept ac hfx i rc hresp v σ hann hvr ⟨p0, p1, p3, p4, p5, p6⟩ $$ [Hg Hrd Hvt Hlb HQ]
    with ⟨%toks, %nt, %A, %c, %σ1, %hacc, #Hts, Hcin, #Hlb1, Hpost⟩
  · iframe Hg Hrd Hvt Hlb HQ
  imod roleSI_setSync ac.γ ac.γg γr γo γd rc i opn pin stLeader true q lt v.dur.term v.role candidate hp
    (fun _ _ => p7) $$ [Hsi Hx Hrole Hq Hft] with ⟨Hx, Hrole, Hq⟩
  · iframe Hsi Hx Hrole Hq Hft
  imodintro
  iexists toks, nt, A, c, σ1
  iframe Hts Hcin Hlb1 Hv
  isplitr
  · ipureintro; exact hacc
  iintro Hnt Hout
  ihave #Hvt' := Hpost $$ Hnt Hout
  ihave #Hld := ldAt_lead ac.γ ac.γg i v $$ [Hvt' HtV]
  · iframe Hvt' HtV
  dsimp only
  iframe Hvt'
  rw [roleNameV_stLeader]
  iframe Hrole Hq
  isplitr
  · ipureintro; exact hann
  iexists v.dur.term
  iframe Hx Hld


/-! ## The role syncs and the observer (helper rp; helper lcd: over the role protocol, the leader reports proved) -/

/-- **A role sync, generically** (`syncStep tc Q`, for the tracer of node `i` over the deployment's sink, `roleMu`'s
ghost `antRoleR` and the hooks `antElect`): at the peek, the caller's `Pre` read against the role (`hpk`: the `state`
cell's half lent), the sync record in its window and the flag synced (`roleSI_peek`; at a read of `Leader`, raft's
crash state says the flag is already set, `ant_ldrOr`); a follower or candidate report accepted (`antV_roleOther`,
`roleSI_setSync`), a leader report by `ant_leadSync`, no report closing the window (`roleSI_close`); then the caller's
finish `hfin` (the role reported is the role read; the flag synced), e.g. a deposit. Every role report fits. -/
theorem ant_syncGenE [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac)
    (Pre Q : IProp GF) (Pre' : w32 → IProp GF) (oe : Option (Nat × Nat × Nat × Nat))
    (hpk : ∀ st : w32, Pre ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st ⊢
      Pre' st ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st)
    (hfin : ∀ (st : w32) (opn : Bool) (pin : w32) (lt : Nat) (role : Str), (opn = true → pin = st) →
      role = roleNameV (uint.nat st) →
      inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗ synW γd ∗ Pre' st ∗ pkOut ac.γ i oe st ∗ roleQ γr i role ∗
        ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ⊢
        |={⊤}=> roleQ γr i role ∗
          (∃ (opn' : Bool) (pin' : w32), ghostVar γo (1 : Qp).half ((opn', pin', none, lt) : SyncRec)) ∗ Q) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ pvRdO ac.γ i oe ∗ Pre ⊢
      syncStep tc Q := by
  have hn : (antSCV ac γa γr k i).name.length ≤ 68 := by
    show (nameOf i).length ≤ 68
    have := nameOf_len i
    have := hsz.2.1 i (List.mem_of_getElem? hik)
    omega
  have hfit : ∀ (role : Str), role.length ≤ 32 → ∀ r : Nat,
      repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role)) :=
    fun role hr r => repFits_role _ _ _ hn hr
  iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, #Hcr, #Hdi, #Hoe, HPre⟩
  unfold syncStep roleStep1
  rw [hsc, hrR, hi]
  simp only [hel.role]
  iintro %old Hold #Hex #Hreg %st ⟨Hmir, Hc⟩
  unfold antRoleR antRoleS
  icases Hold with ⟨Hq, ⟨%opn0, %pin0, %lt0, Hx, #Hlo⟩⟩
  icases Hmir with ⟨%hst, Hm⟩
  ihave ⟨HP, Hc⟩ := hpk st $$ [HPre Hc]
  · iframe
  imod ant_ldrOr ac.γg tc.rc i γd hel st $$ [Hcr Hdi Hc] with ⟨Hc, Hor⟩
  · iframe Hcr Hdi Hc
  imod roleSI_peek ac.γ ac.γg γr γo γd tc.rc i opn0 pin0 lt0 old st oe $$ [Hsi Hq Hx Hc Hm Hreg Hor Hoe]
    with ⟨Hq, Hc, Hm, #Hsw, #Hpk, Hpm, %opn, %pin, %f, %q, Hx, %hpf⟩
  · iframe Hsi Hq Hx Hc Hm Hreg Hor Hoe
  obtain ⟨hp, hlead⟩ := hpf
  ihave #Hsc : (∃ (r : Loc) (nm : RNames), stateCell r { tc.rc with names := nm } i) $$ []
  · icases Hex with ⟨%r0, %nm, #Hr⟩
    iexists r0, nm
    iapply (isRaft_stateCell r0 tc.γ { tc.rc with names := nm } i)
    iexact Hr
  imodintro
  iframe Hc
  isplitl [Hm]
  · iframe Hm; ipureintro; exact hst
  -- (#68 H2b, helper ia: §12.8.f T-6, T-7) the sync's flush (its window's permit): no TimeoutNow answer left to report
  -- (a sent one is reported and its flight ended first), or one answered, not sent, whose window read `Candidate`
  iexists flTok (ac.γ.fls i)
  isplitl [Hpm]
  · iapply ant_flushTa ac γa hlk tc i (List.mem_of_getElem? hik) hcell
    iframe Hinv
    iintro %a %ha Hta
    iapply roleSI_fsFlush ac.γ ac.γg γr γo γd tc.rc i _ roleRN_top a ha
    iframe Hsi Hpm Hta
  iintro Hft
  isplit
  · iintro %heq
    imod roleSI_close ac.γ ac.γg γr γo γd tc.rc i opn pin st f q lt0 old heq $$ [Hsi Hx Hq Hft] with ⟨Hx, Hq⟩
    · iframe Hsi Hx Hq Hft
    imod hfin st opn pin lt0 old hp heq $$ [Hsi Hsw HP Hpk Hq Hx] with ⟨Hq, ⟨%opn', %pin', Hx⟩, HQ⟩
    · iframe Hsi Hsw HP Hpk Hq Hx
    imodintro
    iframe Hq HQ
    iexists opn', pin', lt0
    iframe Hx Hlo
  iintro %hne %r
  rw [antSCV_R]
  have h3 : uint.nat st = 0 ∨ uint.nat st = 1 ∨ uint.nat st = 2 := by omega
  rcases h3 with h | h | h
  · have hr : follower = roleNameV (uint.nat st) := by rw [h]; rfl
    rw [h, roleNameV_0]
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old follower (Or.inl rfl)
      iprop(inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
        ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt0) : SyncRec) ∗ flTok (ac.γ.fls i))
      (ghostVar γo (1 : Qp).half ((opn, pin, none, lt0) : SyncRec))
      (fun a => by
        iintro ⟨⟨#Hsi, Hx, Hft⟩, Hg, Hq⟩
        imod roleSI_setSync ac.γ ac.γg γr γo γd tc.rc i opn pin st f q lt0 lt0 a old hp
          (fun _ hs => absurd h (by rw [hs]; unfold stLeader; word)) $$ [Hsi Hx Hg Hq Hft] with ⟨Hx, Hg, Hq⟩
        · iframe Hsi Hx Hg Hq Hft
        rw [hr]
        iframe)
      _ r (hfit _ (by decide) r) γo γd tc.rc
    iframe Hinv Hg Hrd Hq Hsi Hx Hft
    iintro %r' HR Hro HK
    imod hfin st opn pin lt0 follower hp hr $$ [Hsi Hsw HP Hpk Hro HK] with ⟨Hro, ⟨%opn', %pin', Hx⟩, HQ⟩
    · iframe Hsi Hsw HP Hpk Hro HK
    imodintro
    iframe HR Hro HQ
    iexists opn', pin', lt0
    iframe Hx
    ileft; ipureintro; unfold follower leader; decide
  · have hr : candidate = roleNameV (uint.nat st) := by rw [h]; rfl
    rw [h, roleNameV_1]
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old candidate (Or.inr rfl)
      iprop(inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
        ghostVar γo (1 : Qp).half ((opn, pin, some (st, f, q), lt0) : SyncRec) ∗ flTok (ac.γ.fls i))
      (ghostVar γo (1 : Qp).half ((opn, pin, none, lt0) : SyncRec))
      (fun a => by
        iintro ⟨⟨#Hsi, Hx, Hft⟩, Hg, Hq⟩
        imod roleSI_setSync ac.γ ac.γg γr γo γd tc.rc i opn pin st f q lt0 lt0 a old hp
          (fun _ hs => absurd h (by rw [hs]; unfold stLeader; word)) $$ [Hsi Hx Hg Hq Hft] with ⟨Hx, Hg, Hq⟩
        · iframe Hsi Hx Hg Hq Hft
        rw [hr]
        iframe)
      _ r (hfit _ (by decide) r) γo γd tc.rc
    iframe Hinv Hg Hrd Hq Hsi Hx Hft
    iintro %r' HR Hro HK
    imod hfin st opn pin lt0 candidate hp hr $$ [Hsi Hsw HP Hpk Hro HK] with ⟨Hro, ⟨%opn', %pin', Hx⟩, HQ⟩
    · iframe Hsi Hsw HP Hpk Hro HK
    imodintro
    iframe HR Hro HQ
    iexists opn', pin', lt0
    iframe Hx
    ileft; ipureintro; unfold candidate leader; decide
  · have hst2 : st = stLeader := by unfold stLeader; word
    subst hst2
    have hr : leader = roleNameV (uint.nat stLeader) := roleNameV_stLeader.symm
    rw [roleNameV_stLeader] at hne ⊢
    obtain ⟨hf, hold⟩ := hlead rfl hne
    subst hf hold
    iapply antV_reportKeepLX ac hs hL hE' γa γr k i hik hk (evRoleV leader)
      (fun v => { v with role := leader, xfer := false }) (by show go!"role" ≠ go!"boot"; decide) _
      iprop(roleQ γr i leader ∗ ∃ lt' : Nat, ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗
        ldAt ac.γ ac.γg i lt')
      (ant_leadSync ac γa hlk hfx γr γo γd k i hik tc.rc hresp hel opn pin q lt0 hp) r (hfit _ (by decide) r)
    iframe Hinv Hg Hrd Hq Hx Hsi Hcr Hdi Hsc Hft
    iintro %r' %v Hb Hxv ⟨Hro, %lt', HK, #Hld⟩
    -- (#68 H2b, helper ib: §12.8.f M-7) the leader report clears `xfer` (the role reported `leader`: the token `false`)
    imod roleSI_xmClearR ac.γ ac.γg γr γo γd tc.rc i ⊤ (fun _ _ => CoPset.mem_full) v.xfer v.tnIn (1 : Qp).half.half
      leader (by unfold leader candidate; decide) $$ [Hro Hxv] with ⟨Hro, Hxv⟩
    · unfold roleQ; iframe Hsi Hro Hxv
    ihave Hro : roleQ γr i leader $$ [Hro]
    · unfold roleQ; iexact Hro
    ihave HR := Hb $$ Hxv
    imod hfin stLeader opn pin lt' leader hp hr $$ [Hsi Hsw HP Hpk Hro HK] with ⟨Hro, ⟨%opn', %pin', Hx⟩, HQ⟩
    · iframe Hsi Hsw HP Hpk Hro HK
    imodintro
    iframe HR Hro HQ
    iexists opn', pin', lt'
    iframe Hx
    iright; iexact Hld

/-- `ant_syncGenE` for a sync of no epoch. -/
theorem ant_syncGen [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac)
    (Pre Q : IProp GF) (Pre' : w32 → IProp GF)
    (hpk : ∀ st : w32, Pre ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st ⊢
      Pre' st ∗ ghostVar tc.rc.dur.role (1 : Qp).half.half st)
    (hfin : ∀ (st : w32) (opn : Bool) (pin : w32) (lt : Nat) (role : Str), (opn = true → pin = st) →
      role = roleNameV (uint.nat st) →
      inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗ synW γd ∗ Pre' st ∗ roleQ γr i role ∗
        ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ⊢
        |={⊤}=> roleQ γr i role ∗
          (∃ (opn' : Bool) (pin' : w32), ghostVar γo (1 : Qp).half ((opn', pin', none, lt) : SyncRec)) ∗ Q) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ Pre ⊢
      syncStep tc Q := by
  iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, #Hcr, #Hdi, HPre⟩
  iapply ant_syncGenE ac hs hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz Pre Q Pre' none hpk
    (fun st opn pin lt role hp hr => by
      iintro ⟨#Hsi', #Hsw, HP, -, Hq, Hx⟩
      iapply hfin st opn pin lt role hp hr
      iframe Hsi' Hsw HP Hq Hx)
  iframe Hinv Hg Hrd Hsi Hcr Hdi HPre
  unfold pvRdO; itrivial

/-- **The deployment's `syncLaw`** (a role sync off raft's main goroutine, `ant_syncGen` with nothing to finish). -/
theorem ant_syncLaw [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ⊢
      syncLaw tc := by
  iintro #⟨Hinv, Hg, Hrd, Hsi, Hcr, Hdi⟩
  unfold syncLaw
  imodintro
  iapply ant_syncGen ac hs hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz iprop(True) iprop(True)
    (fun _ => iprop(True)) (fun st => by iintro ⟨-, Hc⟩; iframe Hc)
    (fun st opn pin lt role _ _ => by
      iintro ⟨-, -, -, Hq, Hx⟩
      imodintro
      iframe Hq
      isplitl [Hx]
      · iexists _, _; iexact Hx
      itrivial)
  iframe Hinv Hg Hrd Hsi Hcr Hdi

/-- (#68 H2b, helper hz: notes §12.8.f G2) **The receive path's sync** (`deliverOne`'s, before a TimeoutNow's set):
`ant_syncGen` whose finish marks the closed window (`roleSI_syn2`), giving `synW2`. -/
theorem ant_syncLaw2 [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ⊢
      □ syncStep tc (synW2 γd) := by
  iintro #⟨Hinv, Hg, Hrd, Hsi, Hcr, Hdi⟩
  imodintro
  iapply ant_syncGen ac hs hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz iprop(True) (synW2 γd)
    (fun _ => iprop(True)) (fun st => by iintro ⟨-, Hc⟩; iframe Hc)
    (fun st opn pin lt role _ _ => by
      iintro ⟨#Hsi', #Hsw, -, Hq, Hx⟩
      imod roleSI_syn2 ac.γ ac.γg γr γo γd tc.rc i opn pin lt $$ [Hsi' Hx Hsw] with ⟨Hx, #H2⟩
      · iframe Hsi' Hx Hsw
      imodintro
      iframe Hq H2
      iexists _, _; iexact Hx)
  iframe Hinv Hg Hrd Hsi Hcr Hdi

/-- **A writer's sync** (`beforeWrite`'s `syncArgPre`, helper rp): the window's quarter of raft's role at `st0`
(and the rest `W`); after the sync, deposited (`depTok`), the role reported `st0`'s (`ant_syncGen`, the role read
the window's by the lent half, then `roleSI_deposit`); for `NewRaft`'s own writes (`pre`), maybe no sync at all. -/
theorem ant_syncDep [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac)
    (pre : Bool) (W : IProp GF) (st0 : w32) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ roleW tc.rc st0 ∗ W ⊢
      syncArgPre tc pre iprop((depTok γd st0 ∗ W) ∨ (roleW tc.rc st0 ∗ W ∗ ⌜pre = true⌝)) := by
  have H : antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ iprop(roleW tc.rc st0 ∗ W) ⊢
      syncStep tc iprop((depTok γd st0 ∗ W) ∨ (roleW tc.rc st0 ∗ W ∗ ⌜pre = true⌝)) :=
    ant_syncGen ac hs hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz
      iprop(roleW tc.rc st0 ∗ W) _ (fun st => iprop(roleW tc.rc st ∗ W ∗ ⌜st = st0⌝))
      (fun st => by
        iintro ⟨⟨Hw, HW⟩, Hc⟩
        ihave ⟨%h, Hw, Hc⟩ := roleW_agree_half tc.rc st0 st $$ [Hw Hc]
        · iframe
        subst h
        iframe
        ipureintro; rfl)
      (fun st opn pin lt role hp hr => by
        iintro ⟨#Hsi, #Hsw, ⟨Hw, HW, %he⟩, Hq, Hx⟩
        subst he
        imod roleSI_deposit ac.γ ac.γg γr γo γd tc.rc i role opn pin st lt hp hr $$ [Hq Hx Hw] with ⟨Hq, Hx, Hd⟩
        · iframe Hsi Hsw Hq Hx Hw
        imodintro
        iframe Hq
        isplitl [Hx]
        · iexists _, _; iexact Hx
        ileft
        iframe)
  cases pre
  · exact H
  · unfold syncArgPre
    iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, #Hcr, #Hdi, Hw, HW⟩
    isplit
    · iright; iframe; ipureintro; rfl
    · iapply H
      iframe Hinv Hg Hrd Hsi Hcr Hdi Hw HW

/-- **A write's sync** (`beforeWrite`'s `syncArgPre`, for a window `winRes` of any write but a discard, and the
caller's rest `W`): the window's role quarter, at the role `st` the write is made in, deposited (`ant_syncDep`);
after the sync, the depositor's token (or, no sync, which only `pre` allows, the quarter) and the rest of the window. -/
theorem ant_syncWinX [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac)
    (pre : Bool) (γ : GNames) (s : SState) (p : Pend) (X : IProp GF) {E : IProp GF} (hp : ∀ d, p ≠ .discard d)
    (W : IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ winResXE γ tc.rc i s p X E ∗ W ⊢
      ∃ st : w32, ⌜winRoleOk s p st⌝ ∗ syncArgPre tc pre
        iprop((depTok γd st ∗ ((roleW tc.rc st -∗ winResXE γ tc.rc i s p X E) ∗ W)) ∨
          (roleW tc.rc st ∗ ((roleW tc.rc st -∗ winResXE γ tc.rc i s p X E) ∗ W) ∗ ⌜pre = true⌝)) := by
  iintro ⟨#Hinv, #Hg, #Hrd, #Hsi, #Hcr, #Hdi, HW, HR⟩
  ihave ⟨%st, Hw, %hst, Hcl⟩ := winRes_roleX γ tc.rc i s p X hp $$ HW
  iexists st
  isplitr
  · ipureintro; exact hst
  iapply ant_syncDep ac hs hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz pre
    iprop((roleW tc.rc st -∗ winResXE γ tc.rc i s p X E) ∗ W) st
  iframe Hinv Hg Hrd Hsi Hcr Hdi Hw Hcl HR

theorem ant_syncWin [sem : go.Semantics] [rsem : github_com.hashicorp.raft.Assumptions] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok) (hsz : AntSizes ac)
    (pre : Bool) (γ : GNames) (s : SState) (p : Pend) (hp : ∀ d, p ≠ .discard d) (W : IProp GF) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ∗ winRes γ tc.rc i s p ∗ W ⊢
      ∃ st : w32, ⌜winRoleOk s p st⌝ ∗ syncArgPre tc pre
        iprop((depTok γd st ∗ ((roleW tc.rc st -∗ winRes γ tc.rc i s p) ∗ W)) ∨
          (roleW tc.rc st ∗ ((roleW tc.rc st -∗ winRes γ tc.rc i s p) ∗ W) ∗ ⌜pre = true⌝)) := by
  rw [winRes_X]
  exact ant_syncWinX ac hs hL hE' γa γr hlk hfx γo γd k i hik hk tc hsc hrR hcell hel hi hresp hsz pre γ s p _ hp W

/-- **The deployment's `obsLaw`** (helper lcd): the role report of raft's observer (`setState`'s observation, on the
main goroutine), with its quarter of raft's role at the new role `st` and the change's observation: a follower or
candidate report accepted (`antV_roleOther`, `roleSI_setObs`), a leader report by `ant_leadObs`, no report
settling the observation (`roleSI_obsDone`); the observation is settled (`k := 2`). -/
theorem ant_obsLaw [sem : go.Semantics] (ac : AntCtx GF) (hs : sim_sync.law) (hL : LinkSync ac)
    (hE' : ac.linkMask ⊆ ⊤ \ ↑antN) (γa γr : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hfx : ac.γg.cfgFixed = true) (γo : GName) (γd : RoleD) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i)
    (hk : k + 1 < 2 ^ 64) (tc : TracerCtx GF) (hsc : tc.sc = antSCV ac γa γr k i)
    (hrR : tc.roleR = antRoleR ac.γ ac.γg γr γo i) (hcell : tc.cellR = cellH ac.γ i)
    (hel : ElAt tc.rc i ac.γ ac.γg γd) (hi : tc.i = i) (hγ : tc.γ = ac.γg)
    (hresp : tc.rc.hk.net.resp = fun j m ok _ => respTok ac.γ j m ok)
    (hfit : ∀ (role : Str) (r : Nat), (role = follower ∨ role = candidate ∨ role = leader) →
      repFits (repOf (antSCV ac γa γr k i) (r + 1) (evRoleV role))) :
    antInv ac ∗ gprot.Inv ac.γg ∗ tokF ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗
      inv antCrN (srvCrashTok tc.rc) ∗ srvDurInvRaw ac.γg tc.rc i ⊢
      obsLaw tc := by
  iintro #⟨Hinv, Hg, Hrd, Hsi, Hcr, Hdi⟩
  unfold obsLaw roleStep
  rw [hsc, hrR, hi, hγ]
  simp only [hel.due]
  iintro !> %s %st %kd #Harg Hro Hdue -
  unfold antDueS antRoleR
  icases Hdue with ⟨%st0, Hd, #Hdr, Hpm⟩
  -- (#68 H2b, helper hz: §12.8.f T-8; helper ia) the observer's flush (the observation's permit, awaiting its observer):
  -- no TimeoutNow answer left to report (a sent one reported and its flight ended first), or one answered, not sent
  iexists iprop(⌜kd ≠ 1⌝ ∨ flTok (ac.γ.flo i))
  isplitl [Hpm]
  · iapply ant_flushTa ac γa hlk tc i (List.mem_of_getElem? hik) hcell
    iframe Hinv
    iintro %a %ha Hta
    icases Hpm with (%hk | Hpm)
    · imodintro; iframe Hta; ileft; ipureintro; exact hk
    · imod roleSI_foFlush ac.γ ac.γg γr γo γd tc.rc i _ roleRN_top a ha $$ [Hpm Hta] with ⟨Hta, Ht⟩
      · iframe Hsi Hpm Hta
      imodintro; iframe Hta; iright; iexact Ht
  iintro HP %old Hold
  icases Hold with ⟨Hq, ⟨%opn, %pin, %lt, Hx, #Hlo⟩⟩
  ihave %hst := obsArg_role ac.γg i s st $$ Harg
  isplit
  · iintro %heq
    subst heq
    imod roleSI_obsDone ac.γ ac.γg γr γo γd tc.rc i opn pin st st0 kd s.term lt $$ [Hsi Hx Hd Hq HP]
      with ⟨Hx, Hd, Hq, %hfr⟩
    · iframe Hsi Hx Hd Hq HP
    -- (helper tn) the role reported already `st`'s: at `Leader`, roleMu's token; (helper af) at the change's term
    -- or later (`LdFresh`), or the due's own record
    ihave #Hdl : (⌜st ≠ stLeader ∨ 2 = 1⌝ ∨ ldRec ac.γ ac.γg i s.term : IProp GF) $$ []
    · by_cases hl : st = stLeader
      · subst hl
        by_cases hk1 : kd = 1
        · icases Hlo with (%h | #H)
          · exfalso; exact h roleNameV_stLeader
          · iright; unfold ldRec; iexists lt; iframe H; ipureintro; exact hfr rfl hk1
        · icases Hdr with (%h | #H)
          · exfalso; rcases h with h | h
            · exact h rfl
            · exact hk1 h
          · iright; iexact H
      · ileft; ipureintro; left; exact hl
    imodintro
    iframe Hq Harg Hro
    isplitl [Hx]
    · iexists opn, pin, lt; iframe Hx Hlo
    iexists 2
    isplitl [Hd]
    · iexists st0; iframe Hd Hdl; ileft; ipureintro; decide
    ipureintro; decide
  iintro %hne %r
  rw [antSCV_R]
  rcases hst with h | h | h
  · subst h
    have hn : uint.nat stFollower = 0 := by unfold stFollower; word
    have hr : follower = roleNameV (uint.nat stFollower) := by rw [hn]; rfl
    rw [hn, roleNameV_0] at hne ⊢
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old follower (Or.inl rfl)
      iprop(inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
        roleW tc.rc stFollower ∗ ghostVar (pndN γd) (1 : Qp).half ((some (st0, stFollower, kd), s.term) : PendV) ∗
        (⌜kd ≠ 1⌝ ∨ flTok (ac.γ.flo i)))
      iprop(ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleW tc.rc stFollower ∗
        ghostVar (pndN γd) (1 : Qp).half ((some (st0, stFollower, 2), s.term) : PendV))
      (fun a => by
        iintro ⟨⟨#Hsi, Hx, Hw, Hd, HP⟩, Hg, Hq⟩
        imod roleSI_setObs ac.γ ac.γg γr γo γd tc.rc i opn pin stFollower st0 kd s.term lt lt a old
          $$ [Hsi Hx Hw Hd Hg Hq HP] with ⟨Hx, Hw, Hd, Hg, Hq⟩
        · iframe Hsi Hx Hw Hd Hg Hq HP
        rw [hr]
        iframe)
      _ r (hfit _ r (Or.inl rfl)) γo γd tc.rc
    iframe Hinv Hg Hrd Hq Hsi Hx Hro Hd HP
    iintro %r' HR Hq ⟨Hx, Hro, Hd⟩
    imodintro
    iframe HR Hq Hro Harg
    isplitl [Hx]
    · iexists opn, pin, lt; iframe Hx; ileft; ipureintro; unfold follower leader; decide
    iexists 2
    isplitl [Hd]
    · iexists st0; iframe Hd
      isplitr; · ileft; ipureintro; left; unfold stFollower stLeader; decide
      ileft; ipureintro; decide
    ipureintro; decide
  · subst h
    have hn : uint.nat stCandidate = 1 := by unfold stCandidate; word
    have hr : candidate = roleNameV (uint.nat stCandidate) := by rw [hn]; rfl
    rw [hn, roleNameV_1] at hne ⊢
    iapply antV_roleOther ac hs hL hE' γa γr k i hik hk old candidate (Or.inr rfl)
      iprop(inv roleRN (roleSI ac.γ ac.γg γr γo γd tc.rc i) ∗ ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗
        roleW tc.rc stCandidate ∗ ghostVar (pndN γd) (1 : Qp).half ((some (st0, stCandidate, kd), s.term) : PendV) ∗
        (⌜kd ≠ 1⌝ ∨ flTok (ac.γ.flo i)))
      iprop(ghostVar γo (1 : Qp).half ((opn, pin, none, lt) : SyncRec) ∗ roleW tc.rc stCandidate ∗
        ghostVar (pndN γd) (1 : Qp).half ((some (st0, stCandidate, 2), s.term) : PendV))
      (fun a => by
        iintro ⟨⟨#Hsi, Hx, Hw, Hd, HP⟩, Hg, Hq⟩
        imod roleSI_setObs ac.γ ac.γg γr γo γd tc.rc i opn pin stCandidate st0 kd s.term lt lt a old
          $$ [Hsi Hx Hw Hd Hg Hq HP] with ⟨Hx, Hw, Hd, Hg, Hq⟩
        · iframe Hsi Hx Hw Hd Hg Hq HP
        rw [hr]
        iframe)
      _ r (hfit _ r (Or.inr (Or.inl rfl))) γo γd tc.rc
    iframe Hinv Hg Hrd Hq Hsi Hx Hro Hd HP
    iintro %r' HR Hq ⟨Hx, Hro, Hd⟩
    imodintro
    iframe HR Hq Hro Harg
    isplitl [Hx]
    · iexists opn, pin, lt; iframe Hx; ileft; ipureintro; unfold candidate leader; decide
    iexists 2
    isplitl [Hd]
    · iexists st0; iframe Hd
      isplitr; · ileft; ipureintro; left; unfold stCandidate stLeader; decide
      ileft; ipureintro; decide
    ipureintro; decide
  · subst h
    rw [roleNameV_stLeader] at hne ⊢
    iapply antV_reportKeepLX ac hs hL hE' γa γr k i hik hk (evRoleV leader)
      (fun v => { v with role := leader, xfer := false }) (by show go!"role" ≠ go!"boot"; decide) _
      iprop(roleQ γr i leader ∗ (∃ lt' : Nat, ghostVar γo (1 : Qp).half ((opn, pin, none, lt') : SyncRec) ∗
          ldAt ac.γ ac.γg i lt' ∗ ⌜s.term ≤ lt'⌝) ∗ roleW tc.rc stLeader ∗
        ghostVar (pndN γd) (1 : Qp).half ((some (st0, stLeader, 2), s.term) : PendV))
      (ant_leadObs ac γa hlk hfx γr γo γd k i hik tc.rc hresp hel old hne opn pin st0 kd s.term lt) r
      (hfit _ r (Or.inr (Or.inr rfl)))
    iframe Hinv Hg Hrd Hq Hx Hro Hd Hcr Hdi Hsi HP
    iintro %r' %v Hb Hxv ⟨Hq, ⟨%lt', Hx, #Hld, %hle⟩, Hro, Hd⟩
    -- (#68 H2b, helper ib: §12.8.f M-7) the leader report clears `xfer` (the role reported `leader`: the token `false`)
    imod roleSI_xmClearR ac.γ ac.γg γr γo γd tc.rc i ⊤ (fun _ _ => CoPset.mem_full) v.xfer v.tnIn (1 : Qp).half.half
      leader (by unfold leader candidate; decide) $$ [Hq Hxv] with ⟨Hq, Hxv⟩
    · unfold roleQ; iframe Hsi Hq Hxv
    ihave Hq : roleQ γr i leader $$ [Hq]
    · unfold roleQ; iexact Hq
    ihave HR := Hb $$ Hxv
    imodintro
    iframe HR Hq Hro Harg
    isplitl [Hx]
    · iexists opn, pin, lt'; iframe Hx; iright; iexact Hld
    iexists 2
    isplitl [Hd]
    · iexists st0; iframe Hd
      isplitr; · iright; unfold ldRec; iexists lt'; iframe Hld; ipureintro; exact hle
      ileft; ipureintro; decide
    ipureintro; decide


end defs

end HraftAnt
end EtcdGrove
end Perennial

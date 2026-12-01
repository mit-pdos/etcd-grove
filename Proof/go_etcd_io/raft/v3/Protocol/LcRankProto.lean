/-
PROTOTYPE (#66 T3, route R, helper zp3-t3-p, 2026-12-01): Leader Completeness by induction on
(commit term, registration rank of the leader), the go/no-go of `notes/kvraft-noatomic-hist-design.md`
R5. Nothing imports this module; it changes no existing definition.

What it models of design R, as prototype definitions next to the real ones (namespace `LcRank`):

* R1, the registration clock and ranks: `RankNames` (the ghost names R adds to `RaftNames`), `clkLb`,
  `winRank` (a term's rank, one per term: `winRank_agree`), and `winOrd` (what a winner records at its
  registration). R puts `winRank`/`winOrd` into `isWin`; here `rankW` states that every winner has
  them (under R, by unfolding `isWin`).
* R2, `okL` with the clock bound: `okLR`/`histR` (copies of `okL`/`hist`, the leader arm bounded by
  the leader's rank, no upper bound on its term).
* R3 at the vote: `voteJustR`/`votesTblR` (copies of `voteJust`/`votesTbl`): the vote records the voter's
  clock `m` (`vclk`, one per voter and term, so that `winOrd` and the vote table name the same `m`)
  and its histories are at `m`; the `d` flag is gone. Its history wand is `ev_pair`'s conclusion under R
  (`voteEv` with `Aev.vote T m F` in place of `Aev.vote T d F`: a renaming of `vbnd T d` to `m`).

Results (no `sorry` in this module):

* `lc_rank_all`: `LcR γ γr t r` for every commit term `t` and rank `r`, by lexicographic induction on
  `(t, r)` (`lc_rank_step` is one step). The configuration index is NOT needed in the measure: the far
  case "older winner" goes to `lc_adjR` at the witness's commit fact (`tw ≤ t`, same leader), which is
  not a recursive call of the induction but a direct use of the hypothesis below `(t, r)`.
* `lc_coreR`: the statement of `lc_core` (over `isLeader`), from `lc_rank_all`.
* `win_freshR`: election safety at registration, both far cases, repair 2 included (no `d` branch: the
  new winner's votes are bounded by the clock `n` it will get, and every leader a history names is
  registered, so the full `lc_rank_all` applies).
* `winOrd_establish`: `winOrd γ γr id T V n` from the facts in hand at registration, the clock at `n`.
-/
module

public import Proof.go_etcd_io.raft.v3.Protocol.LeaderCompleteness

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace LcRank

open Iris Iris.BI GMap go_etcd_io.raft.v3

/-- The ghost names design R adds to `RaftNames` (R1): the registration clock (a mono nat in the
winners table), the ranks (term ↦ rank, persistent fragments), and per voter the clock at each vote
(term ↦ clock; set once, when the vote enters the vote table). -/
structure RankNames where
  clk : GName
  rank : GName
  vclk : GMap w64 GName

section ghost
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-! ### R1: clock, ranks, the vote clocks -/

/-- The clock was at least `m`. -/
def clkLb (γr : RankNames) (m : Nat) : IProp GF := monoNatLbOwn γr.clk m

/-- The win of `T` was the `r`-th registration. -/
def winRank (γr : RankNames) (T : w64) (r : Nat) : IProp GF :=
  iprop(T ↪[γr.rank]□ r ∗ clkLb γr (r + 1))

/-- `v`'s vote in `T` was cast at the clock `m`. -/
def vclk (γr : RankNames) (v T : w64) (m : Nat) : IProp GF :=
  iprop(∃ γc, ⌜γr.vclk !! v = some γc⌝ ∗ T ↪[γc]□ m)

instance clkLb_persistent (γr : RankNames) (m : Nat) : Persistent (clkLb (GF := GF) γr m) := by
  unfold clkLb; infer_instance
instance winRank_persistent (γr : RankNames) (T : w64) (r : Nat) :
    Persistent (winRank (GF := GF) γr T r) := by
  unfold winRank; infer_instance
instance vclk_persistent (γr : RankNames) (v T : w64) (m : Nat) :
    Persistent (vclk (GF := GF) γr v T m) := by
  unfold vclk; infer_instance

theorem winRank_agree (γr : RankNames) (T : w64) (r1 r2 : Nat) :
    ⊢ winRank (GF := GF) γr T r1 -∗ winRank γr T r2 -∗ ⌜r1 = r2⌝ := by
  unfold winRank
  iintro ⟨#H1, -⟩ ⟨#H2, -⟩
  iapply ghostMapElem_agree $$ H1 H2

theorem vclk_agree (γr : RankNames) (v T : w64) (m1 m2 : Nat) :
    ⊢ vclk (GF := GF) γr v T m1 -∗ vclk γr v T m2 -∗ ⌜m1 = m2⌝ := by
  unfold vclk
  iintro ⟨%γ1, %H1, #F1⟩ ⟨%γ2, %H2, #F2⟩
  rw [H1] at H2; cases H2
  iapply ghostMapElem_agree $$ F1 F2

/-- A rank, against the clock's authority: below it. -/
theorem winRank_lt (γr : RankNames) (T : w64) (r n : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γr.clk 1 n -∗ winRank γr T r -∗ ⌜r < n⌝ := by
  unfold winRank clkLb
  iintro Ha ⟨-, #Hlb⟩
  icases monoNatLbOwn_valid γr.clk 1 n (r + 1) $$ Ha Hlb with %H
  ipureintro; omega

/-! ### R2: `okL` and `hist` with the clock bound -/

def okLR (γ : RaftNames) (γr : RankNames) (t : w64) (B : Int) (j : w64) (X : List EntryM) :
    IProp GF :=
  iprop((∃ (t'' : w64) (r : Nat), ⌜uint.Z t ≤ uint.Z t'' ∧ (r : Int) < B⌝ ∗
          winRank γr t'' r ∗ leadFull γ t'' X) ∨
    (∃ t'' n'' : w64, ⌜uint.Z t'' < uint.Z t ∧ uint.Z j ≤ uint.Z n''⌝ ∗ cq γ t'' n'' X) ∨
    ⌜uint.Z j ≤ γ.reBoot.length ∧ X = γ.reBoot⌝)

instance okLR_persistent (γ : RaftNames) (γr : RankNames) (t : w64) (B : Int) (j : w64)
    (X : List EntryM) : Persistent (okLR (GF := GF) γ γr t B j X) := by
  unfold okLR; infer_instance

def histR (γ : RaftNames) (γr : RankNames) (F : List EntryM) (t i : w64) (B : Int) : IProp GF :=
  iprop(∀ (j : w64), ∀ (_ : 0 < uint.Z j ∧ uint.Z j ≤ uint.Z i),
    (∃ X, okLR γ γr t B j X ∗
       ⌜(plogTermAt base0 X j).isSome ∧ plogTermAt base0 X j = plogTermAt base0 F j⌝) ∨
    (∃ (j' : w64), ∃ X1 X2, ⌜uint.Z j' ≤ uint.Z j⌝ ∗ okLR γ γr t B j' X1 ∗ okLR γ γr t B j' X2 ∗
       ⌜(plogTermAt base0 X1 j').isSome ∧ (plogTermAt base0 X2 j').isSome ∧
         plogTermAt base0 X1 j' ≠ plogTermAt base0 X2 j'⌝))

instance histR_persistent (γ : RaftNames) (γr : RankNames) (F : List EntryM) (t i : w64)
    (B : Int) : Persistent (histR (GF := GF) γ γr F t i B) := by
  unfold histR; infer_instance

/-! ### R3 at the vote: the vote table with the vote's clock -/

def voteJustR (γ : RaftNames) (γr : RankNames) (v T c : w64) : IProp GF :=
  iprop(∃ (m : Nat), ∃ Fv Fc, vclk γr v T m ∗ clkLb γr m ∗ isCamp γ c T Fc ∗ logRecs γ base0 Fv ∗
    ⌜PlogWf base0 Fv ∧ plogUpToDate base0 Fv (plogLast base0 Fc) = true⌝ ∗
    (□ ∀ (t i : w64), ⌜uint.Z t < uint.Z T⌝ -∗ ackEv γ v t i -∗ histR γ γr Fv t i (m : Int)) ∗
    dynOn γ (campDyn γ c T Fc))

instance voteJustR_persistent (γ : RaftNames) (γr : RankNames) (v T c : w64) :
    Persistent (voteJustR (GF := GF) γ γr v T c) := by
  unfold voteJustR; infer_instance

def votesTblR (γ : RaftNames) (γr : RankNames) : IProp GF :=
  iprop([∗map] v ↦ γv ∈ γ.reVotes, ∃ voted : GMap w64 w64,
    ghostMapAuth γv (1 : Qp).half voted ∗ [∗map] T ↦ c ∈ voted, voteJustR γ γr v T c)

theorem votesTblR_just (γ : RaftNames) (γr : RankNames) (v T c : w64) :
    ⊢ votesTblR (GF := GF) γ γr -∗ isVote γ v T c -∗ voteJustR γ γr v T c := by
  unfold votesTblR isVote
  iintro Htbl ⟨%γv, %Hγv, #Hf⟩
  icases BigSepM.bigSepM_lookup (i := v) Hγv $$ Htbl with ⟨%voted, Ha, #Hj⟩
  icases ghost_map_lookup $$ Ha Hf with %Hl
  iapply BigSepM.bigSepM_lookup Hl $$ Hj

/-! ### R1: what a winner records at its registration (`winOrd`) -/

/-- The votes of the winning quorum were cast at clocks `≤ B`. -/
def votesClk (γr : RankNames) (V : GSet w64) (T : w64) (B : Nat) : IProp GF :=
  iprop([∗map] v ↦ _u ∈ toMap V, ∃ m, vclk γr v T m ∗ ⌜m ≤ B⌝)

/-- The leader of the campaign log's last term registered before `B`. -/
def campLastRank (γ : RaftNames) (γr : RankNames) (F0 : List EntryM) (B : Nat) : IProp GF :=
  iprop(□ ∀ (ldr' : w64), ⌜0 < plogLastIndexZ base0 F0⌝ -∗
    isLeader γ ldr' (plogLast base0 F0).term' -∗
    ∃ r', winRank γr (plogLast base0 F0).term' r' ∗ ⌜r' < B⌝)

/-- The campaign's commit certificate (`commitJ`), its fact's leader registered before `r` (R7's
`winOrd` conjunct; the certificate's term itself stays bounded by `campDyn`'s `tm < T`). -/
def certR (γ : RaftNames) (γr : RankNames) (F0 : List EntryM) (k : w64) (r : Nat) : IProp GF :=
  iprop(⌜uint.Z k ≤ γ.reBoot.length ∧ plogTermAt base0 γ.reBoot k = plogTermAt base0 F0 k⌝ ∨
    ∃ (tk nk : w64) (Gk : List EntryM) (rk : Nat), cq γ tk nk Gk ∗ winRank γr tk rk ∗
      ⌜rk < r ∧ uint.Z k ≤ uint.Z nk ∧ plogTermAt base0 Gk k = plogTermAt base0 F0 k⌝)

def winOrd (γ : RaftNames) (γr : RankNames) (id T : w64) (V : GSet w64) (r : Nat) : IProp GF :=
  iprop(votesClk γr V T r ∗ (∃ F0, isCamp γ id T F0 ∗ campLastRank γ γr F0 r) ∗
    dynOn γ iprop(∃ F0 k, isCampK γ id T F0 k ∗ certR γ γr F0 k r))

instance votesClk_persistent (γr : RankNames) (V : GSet w64) (T : w64) (B : Nat) :
    Persistent (votesClk (GF := GF) γr V T B) := by
  unfold votesClk; infer_instance
instance campLastRank_persistent (γ : RaftNames) (γr : RankNames) (F0 : List EntryM) (B : Nat) :
    Persistent (campLastRank (GF := GF) γ γr F0 B) := by
  unfold campLastRank; infer_instance
instance certR_persistent (γ : RaftNames) (γr : RankNames) (F0 : List EntryM) (k : w64) (r : Nat) :
    Persistent (certR (GF := GF) γ γr F0 k r) := by
  unfold certR; infer_instance
instance winOrd_persistent (γ : RaftNames) (γr : RankNames) (id T : w64) (V : GSet w64) (r : Nat) :
    Persistent (winOrd (GF := GF) γ γr id T V r) := by
  unfold winOrd; infer_instance

/-- Under R, `isWin` carries the rank and `winOrd` (R1). -/
def rankW (γ : RaftNames) (γr : RankNames) : IProp GF :=
  iprop(□ ∀ (c T : w64) (q : GSet w64), isWin γ c T q -∗ ∃ r, winRank γr T r ∗ winOrd γ γr c T q r)

instance rankW_persistent (γ : RaftNames) (γr : RankNames) : Persistent (rankW (GF := GF) γ γr) := by
  unfold rankW; infer_instance

theorem rankW_win (γ : RaftNames) (γr : RankNames) (c T : w64) (q : GSet w64) :
    ⊢ rankW (GF := GF) γ γr -∗ isWin γ c T q -∗ ∃ r, winRank γr T r ∗ winOrd γ γr c T q r := by
  unfold rankW
  iintro #H #Hw
  iapply H $$ %c %T %q Hw

/-! ### R5: the statement indexed by (commit term, rank) -/

/-- Leader Completeness for the commit facts of term `t` and the leaders of rank `r`. -/
def LcR (γ : RaftNames) (γr : RankNames) (t : w64) (r : Nat) : Prop :=
  ∀ (T n : w64) (F : List EntryM) (c : w64) (V : GSet w64) (F0 G : List EntryM),
    uint.Z t < uint.Z T → PlogWf base0 G →
    plogTermAt base0 G (W64 (plogLastIndexZ base0 F0)) = some (plogLast base0 F0).term' →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cq γ t n F -∗ isWin γ c T V -∗
      winRank γr T r -∗ isCamp γ c T F0 -∗ logRecs γ base0 G -∗ ⌜plogTermAt base0 G n = some t⌝

/-- The induction hypothesis: `LcR` lexicographically below `(t, B)`. -/
def LcBelow (γ : RaftNames) (γr : RankNames) (t : w64) (B : Nat) : Prop :=
  ∀ (t' : w64) (r' : Nat), (uint.Z t' < uint.Z t ∨ (uint.Z t' = uint.Z t ∧ r' < B)) →
    LcR (GF := GF) γ γr t' r'

theorem LcBelow_le (γ : RaftNames) (γr : RankNames) (t tw : w64) (B : Nat) :
    uint.Z tw ≤ uint.Z t → LcBelow (GF := GF) γ γr t B → LcBelow (GF := GF) γ γr tw B := by
  intro Hle Lc
  unfold LcBelow at Lc ⊢
  intro t' r' H
  apply Lc
  rcases Int.lt_or_eq_of_le Hle with Hlt | Heq
  · left; omega
  · rw [← Heq]; exact H

/-- A vote's voter in the vote table, with its clock and the history of an earlier
acknowledgement at that clock (`tbl_voter` without `d`). -/
theorem tbl_voterR (γ : RaftNames) (γr : RankNames) (v T c t i : w64) :
    uint.Z t < uint.Z T → 0 < uint.Z i →
    ⊢ votesTblR (GF := GF) γ γr -∗ isVote γ v T c -∗ isAcked γ v t i -∗
      ∃ (m : Nat), ∃ Fv Fc, vclk γr v T m ∗ isCamp γ c T Fc ∗ logRecs γ base0 Fv ∗
        ⌜PlogWf base0 Fv ∧ plogUpToDate base0 Fv (plogLast base0 Fc) = true⌝ ∗
        histR γ γr Fv t i (m : Int) := by
  intro Ht Hi
  iintro Htbl #Hvote Hack
  unfold isAcked
  icases Hack with (%H0 | ⟨-, #Hev⟩)
  · exact False.elim (by omega)
  ihave #Hj := votesTblR_just γ γr v T c $$ Htbl Hvote
  iunfold voteJustR at Hj
  icases Hj with ⟨%m, %Fv, %Fc, #Hvc, -, #Hcamp, #HrFv, %Hpure, #Hh, -⟩
  iexists m, Fv, Fc
  iframe Hvc Hcamp HrFv
  isplitr
  · ipureintro; exact Hpure
  iapply Hh $$ %t %i %Ht Hev

/-- Edge: an `okLR` log of the pivot's history (`lc_agree`). Leader arm, term `t'' > t`: the rank
`r < m ≤ B`, so `(t, r) < (t, B)`. Commit arm, `t'' < t`: the commit term decreases. -/
theorem lc_agreeR (γ : RaftNames) (γr : RankNames) (t n : w64) (F : List EntryM) (B m : Nat)
    (Lc : LcBelow (GF := GF) γ γr t B) (j : w64) (X : List EntryM) :
    m ≤ B → uint.Z j ≤ uint.Z n → (plogTermAt base0 X j).isSome →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cq γ t n F -∗ okLR γ γr t (m : Int) j X -∗
      ⌜plogTermAt base0 X j = plogTermAt base0 F j⌝ := by
  intro HmB Hj HsX
  iintro HS #HW #Hcq HX
  icases cq_full γ t n F $$ Hcq with ⟨%HwF, #HrF⟩
  icases cq_base γ _ _ _ $$ Hcq with ⟨%HFn, #HFl⟩
  unfold okLR
  icases HX with (⟨%t'', %r'', %Ht12, #Hrk, #HX⟩ | ⟨%t'', %n'', %Htj, #Hq''⟩ | %Hb)
  · obtain ⟨Ht1, Ht2⟩ := Ht12
    icases leadFull_wf γ t'' X $$ HX with ⟨%HwX', #HrX⟩
    have HwX := HwX'.1
    have HsF : (plogTermAt base0 F j).isSome := full_term_at_some F j n (by rw [HFn]; rfl) Hj
    by_cases Hne : t'' = t
    · subst Hne
      iapply leadFull_agree γ t'' X F j HsX HsF $$ HX HFl
    · icases leadFull_camp γ t'' X $$ HX with ⟨%ldr, %F0'', #Hl'', #Hc'', %Hpre⟩
      icases isCamp_ok γ ldr t'' F0'' $$ Hc'' with %Hcok
      have Htt : uint.Z t < uint.Z t'' := by
        have : uint.Z t ≠ uint.Z t'' := fun h => Hne (uint_Z_inj.mp h).symm
        omega
      iunfold isLeader at Hl''
      icases Hl'' with ⟨%V'', #Hwin''⟩
      icases Lc t r'' (Or.inr ⟨rfl, by omega⟩) t'' n F ldr V'' F0'' X Htt HwX
        (prefix_camp_last t'' F0'' X Hcok Hpre) $$ HS HW Hcq Hwin'' Hrk Hc'' HrX with %HXn
      icases full_match γ X F n HwX HwF (by rw [HXn]; rfl) (by rw [HXn, HFn]) $$ HrX HrF
        with %Hm
      ipureintro; exact Hm j Hj
  · obtain ⟨Ht'', Hjn⟩ := Htj
    icases cq_full γ t'' n'' X $$ Hq'' with ⟨%HwX, #HrX⟩
    icases cq_base γ _ _ _ $$ Hq'' with ⟨%HXn'', -⟩
    icases leadFull_camp γ t F $$ HFl with ⟨%ldr, %F0t, #Hlt, #Hct, %Hpre⟩
    icases isCamp_ok γ ldr t F0t $$ Hct with %Hcok
    iunfold isLeader at Hlt
    icases Hlt with ⟨%Vt, #Hwint⟩
    icases rankW_win γ γr ldr t Vt $$ HW Hwint with ⟨%rt, #Hrt, -⟩
    icases Lc t'' rt (Or.inl Ht'') t n'' X ldr Vt F0t F Ht'' HwF (prefix_camp_last t F0t F Hcok Hpre)
      $$ HS HW Hq'' Hwint Hrt Hct HrF with %HFn''
    icases full_match γ X F n'' HwX HwF (by rw [HXn'']; rfl) (by rw [HXn'', HFn''])
      $$ HrX HrF with %Hm
    ipureintro; exact Hm j Hjn
  · obtain ⟨-, HX⟩ := Hb
    subst HX
    icases cq_boot γ t n F $$ Hcq with %Hbf
    ipureintro
    exact (plogTermAt_prefix base0 γ.reBoot F j Hbf.1 HsX).symm

/-- The pivot argument (`lc_adj_gen`) at a leader whose quorum's votes were cast at clocks `≤ B` and
whose campaign log's last term registered before `B`. The leader need not be registered:
`win_freshR` uses it for a new winner, with `B` the clock. Edges: `lc_agreeR`'s, and the campaign
log's last term `tc` (rank `< B`, same commit). No `d` branch. -/
theorem lc_adj_genR (γ : RaftNames) (γr : RankNames) (T t n : w64) (F : List EntryM) (c : w64)
    (F0 G : List EntryM) (q V : GSet w64) (B : Nat) (Lc : LcBelow (GF := GF) γ γr t B) :
    uint.Z t < uint.Z T →
    PlogWf base0 G →
    plogTermAt base0 G (W64 (plogLastIndexZ base0 F0))
      = some (plogLast base0 F0).term' →
    (∃ v, v ∈ q ∧ v ∈ V) →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cq γ t n F -∗
      ([∗map] v ↦ _u ∈ toMap q, ∃ i', ⌜uint.Z n ≤ uint.Z i'⌝ ∗ isAcked γ v t i') -∗
      ([∗map] v ↦ _u ∈ toMap V, isVote γ v T c) -∗
      votesClk γr V T B -∗ campLastRank γ γr F0 B -∗
      isCamp γ c T F0 -∗
      logRecs γ base0 G -∗ ⌜plogTermAt base0 G n = some t⌝ := by
  intro HtT HwG HGl Hmeet
  iintro HS #HW #Hcq #Hacks #Hvotes #HVc #HC #Hc #HrG
  icases cq_full γ t n F $$ Hcq with ⟨%HwF, #HrF⟩
  icases cq_base γ _ _ _ $$ Hcq with ⟨%HFn, #HFl⟩
  by_cases Hn0 : uint.Z n = 0
  · have key : ∀ L : List EntryM, plogTermAt base0 L n = some base0.term' := by
      intro L; unfold plogTermAt; rw [base0_index]; simp [Hn0]
    rw [key] at HFn
    ipureintro; rw [key]; exact HFn
  obtain ⟨v, Hvq, HvV⟩ := Hmeet
  ihave Hackv0 := BigSepM.bigSepM_lookup
    (Φ := fun v _ => iprop(∃ i', ⌜uint.Z n ≤ uint.Z i'⌝ ∗ isAcked (GF := GF) γ v t i'))
    ((GMap.elem_of_gset _ _).mp Hvq) $$ Hacks
  icases Hackv0 with ⟨%iv, %Hiv, #Hackv⟩
  ihave #Hvotev := BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v T c)
    ((GMap.elem_of_gset _ _).mp HvV) $$ Hvotes
  iunfold votesClk at HVc
  ihave #HVcv := BigSepM.bigSepM_lookup
    (Φ := fun v _ => iprop(∃ m, vclk (GF := GF) γr v T m ∗ ⌜m ≤ B⌝))
    ((GMap.elem_of_gset _ _).mp HvV) $$ HVc
  icases HVcv with ⟨%mB, #HvcB, %HmB⟩
  icases tbl_voterR γ γr v T c t iv HtT (by have := uint_Z_nonneg n; omega) $$ HS Hvotev Hackv
    with ⟨%m, %Fv, %Fc, #Hvc, #Hcv, #HrFv, %HFv, #Hh⟩
  icases vclk_agree γr v T m mB $$ Hvc HvcB with %Hmm
  subst Hmm
  obtain ⟨HwFv, Hutd⟩ := HFv
  icases isCamp_agree γ c T F0 Fc $$ Hc Hcv with %HF0
  subst HF0
  icases isCamp_ok γ c T F0 $$ Hc with %Hcok
  have Hnpos : 0 < uint.Z n := by have := uint_Z_nonneg n; omega
  -- `Fv` had `t` at `n`: its history at the vote's clock `m ≤ B`
  ihave %HFvn : ⌜plogTermAt base0 Fv n = some t⌝ $$ [HS]
  · iunfold histR at Hh
    ihave Hhn := Hh $$ %n %(And.intro Hnpos Hiv)
    icases Hhn with (⟨%X, #HX, %HsX⟩ | ⟨%j', %X1, %X2, %Hj', #H1, #H2, %Hd'⟩)
    · obtain ⟨HsX, HXn⟩ := HsX
      icases lc_agreeR γ γr t n F B m Lc n X HmB (Int.le_refl _) HsX $$ HS HW Hcq HX with %HX'
      ipureintro; rw [← HXn, HX', HFn]
    · obtain ⟨Hs1, Hs2, Hne⟩ := Hd'
      icases lc_agreeR γ γr t n F B m Lc j' X1 HmB (by omega) Hs1 $$ HS HW Hcq H1 with %HX1
      icases lc_agreeR γ γr t n F B m Lc j' X2 HmB (by omega) Hs2 $$ HS HW Hcq H2 with %HX2
      exact absurd (HX1.trans HX2.symm) Hne
  icases recs_mono γ Fv HwFv $$ HrFv with %Hmono
  obtain ⟨HwF0, HltF0⟩ := Hcok
  have Hli : uint.Z (plogLast base0 Fv).index' = plogLastIndexZ base0 Fv :=
    plogLast_index _ _ HwFv
  have HFvli := plogTermAt_last _ _ HwFv
  have Hnli := (plogTermAt_some_range _ _ _ _ HFvn).2
  rw [← Hli] at Hnli
  have Htlt : uint.Z t ≤ uint.Z (plogLast base0 Fv).term' := Hmono n _ t _ Hnli HFvn HFvli
  have Hic : uint.Z (W64 (plogLastIndexZ base0 F0)) = plogLastIndexZ base0 F0 :=
    uint_Z_W64 _ (plogLastIndexZ_nonneg _ _) (PlogWf_range _ _ HwF0)
  have Hcli : (plogLast base0 F0).index' = W64 (plogLastIndexZ base0 F0) := by
    apply uint_Z_inj.mp; rw [Hic]; exact plogLast_index _ _ HwF0
  unfold plogUpToDate at Hutd
  simp only [decide_eq_true_eq] at Hutd
  have HGic := (plogTermAt_some_range _ _ _ _ HGl).2
  have HGlen : plogLastIndexZ base0 G = G.length := by
    unfold plogLastIndexZ; rw [base0_index]; omega
  have HFvlen : plogLastIndexZ base0 Fv = Fv.length := by
    unfold plogLastIndexZ; rw [base0_index]; omega
  rcases Hutd with Hgt | ⟨Heq, Hle⟩
  · -- a later last term `tc`: its leader registered before `B` (`campLastRank`), same commit
    have Hic0 : 0 < uint.Z (W64 (plogLastIndexZ base0 F0)) := by
      by_cases H0 : uint.Z (W64 (plogLastIndexZ base0 F0)) = 0
      · exfalso
        have Hc0 := camp_last T F0 ⟨HwF0, HltF0⟩
        unfold plogTermAt at Hc0
        rw [base0_index] at Hc0
        simp only [H0, Int.lt_irrefl, ↓reduceIte, Option.some.injEq] at Hc0
        have : uint.Z (plogLast base0 F0).term' = 0 := by rw [← Hc0]; rfl
        have := uint_Z_nonneg (plogLast base0 Fv).term'
        omega
      · have := uint_Z_nonneg (W64 (plogLastIndexZ base0 F0)); omega
    have Hrng := uint_Z_lt (W64 (plogLastIndexZ base0 F0))
    obtain ⟨x, Hx⟩ : ∃ x, G[(uint.Z (W64 (plogLastIndexZ base0 F0)) - 1).toNat]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    icases logRecs_lookup γ G _ x Hx (by omega) $$ HrG with ⟨%pt, -, #Hxr⟩
    have Hxt : x.Term' = (plogLast base0 F0).term' := by
      rw [plogTermAt_lookup base0 G _ _ x Hx (by rw [base0_index]; omega)] at HGl
      exact Option.some.inj HGl
    unfold isEntryR
    icases Hxr with (⟨%ldr, %γt, %b, %l0, %F0c, #Hlc, -, #Hcc, -, -⟩ | ⟨%Hb, -⟩)
    · rw [Hxt]
      iunfold campLastRank at HC
      icases HC $$ %ldr %(by omega) Hlc with ⟨%rc, #Hrc, %HrcB⟩
      icases recs_chain γ G ldr _ F0c HwG $$ Hlc Hcc HrG with %Hch
      obtain ⟨-, HGlc, -⟩ := Hch _ Hic0 HGl
      iunfold isLeader at Hlc
      icases Hlc with ⟨%Vc, #Hwinc⟩
      iapply Lc t rc (Or.inr ⟨rfl, HrcB⟩) _ n F ldr Vc F0c G (by omega) HwG HGlc
        $$ HS HW Hcq Hwinc Hrc Hcc HrG
    · icases cq_boot γ t n F $$ Hcq with %Hbf
      have H2 := Hbf.2 (BootRec_ne _ _ _ Hb)
      have Hx1 : uint.Z (plogLast base0 F0).term' = 1 := by rw [← Hxt, Hb.2.2.1]; rfl
      ipureintro; exfalso; omega
  · -- the same last term: `G` has it down to `Fv`'s last index
    have Hn1 : 1 ≤ uint.Z (plogLast base0 Fv).index' := by omega
    have Hrng := uint_Z_lt (plogLast base0 Fv).index'
    obtain ⟨y, Hy⟩ : ∃ y, Fv[(uint.Z (plogLast base0 Fv).index' - 1).toNat]? = some y :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    icases logRecs_lookup γ Fv _ y Hy (by omega) $$ HrFv with ⟨%pt, -, #Hyr⟩
    have Hyt : y.Term' = (plogLast base0 Fv).term' := by
      rw [plogTermAt_lookup base0 Fv _ _ y Hy (by rw [base0_index]; omega)] at HFvli
      exact Option.some.inj HFvli
    have Hyi : uint.Z y.Index' = uint.Z (plogLast base0 Fv).index' := by
      have Hw := HwFv _ _ Hy
      rw [base0_index] at Hw
      omega
    unfold isEntryR
    icases Hyr with (⟨%ldr, %γt, %b, %l0, %F0c, #Hlc, -, #Hcc, -, %Hptok, -⟩ | ⟨%Hb, -⟩)
    · have HyL := Hptok.1
      rw [Hyi] at HyL
      icases recs_chain γ G ldr _ F0c HwG $$ Hlc Hcc HrG with %Hch
      rw [Heq, ← Hyt] at HGl
      have Hlic : uint.Z (plogLast base0 Fv).index' ≤ uint.Z (W64 (plogLastIndexZ base0 F0)) := by
        rw [← Hcli]; exact Hle
      obtain ⟨-, -, Hall⟩ := Hch _ (by omega) HGl
      have HGli : plogTermAt base0 G (plogLast base0 Fv).index' = some (plogLast base0 Fv).term' := by
        rw [← Hyt]; exact Hall _ ⟨HyL, Hlic⟩
      icases full_match γ G Fv _ HwG HwFv (by rw [HGli]; rfl) (by rw [HGli, HFvli])
        $$ HrG HrFv with %Hm
      ipureintro
      rw [Hm n Hnli]; exact HFvn
    · icases cq_boot γ t n F $$ Hcq with %Hbf
      have H2 := Hbf.2 (BootRec_ne _ _ _ Hb)
      have Hy1 : uint.Z (plogLast base0 Fv).term' = 1 := by rw [← Hyt, Hb.2.2.1]; rfl
      ipureintro; exfalso; omega

/-- `lc_adj_genR` at a registered leader of rank `r`: `B := r`, from its `winOrd`. -/
theorem lc_adjR (γ : RaftNames) (γr : RankNames) (T t n : w64) (F : List EntryM) (c : w64)
    (F0 G : List EntryM) (q V : GSet w64) (r : Nat) (Lc : LcBelow (GF := GF) γ γr t r) :
    uint.Z t < uint.Z T →
    PlogWf base0 G →
    plogTermAt base0 G (W64 (plogLastIndexZ base0 F0))
      = some (plogLast base0 F0).term' →
    (∃ v, v ∈ q ∧ v ∈ V) →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cq γ t n F -∗
      ([∗map] v ↦ _u ∈ toMap q, ∃ i', ⌜uint.Z n ≤ uint.Z i'⌝ ∗ isAcked γ v t i') -∗
      isWin γ c T V -∗ winRank γr T r -∗ isCamp γ c T F0 -∗
      logRecs γ base0 G -∗ ⌜plogTermAt base0 G n = some t⌝ := by
  intro HtT HwG HGl Hmeet
  iintro HS #HW #Hcq #Hacks #Hwin #Hrk #Hc #HrG
  icases rankW_win γ γr c T V $$ HW Hwin with ⟨%r', #Hrk', #Hord⟩
  icases winRank_agree γr T r r' $$ Hrk Hrk' with %Hrr
  subst Hrr
  iunfold winOrd at Hord
  icases Hord with ⟨#HVc, ⟨%F0', #Hc', #HC⟩, -⟩
  icases isCamp_agree γ c T F0 F0' $$ Hc Hc' with %HF0
  subst HF0
  ihave #Hvotes := isWin_votes γ c T V $$ Hwin
  iapply lc_adj_genR γ γr T t n F c F0 G q V r Lc HtT HwG HGl Hmeet
    $$ HS HW Hcq Hacks Hvotes HVc HC Hc HrG

/-- Two commit facts agree below the smaller index (`cq_agree_ih`), when the later term's leader
(if `tk > t`) has a rank `< B`. Edges: `t < tk`: `(t, rk)`, `rk < B`; `tk < t`: commit term `tk`. -/
theorem cq_agreeR (γ : RaftNames) (γr : RankNames) (t : w64) (B : Nat)
    (Lc : LcBelow (GF := GF) γ γr t B) (n tk nk i : w64) (F Gk : List EntryM) (rk : Nat) :
    rk < B → uint.Z i ≤ uint.Z n → uint.Z i ≤ uint.Z nk →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cq γ t n F -∗ cq γ tk nk Gk -∗ winRank γr tk rk -∗
      ⌜∀ j : w64, uint.Z j ≤ uint.Z i → plogTermAt base0 F j = plogTermAt base0 Gk j⌝ := by
  intro HrkB Hi1 Hi2
  iintro HS #HW #Hq1 #Hq2 #Hrk
  icases cq_full γ t n F $$ Hq1 with ⟨%Hw1, #Hr1⟩
  icases cq_full γ tk nk Gk $$ Hq2 with ⟨%Hw2, #Hr2⟩
  icases cq_base γ _ _ _ $$ Hq1 with ⟨%H1n, #Hf1⟩
  icases cq_base γ _ _ _ $$ Hq2 with ⟨%H2n, #Hf2⟩
  rcases Int.lt_trichotomy (uint.Z t) (uint.Z tk) with Hlt | Heq | Hgt
  · icases leadFull_camp γ tk Gk $$ Hf2 with ⟨%ldr, %F0, #Hl, #Hc, %Hpre⟩
    icases isCamp_ok γ ldr tk F0 $$ Hc with %Hcok
    iunfold isLeader at Hl
    icases Hl with ⟨%V', #Hwin⟩
    icases Lc t rk (Or.inr ⟨rfl, HrkB⟩) tk n F ldr V' F0 Gk Hlt Hw2
      (prefix_camp_last tk F0 Gk Hcok Hpre) $$ HS HW Hq1 Hwin Hrk Hc Hr2 with %H2n'
    icases full_match γ F Gk n Hw1 Hw2 (by rw [H1n]; rfl) (by rw [H1n, H2n']) $$ Hr1 Hr2 with %H
    ipureintro; intro j Hj; exact H j (by omega)
  · have Ht : t = tk := uint_Z_inj.mp Heq
    subst Ht
    have Hs1 := full_term_at_some F i n (by rw [H1n]; rfl) Hi1
    have Hs2 := full_term_at_some Gk i nk (by rw [H2n]; rfl) Hi2
    icases leadFull_agree γ t F Gk i Hs1 Hs2 $$ Hf1 Hf2 with %Hag
    iapply full_match γ F Gk i Hw1 Hw2 Hs1 Hag $$ Hr1 Hr2
  · icases leadFull_camp γ t F $$ Hf1 with ⟨%ldr, %F0, #Hl, #Hc, %Hpre⟩
    icases isCamp_ok γ ldr t F0 $$ Hc with %Hcok
    iunfold isLeader at Hl
    icases Hl with ⟨%V', #Hwin⟩
    icases rankW_win γ γr ldr t V' $$ HW Hwin with ⟨%rt, #Hrt, -⟩
    icases Lc tk rt (Or.inl Hgt) t nk Gk ldr V' F0 F Hgt Hw1
      (prefix_camp_last t F0 F Hcok Hpre) $$ HS HW Hq2 Hwin Hrt Hc Hr1 with %H1n'
    icases full_match γ Gk F nk Hw2 Hw1 (by rw [H2n]; rfl) (by rw [H2n, H1n']) $$ Hr2 Hr1 with %H
    ipureintro; intro j Hj; exact (H j (by omega)).symm

/-- The far case "older commit fact" (`lc_far_newer`), with the campaign's certificate from
`winOrd` (`certR`): its leader's rank is below `r`. -/
theorem lc_far_newerR (γ : RaftNames) (γr : RankNames) (T t n : w64) (F : List EntryM) (a : w64)
    (F0 G : List EntryM) (kw : w64) (r : Nat) (Lc : LcBelow (GF := GF) γ γr t r) :
    uint.Z t < uint.Z T →
    PlogWf base0 G →
    plogTermAt base0 G (W64 (plogLastIndexZ base0 F0))
      = some (plogLast base0 F0).term' →
    CampOk T F0 → uint.Z kw ≤ plogLastIndexZ base0 F0 →
    ConfI1 F (uint.Z a).toNat →
    confCount (F.take (uint.Z a).toNat) + 2 ≤ confCount (F0.take (uint.Z kw).toNat) →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cq γ t n F -∗ logRecs γ base0 F0 -∗
      certR γ γr F0 kw r -∗ logRecs γ base0 G -∗ ⌜plogTermAt base0 G n = some t⌝ := by
  intro HtT HwG HGl Hcok Hkle HI1 Hcc
  iintro HS #HW #Hcq #HrF0 #Hcm #HrG
  have HwF0 := Hcok.1
  icases cq_full γ t n F $$ Hcq with ⟨%HwF, #HrF⟩
  icases cq_base γ t n F $$ Hcq with ⟨%HFn, -⟩
  iunfold certR at Hcm
  icases Hcm with (%Hk0 | ⟨%tk, %nk, %Gk, %rk, #Hqk, #Hrk, %Hk⟩)
  · obtain ⟨Hkb, -⟩ := Hk0
    icases cq_boot γ t n F $$ Hcq with %Hbf
    icases logRecs_boot_take γ F0 HwF0 $$ HrF0 with %Htk0
    have HL0 : plogLastIndexZ base0 F0 = F0.length := by
      unfold plogLastIndexZ; rw [base0_index]; omega
    have Htk : F.take (uint.Z kw).toNat = F0.take (uint.Z kw).toNat := by
      rw [take_of_prefix Hbf.1 (by omega), Htk0 _ (by omega) (by omega)]
    exact (far_newer HI1 Htk Hcc).elim
  obtain ⟨HrkB, Hkn, HGk⟩ := Hk
  icases cq_full γ tk nk Gk $$ Hqk with ⟨%HwGk, #HrGk⟩
  icases cq_base γ tk nk Gk $$ Hqk with ⟨%HGkn, -⟩
  have HsGk : (plogTermAt base0 Gk kw).isSome :=
    full_term_at_some Gk kw nk (by rw [HGkn]; rfl) Hkn
  icases full_match γ Gk F0 kw HwGk HwF0 HsGk HGk $$ HrGk HrF0 with %HmK
  have Hcl := camp_last T F0 Hcok
  have Hli := uint_Z_W64 (plogLastIndexZ base0 F0) (plogLastIndexZ_nonneg _ _)
    (PlogWf_range _ _ HwF0)
  icases full_match γ F0 G (W64 (plogLastIndexZ base0 F0)) HwF0 HwG (by rw [Hcl]; rfl)
    (by rw [Hcl, HGl]) $$ HrF0 HrG with %HmG
  by_cases Hnk : uint.Z n ≤ uint.Z kw
  · icases cq_agreeR γ γr t r Lc n tk nk n F Gk rk HrkB (Int.le_refl _) (by omega)
      $$ HS HW Hcq Hqk Hrk with %Hag
    ipureintro
    rw [← HmG n (by omega), ← HmK n Hnk, ← Hag n (Int.le_refl _), HFn]
  · icases cq_agreeR γ γr t r Lc n tk nk kw F Gk rk HrkB (by omega) Hkn
      $$ HS HW Hcq Hqk Hrk with %Hag
    have HsF : (plogTermAt base0 F kw).isSome :=
      full_term_at_some F kw n (by rw [HFn]; rfl) (by omega)
    icases full_take_eq γ F F0 kw HwF HwF0 HsF
      ((Hag kw (Int.le_refl _)).trans (HmK kw (Int.le_refl _))) $$ HrF HrF0 with %Htk
    exact (far_newer HI1 Htk Hcc).elim

/-- The far case "older winner" (`lc_far_older`): the commit fact's witness `(tw, aw)`, `tw ≤ t`
(`WitOk`'s bound `t + 1`, unchanged by R), goes to `lc_adjR` at the same leader: the hypothesis
below `(tw, r)` is implied by the one below `(t, r)` (`LcBelow_le`). -/
theorem lc_far_olderR (γ : RaftNames) (γr : RankNames) (T t : w64) (F : List EntryM) (a : w64)
    (c : w64) (F0 : List EntryM) (kw : w64) (cW : CfgM) (V : GSet w64) (MW : DecMap) (r : Nat)
    (Lc : LcBelow (GF := GF) γ γr t r) :
    uint.Z t < uint.Z T → CampOk T F0 →
    ConfI1 F0 (uint.Z kw).toNat →
    CfgAt γ MW (F0.take (uint.Z kw).toNat) cW → JQuorum cW V →
    confCount (F0.take (uint.Z kw).toNat) + 2 ≤ confCount (F.take (uint.Z a).toNat) →
    γ.reBoot <+: F →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cqDyn γ t F a -∗ isWin γ c T V -∗
      winRank γr T r -∗ isCamp γ c T F0 -∗
      logRecs γ base0 F0 -∗ isCommitted γ (F0.take (uint.Z kw).toNat) -∗ decLb γ MW -∗
      ⌜False⌝ := by
  intro HtT Hcok HI1 HcfgW HjW Hcc HbF
  iintro HS #HW #Hd #Hwin #Hrk #Hc #HrF0 #HcF0 #HMW
  have HwF0 := Hcok.1
  iunfold cqDyn at Hd
  icases Hd with ⟨-, #Hwit⟩
  obtain ⟨k2, hk2, hp2, hc2⟩ :=
    exists_confPos F (uint.Z a).toNat (confCount (F0.take (uint.Z kw).toNat) + 1) (by omega)
  rcases Nat.lt_or_ge k2 γ.reBoot.length with Hb | Hb
  · icases isCamp_boot γ c T F0 $$ Hc with %HbF0
    ipureintro
    exact far_older HI1 (by rw [take_of_prefix HbF0.1 (by omega), take_of_prefix HbF (by omega)])
      hp2 hc2
  ihave Hw := Hwit $$ %k2 %(And.intro hp2 hk2) %Hb
  icases Hw with ⟨%tw, %nw, %Gw, %aw, %cw, %qw, %Hwo, #Hcqw⟩
  icases cqAt_parts γ tw nw Gw aw cw qw $$ Hcqw with ⟨%MHcqw, %Hpw, #HMHcqw, -, #HcGw, #Hackw, -⟩
  icases isCommitted_agree γ _ _ $$ HcGw HcF0 with %Hpre
  obtain ⟨Htw, Hnw, Haw, Hag, Hcw⟩ := Hwo
  have Hcw' : confCount (Gw.take (uint.Z aw).toNat) = confCount (F0.take (uint.Z kw).toNat) + 1 := by
    rw [Hcw, hc2]
  icases decLb_compat γ MHcqw MW $$ [HMHcqw HMW] with %Hcm
  · iframe HMHcqw HMW
  have Hov := CfgAt.overlap_adj Hcm Hpre (by omega) (by omega) Hpw.2.2.1 HcfgW
  have Hmeet := Hov qw V Hpw.2.2.2 HjW
  ihave #Hcqw' := cqAt_cq γ _ _ _ _ _ _ $$ Hcqw
  -- the edge: `(tw, r)` with `tw ≤ t`
  have Lcw : LcBelow (GF := GF) γ γr tw r := LcBelow_le γ γr t tw r (by omega) Lc
  icases lc_adjR γ γr T tw nw Gw c F0 F0 qw V r Lcw (by omega) HwF0 (camp_last T F0 Hcok) Hmeet
    $$ HS HW Hcqw' Hackw Hwin Hrk Hc HrF0 with %HF0nw
  icases cq_full γ tw nw Gw $$ Hcqw' with ⟨%HwGw, #HrGw⟩
  icases full_take_eq γ Gw F0 nw HwGw HwF0 (by rw [Hpw.1]; rfl) (by rw [Hpw.1, HF0nw])
    $$ HrGw HrF0 with %Htk
  ipureintro
  refine far_older HI1 ?_ hp2 hc2
  rw [take_agree_le Htk.symm (by omega), Hag]

/-- One step of the induction: `LcR` at `(t, r)` from the hypothesis below it. The case split of
`lc_core` (static; dynamic adjacent; far newer; far older), every edge through `LcBelow`. -/
theorem lc_rank_step (γ : RaftNames) (γr : RankNames) (t : w64) (r : Nat)
    (Lc : LcBelow (GF := GF) γ γr t r) : LcR (GF := GF) γ γr t r := by
  unfold LcR
  intro T n F c V F0 G HtT HwG HGl
  iintro HS #HW #Hcq #Hwin #Hrk #Hc #HrG
  icases cq_cqAt γ t n F $$ Hcq with ⟨%a, %cQ, %q, #Hcqa⟩
  icases cqAt_parts γ t n F a cQ q $$ Hcqa with ⟨%MHcqa, %Hq, #HMHcqa, -, -, #Hacks, -⟩
  icases isWin_core γ c T V $$ Hwin with ⟨%cW, #Hcore⟩
  iunfold isWinCore at Hcore
  icases Hcore with ⟨%γw, %F0w, %kw, %MW, %Hw, #HcK, -, #Hvs, #HMW⟩
  cases HD : γ.dyn with
  | none =>
    have Hmeet := CfgAt.overlap (RaftNames.dyn_eq_none.1 HD) Hq.2.2.1 Hw.2.2 q V Hq.2.2.2 Hw.2.1
    iapply lc_adjR γ γr T t n F c F0 G q V r Lc HtT HwG HGl Hmeet $$ HS HW Hcq Hacks Hwin Hrk Hc HrG
  | some D =>
  have Hdyn : γ.reDyn ≠ none := fun h => by rw [RaftNames.dyn_none h] at HD; cases HD
  icases cqAt_parts γ t n F a cQ q $$ Hcqa with ⟨%MHcqa2, -, -, -, #HcF, -, #HdF⟩
  ihave #HdF' := dynOn_elim γ _ Hdyn $$ HdF
  ihave #HdF2 := HdF'
  iunfold cqDyn at HdF2
  icases HdF2 with ⟨%HI1F, -⟩
  -- the winner's campaign's dynamic facts, from a vote of its quorum (`campDyn`, unchanged)
  obtain ⟨v0, Hv0⟩ := CfgAt.member Hw.2.2 Hw.2.1
  ihave #Hv0v := BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v T c)
    ((GMap.elem_of_gset _ _).mp Hv0) $$ Hvs
  ihave #Hj := votesTblR_just γ γr v0 T c $$ HS Hv0v
  iunfold voteJustR at Hj
  icases Hj with ⟨%mj, %Fvj, %Fcj, -, -, -, -, -, -, #Hcdj⟩
  ihave #Hcd := dynOn_elim γ _ Hdyn $$ Hcdj
  iunfold campDyn at Hcd
  icases Hcd with ⟨%kc, %tmc, %Hcp, #HcKc, #HrF0c, -⟩
  icases isCampK_agree γ c T F0w Fcj kw kc $$ HcK HcKc with %Hag
  obtain ⟨rfl, rfl⟩ := Hag
  ihave #Hc' := isCampK_camp γ c T F0w kw $$ HcK
  icases isCamp_agree γ c T F0 F0w $$ Hc Hc' with %HF0
  subst HF0
  icases isCamp_ok γ c T F0 $$ Hc with %Hcok
  icases isCampK_k_le γ c T F0 kw $$ HcK with %Hkle
  ihave #HcF0 := isCampK_committed γ c T F0 kw $$ HcK
  icases isCommitted_agree γ _ _ $$ HcF HcF0 with %Hpre
  by_cases Hadj : confCount (F.take (uint.Z a).toNat) ≤ confCount (F0.take (uint.Z kw).toNat) + 1 ∧
      confCount (F0.take (uint.Z kw).toNat) ≤ confCount (F.take (uint.Z a).toNat) + 1
  · icases decLb_compat γ MHcqa MW $$ [HMHcqa HMW] with %Hcm
    · iframe HMHcqa HMW
    have Hmeet := CfgAt.overlap_adj Hcm Hpre Hadj.2 Hadj.1 Hq.2.2.1 Hw.2.2 q V Hq.2.2.2 Hw.2.1
    iapply lc_adjR γ γr T t n F c F0 G q V r Lc HtT HwG HGl Hmeet $$ HS HW Hcq Hacks Hwin Hrk Hc HrG
  · rcases (by omega : confCount (F.take (uint.Z a).toNat) + 2 ≤ confCount (F0.take (uint.Z kw).toNat) ∨
        confCount (F0.take (uint.Z kw).toNat) + 2 ≤ confCount (F.take (uint.Z a).toNat))
      with Hfar | Hfar
    · -- the campaign's certificate, from the winner's `winOrd`
      icases rankW_win γ γr c T V $$ HW Hwin with ⟨%r', #Hrk', #Hord⟩
      icases winRank_agree γr T r r' $$ Hrk Hrk' with %Hrr
      subst Hrr
      iunfold winOrd at Hord
      icases Hord with ⟨-, -, #Hcert⟩
      ihave #Hcert' := dynOn_elim γ _ Hdyn $$ Hcert
      icases Hcert' with ⟨%F0x, %kx, #HcKx, #Hcr⟩
      icases isCampK_agree γ c T F0 F0x kw kx $$ HcK HcKx with %Hagx
      obtain ⟨rfl, rfl⟩ := Hagx
      iapply lc_far_newerR γ γr T t n F a F0 G kw r Lc HtT HwG HGl Hcok Hkle HI1F Hfar
        $$ HS HW Hcq HrF0c Hcr HrG
    · icases cq_boot γ t n F $$ Hcq with %HbF
      icases lc_far_olderR γ γr T t F a c F0 kw cW V MW r Lc HtT Hcok Hcp.2.1 Hw.2.2 Hw.2.1 Hfar HbF.1
        $$ HS HW HdF' Hwin Hrk Hc HrF0c HcF0 HMW with %Hf
      exact Hf.elim

/-- **The measure**: `LcR` at every commit term and rank, by induction on the commit term and,
inside, on the rank (lexicographic). -/
theorem lc_rank_all (γ : RaftNames) (γr : RankNames) :
    ∀ (N : Nat) (t : w64), (uint.Z t).toNat < N → ∀ (r : Nat), LcR (GF := GF) γ γr t r := by
  intro N
  induction N with
  | zero => intro t h; omega
  | succ N ihN =>
    intro t ht
    have key : ∀ (R r : Nat), r < R → LcR (GF := GF) γ γr t r := by
      intro R
      induction R with
      | zero => intro r h; omega
      | succ R ihR =>
        intro r hr
        apply lc_rank_step
        unfold LcBelow
        intro t' r' h
        rcases h with h | ⟨h1, h2⟩
        · exact ihN t' (by have := uint_Z_nonneg t'; omega) r'
        · have : t' = t := uint_Z_inj.mp h1
          subst this
          exact ihR r' (by omega)
    intro r
    exact key (r + 1) r (by omega)

theorem lc_rank (γ : RaftNames) (γr : RankNames) (t : w64) (r : Nat) : LcR (GF := GF) γ γr t r :=
  lc_rank_all γ γr _ t (Nat.lt_succ_self _) r

theorem lc_below_all (γ : RaftNames) (γr : RankNames) (t : w64) (B : Nat) :
    LcBelow (GF := GF) γ γr t B :=
  fun t' r' _ => lc_rank γ γr t' r'

/-- `lc_core`'s statement (over `isLeader`), under R. -/
theorem lc_coreR (γ : RaftNames) (γr : RankNames) (T t n : w64) (F : List EntryM) (c : w64)
    (F0 G : List EntryM) :
    uint.Z t < uint.Z T → PlogWf base0 G →
    plogTermAt base0 G (W64 (plogLastIndexZ base0 F0)) = some (plogLast base0 F0).term' →
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ cq γ t n F -∗ isLeader γ c T -∗ isCamp γ c T F0 -∗
      logRecs γ base0 G -∗ ⌜plogTermAt base0 G n = some t⌝ := by
  intro HtT HwG HGl
  iintro HS #HW #Hcq #Hl #Hc #HrG
  iunfold isLeader at Hl
  icases Hl with ⟨%V, #Hwin⟩
  icases rankW_win γ γr c T V $$ HW Hwin with ⟨%r, #Hrk, -⟩
  iapply lc_rank γ γr t r T n F c V F0 G HtT HwG HGl $$ HS HW Hcq Hwin Hrk Hc HrG

/-! ### Item 2: election safety at registration (`win_fresh`), repair 2 included -/

/-- `winner_campDyn` over `votesTblR`. -/
theorem winner_campDynR (γ : RaftNames) (γr : RankNames) (c T : w64) (V : GSet w64)
    (F0 : List EntryM) (k : w64) (Hdyn : γ.reDyn ≠ none) (Hne : ∃ v, v ∈ V) :
    ⊢ votesTblR (GF := GF) γ γr -∗ ([∗map] x ↦ _u ∈ toMap V, isVote γ x T c) -∗
      isCampK γ c T F0 k -∗
      ∃ tmc, ⌜uint.Z tmc < uint.Z T ∧ ConfI1 F0 (uint.Z k).toNat ∧ PlogWf base0 F0⌝ ∗
        logRecs γ base0 F0 ∗ commitIn γ F0 k tmc := by
  iintro HS #Hvs #HcK
  obtain ⟨v0, Hv0⟩ := Hne
  ihave #Hv0v := BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v T c)
    ((GMap.elem_of_gset _ _).mp Hv0) $$ Hvs
  ihave #Hj := votesTblR_just γ γr v0 T c $$ HS Hv0v
  iunfold voteJustR at Hj
  icases Hj with ⟨%mj, %Fvj, %Fcj, -, -, -, -, -, -, #Hcdj⟩
  ihave #Hcd := dynOn_elim γ _ Hdyn $$ Hcdj
  iunfold campDyn at Hcd
  icases Hcd with ⟨%kc, %tmc, %Hcp, #HcKc, #HrF0c, #HcmF0⟩
  icases isCampK_agree γ c T F0 Fcj k kc $$ HcK HcKc with %Hag
  obtain ⟨rfl, rfl⟩ := Hag
  iexists tmc
  iframe HrF0c HcmF0
  ipureintro; exact Hcp

/-- `win_fresh` under R: the new winner `id`'s votes at clocks `≤ n` and its campaign's last term's
rank `< n` (`winOrd`'s conjuncts at the clock `n` it is registered at, `winOrd_establish`). Both far
cases use the full `lc_rank` (registered leaders only), so nothing here is inside the induction. -/
theorem win_freshR (γ : RaftNames) (γr : RankNames) (id T : w64) (c : CfgM) (V : GSet w64)
    (n : Nat) (F0n : List EntryM) :
    ⊢ votesTblR (GF := GF) γ γr -∗ rankW γ γr -∗ isWinCore γ id T c V -∗ votesClk γr V T n -∗
      isCamp γ id T F0n -∗ campLastRank γ γr F0n n -∗
      ∀ (id' : w64) (c' : CfgM) (q' : GSet w64),
        isWinCore γ id' T c' q' -∗ T ↪[γ.reTbl]□ (((id', c'), q') : WinRec) -∗
        ⌜∃ v, v ∈ V ∧ v ∈ q'⌝ := by
  iintro HS #HW #H #HVc #Hcn #HCn %id' %c' %q' #H' #Hf'
  ihave #Hwin' : isWin γ id' T q' $$ []
  · unfold isWin; iexists c'; iframe H' Hf'
  iunfold isWinCore at H H'
  icases H with ⟨%γw, %F0, %k, %MW, %Hw, #HcK, -, #Hvs, #HMW⟩
  icases H' with ⟨%γw', %F0', %k', %MW', %Hw', #HcK', -, #Hvs', #HMW'⟩
  cases HD : γ.dyn with
  | none =>
    ipureintro
    exact CfgAt.overlap (RaftNames.dyn_eq_none.1 HD) Hw.2.2 Hw'.2.2 V q' Hw.2.1 Hw'.2.1
  | some D =>
  have Hdyn : γ.reDyn ≠ none := fun h => by rw [RaftNames.dyn_none h] at HD; cases HD
  ihave #Hc : isCamp γ id T F0 $$ []
  · iapply isCampK_camp $$ HcK
  ihave #Hc' : isCamp γ id' T F0' $$ []
  · iapply isCampK_camp $$ HcK'
  icases isCamp_agree γ id T F0n F0 $$ Hcn Hc with %HF0n
  subst HF0n
  icases winner_campDynR γ γr id T V F0n k Hdyn (CfgAt.member Hw.2.2 Hw.2.1) $$ HS Hvs HcK
    with ⟨%tmc, %Hcp, #HrF0, #HcmF0⟩
  icases winner_campDynR γ γr id' T q' F0' k' Hdyn (CfgAt.member Hw'.2.2 Hw'.2.1) $$ HS Hvs' HcK'
    with ⟨%tmc', %Hcp', #HrF0', #HcmF0'⟩
  icases isCamp_ok γ id T F0n $$ Hc with %Hcok
  icases isCamp_ok γ id' T F0' $$ Hc' with %Hcok'
  ihave #HcF0 := isCampK_committed γ id T F0n k $$ HcK
  ihave #HcF0' := isCampK_committed γ id' T F0' k' $$ HcK'
  icases isCommitted_agree γ _ _ $$ HcF0 HcF0' with %Hpre
  by_cases Hadj : confCount (F0n.take (uint.Z k).toNat) ≤ confCount (F0'.take (uint.Z k').toNat) + 1 ∧
      confCount (F0'.take (uint.Z k').toNat) ≤ confCount (F0n.take (uint.Z k).toNat) + 1
  · icases decLb_compat γ MW MW' $$ [HMW HMW'] with %Hcm
    · iframe HMW HMW'
    ipureintro
    exact CfgAt.overlap_adj Hcm Hpre Hadj.2 Hadj.1 Hw.2.2 Hw'.2.2 V q' Hw.2.1 Hw'.2.1
  rcases (by omega : confCount (F0'.take (uint.Z k').toNat) + 2 ≤ confCount (F0n.take (uint.Z k).toNat) ∨
      confCount (F0n.take (uint.Z k).toNat) + 2 ≤ confCount (F0'.take (uint.Z k').toNat)) with Hfar | Hfar
  · -- the table's winner is older: `lc_adjR` at the table's winner (registered), full `lc_rank`
    obtain ⟨k2, hk2, hp2, hc2⟩ :=
      exists_confPos F0n (uint.Z k).toNat (confCount (F0'.take (uint.Z k').toNat) + 1) (by omega)
    ihave #Hws := commitIn_w γ F0n k tmc Hdyn $$ HcmF0
    iunfold witsB at Hws
    rcases Nat.lt_or_ge k2 γ.reBoot.length with Hb | Hb
    · icases isCamp_boot γ id T F0n $$ Hc with %HbF0
      icases isCamp_boot γ id' T F0' $$ Hc' with %HbF0'
      ipureintro; exfalso
      exact far_older Hcp'.2.1
        (by rw [take_of_prefix HbF0'.1 (by omega), take_of_prefix HbF0.1 (by omega)]) hp2 hc2
    ihave Hw2 := Hws $$ %k2 %(And.intro hp2 hk2) %Hb
    icases Hw2 with ⟨%tw, %nw, %Gw, %aw, %cw, %qw, %Hwo, #Hcqw⟩
    icases cqAt_parts γ tw nw Gw aw cw qw $$ Hcqw with ⟨%MHcqw, %Hpw, #HMHcqw, -, #HcGw, #Hackw, -⟩
    icases isCommitted_agree γ _ _ $$ HcGw HcF0' with %Hpre2
    obtain ⟨Htw, Hnw, Haw, Hag, Hcw⟩ := Hwo
    have Hcw' : confCount (Gw.take (uint.Z aw).toNat) = confCount (F0'.take (uint.Z k').toNat) + 1 := by
      rw [Hcw, hc2]
    icases decLb_compat γ MHcqw MW' $$ [HMHcqw HMW'] with %Hcm
    · iframe HMHcqw HMW'
    have Hmeet := CfgAt.overlap_adj Hcm Hpre2 (by omega) (by omega) Hpw.2.2.1 Hw'.2.2 qw q'
      Hpw.2.2.2 Hw'.2.1
    ihave #Hcqw' := cqAt_cq γ _ _ _ _ _ _ $$ Hcqw
    icases rankW_win γ γr id' T q' $$ HW Hwin' with ⟨%r', #Hrk', -⟩
    icases lc_adjR γ γr T tw nw Gw id' F0' F0' qw q' r' (lc_below_all γ γr tw r') (by omega)
      Hcok'.1 (camp_last T F0' Hcok') Hmeet $$ HS HW Hcqw' Hackw Hwin' Hrk' Hc' HrF0' with %HF0nw
    icases cq_full γ tw nw Gw $$ Hcqw' with ⟨%HwGw, #HrGw⟩
    icases full_take_eq γ Gw F0' nw HwGw Hcok'.1 (by rw [Hpw.1]; rfl) (by rw [Hpw.1, HF0nw])
      $$ HrGw HrF0' with %Htk
    ipureintro
    exfalso
    refine far_older Hcp'.2.1 ?_ hp2 hc2
    rw [take_agree_le Htk.symm (by omega), Hag]
  · -- the new winner is older (repair 2): `lc_adj_genR` at the new winner, `B := n`. Its votes were
    -- cast at clocks `≤ n`; a history naming the table's winner of `T` names a registered leader,
    -- covered by the full `lc_rank`. No `d` branch.
    obtain ⟨k2, hk2, hp2, hc2⟩ :=
      exists_confPos F0' (uint.Z k').toNat (confCount (F0n.take (uint.Z k).toNat) + 1) (by omega)
    ihave #Hws := commitIn_w γ F0' k' tmc' Hdyn $$ HcmF0'
    iunfold witsB at Hws
    rcases Nat.lt_or_ge k2 γ.reBoot.length with Hb | Hb
    · icases isCamp_boot γ id T F0n $$ Hc with %HbF0
      icases isCamp_boot γ id' T F0' $$ Hc' with %HbF0'
      ipureintro; exfalso
      exact far_older Hcp.2.1
        (by rw [take_of_prefix HbF0.1 (by omega), take_of_prefix HbF0'.1 (by omega)]) hp2 hc2
    ihave Hw2 := Hws $$ %k2 %(And.intro hp2 hk2) %Hb
    icases Hw2 with ⟨%tw, %nw, %Gw, %aw, %cw, %qw, %Hwo, #Hcqw⟩
    icases cqAt_parts γ tw nw Gw aw cw qw $$ Hcqw with ⟨%MHcqw, %Hpw, #HMHcqw, -, #HcGw, #Hackw, -⟩
    icases isCommitted_agree γ _ _ $$ HcGw HcF0 with %Hpre2
    obtain ⟨Htw, Hnw, Haw, Hag, Hcw⟩ := Hwo
    have Hcw' : confCount (Gw.take (uint.Z aw).toNat) = confCount (F0n.take (uint.Z k).toNat) + 1 := by
      rw [Hcw, hc2]
    icases decLb_compat γ MHcqw MW $$ [HMHcqw HMW] with %Hcm
    · iframe HMHcqw HMW
    have Hmeet := CfgAt.overlap_adj Hcm Hpre2 (by omega) (by omega) Hpw.2.2.1 Hw.2.2 qw V
      Hpw.2.2.2 Hw.2.1
    ihave #Hcqw' := cqAt_cq γ _ _ _ _ _ _ $$ Hcqw
    icases cq_full γ tw nw Gw $$ Hcqw' with ⟨%HwGw, #HrGw⟩
    icases lc_adj_genR γ γr T tw nw Gw id F0n F0n qw V n (lc_below_all γ γr tw n) (by omega)
      Hcok.1 (camp_last T F0n Hcok) Hmeet $$ HS HW Hcqw' Hackw Hvs HVc HCn Hc HrF0 with %HF0nw
    icases full_take_eq γ Gw F0n nw HwGw Hcok.1 (by rw [Hpw.1]; rfl) (by rw [Hpw.1, HF0nw])
      $$ HrGw HrF0 with %Htk
    ipureintro
    exfalso
    refine far_older Hcp.2.1 ?_ hp2 hc2
    rw [take_agree_le Htk.symm (by omega), Hag]

/-! ### Item 2: `winOrd` from the facts in hand at registration -/

/-- The votes' conjunct: each vote's clock is at most the clock's current value `n`. -/
theorem votesClk_establish (γ : RaftNames) (γr : RankNames) (E : CoPset) (T id : w64)
    (V : GSet w64) (n : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γr.clk 1 n ∗ votesTblR γ γr -∗
      ([∗map] v ↦ _u ∈ toMap V, isVote γ v T id) ={E}=∗
      (monoNatAuthOwn γr.clk 1 n ∗ votesTblR γ γr) ∗ votesClk γr V T n := by
  iintro HR #Hvs
  unfold votesClk
  iapply bigSepM_fupd_thread E iprop(monoNatAuthOwn (GF := GF) γr.clk 1 n ∗ votesTblR γ γr)
    (fun v _ => isVote (GF := GF) γ v T id)
    (fun v _ => iprop(∃ m, vclk (GF := GF) γr v T m ∗ ⌜m ≤ n⌝)) (toMap V) $$ [] HR Hvs
  imodintro
  iintro %v %u ⟨Ha, HS⟩ #Hv
  ihave #Hj := votesTblR_just γ γr v T id $$ HS Hv
  iunfold voteJustR at Hj
  icases Hj with ⟨%m, %Fv, %Fc, #Hvc, #Hlb, -⟩
  iunfold clkLb at Hlb
  icases monoNatLbOwn_valid γr.clk 1 n m $$ Ha Hlb with %Hmn
  imodintro
  iframe Ha HS
  iexists m
  iframe Hvc
  ipureintro; exact Hmn.2

/-- The campaign's last term's conjunct, from the campaign log's records (the winner's log at its
win is its campaign log): its leader is registered, so its rank is below the clock. -/
theorem campLastRank_establish (γ : RaftNames) (γr : RankNames) (id T : w64) (F0 : List EntryM)
    (n : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γr.clk 1 n -∗ rankW γ γr -∗ isCamp γ id T F0 -∗ logRecs γ base0 F0 -∗
      monoNatAuthOwn γr.clk 1 n ∗ campLastRank γ γr F0 n := by
  iintro Ha #HW #Hc #HrF0
  icases isCamp_ok γ id T F0 $$ Hc with %Hcok
  obtain ⟨HwF0, HltF0⟩ := Hcok
  by_cases Hpos : 0 < plogLastIndexZ base0 F0
  rotate_left
  · iframe Ha
    unfold campLastRank
    imodintro
    iintro %ldr' %Hp
    exact absurd Hp Hpos
  have Hic : uint.Z (W64 (plogLastIndexZ base0 F0)) = plogLastIndexZ base0 F0 :=
    uint_Z_W64 _ (plogLastIndexZ_nonneg _ _) (PlogWf_range _ _ HwF0)
  have Hcl := camp_last T F0 ⟨HwF0, HltF0⟩
  have Hrng := uint_Z_lt (W64 (plogLastIndexZ base0 F0))
  have HL0 : plogLastIndexZ base0 F0 = F0.length := by
    unfold plogLastIndexZ; rw [base0_index]; omega
  obtain ⟨x, Hx⟩ : ∃ x, F0[(uint.Z (W64 (plogLastIndexZ base0 F0)) - 1).toNat]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  icases logRecs_lookup γ F0 _ x Hx (by omega) $$ HrF0 with ⟨%pt, -, #Hxr⟩
  have Hxt : x.Term' = (plogLast base0 F0).term' := by
    rw [plogTermAt_lookup base0 F0 _ _ x Hx (by rw [base0_index]; omega)] at Hcl
    exact Option.some.inj Hcl
  unfold isEntryR
  icases Hxr with (⟨%ldr, %γt, %b, %l0, %F0c, #Hlc, -⟩ | ⟨%Hb, -⟩)
  · rw [Hxt]
    iunfold isLeader at Hlc
    icases Hlc with ⟨%Vc, #Hwinc⟩
    icases rankW_win γ γr ldr (plogLast base0 F0).term' Vc $$ HW Hwinc with ⟨%rc, #Hrc, -⟩
    icases winRank_lt γr _ rc n $$ Ha Hrc with %Hrcn
    iframe Ha
    unfold campLastRank
    imodintro
    iintro %ldr' %- #Hl'
    iexists rc
    iframe Hrc
    ipureintro; exact Hrcn
  · -- a boot entry: no leader of its term (`1`)
    iframe Ha
    unfold campLastRank
    imodintro
    iintro %ldr' %- #Hl'
    icases isLeader_boot γ ldr' _ $$ Hl' with %H2
    have H2' := H2 (BootRec_ne _ _ _ Hb)
    have Hx1 : uint.Z (plogLast base0 F0).term' = 1 := by rw [← Hxt, Hb.2.2.1]; rfl
    exfalso; omega

/-- The certificate's conjunct (dynamic): the campaign's `commitIn` (from a vote's `campDyn`), its
commit fact's leader registered, so below the clock. -/
theorem certR_establish (γ : RaftNames) (γr : RankNames) (F0 : List EntryM) (k tm : w64) (n : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γr.clk 1 n -∗ rankW γ γr -∗ commitIn γ F0 k tm -∗
      monoNatAuthOwn γr.clk 1 n ∗ certR γ γr F0 k n := by
  iintro Ha #HW #Hcm
  ihave #Hj := commitIn_j γ F0 k tm $$ Hcm
  iunfold commitJ at Hj
  icases Hj with (%Hk0 | ⟨%tk, %nk, %Gk, #Hqk, %Hk⟩)
  · iframe Ha
    unfold certR
    ileft; ipureintro; exact Hk0
  icases cq_base γ tk nk Gk $$ Hqk with ⟨-, #Hfl⟩
  icases leadFull_camp γ tk Gk $$ Hfl with ⟨%ldr, %F0k, #Hl, -, -⟩
  iunfold isLeader at Hl
  icases Hl with ⟨%Vk, #Hwink⟩
  icases rankW_win γ γr ldr tk Vk $$ HW Hwink with ⟨%rk, #Hrk, -⟩
  icases winRank_lt γr tk rk n $$ Ha Hrk with %Hrkn
  iframe Ha
  unfold certR
  iright
  iexists tk, nk, Gk, rk
  iframe Hqk Hrk
  ipureintro; exact ⟨Hrkn, Hk.1, Hk.2.2⟩

/-- `winOrd γ γr id T V n` at the registration, the clock at `n`: from the clock's authority, the
vote table, the winner's record and its campaign log's records. -/
theorem winOrd_establish (γ : RaftNames) (γr : RankNames) (E : CoPset) (id T : w64) (c : CfgM)
    (V : GSet w64) (F0 : List EntryM) (n : Nat) :
    ⊢ monoNatAuthOwn (GF := GF) γr.clk 1 n -∗ votesTblR γ γr -∗ rankW γ γr -∗ isWinCore γ id T c V -∗
      isCamp γ id T F0 -∗ logRecs γ base0 F0 ={E}=∗
      monoNatAuthOwn γr.clk 1 n ∗ votesTblR γ γr ∗ winOrd γ γr id T V n := by
  iintro Ha HS #HW #Hw #Hc #HrF0
  ihave #Hw0 := Hw
  iunfold isWinCore at Hw0
  icases Hw0 with ⟨%γw, %F0w, %kw, %MW, %Hwp, #HcK, -, #Hvs, -⟩
  imod votesClk_establish γ γr E T id V n $$ [Ha HS] Hvs with ⟨⟨Ha, HS⟩, #HVc⟩
  · iframe Ha HS
  icases campLastRank_establish γ γr id T F0 n $$ Ha HW Hc HrF0 with ⟨Ha, #HC⟩
  by_cases Hdyn : γ.reDyn = none
  · imodintro
    iframe Ha HS
    unfold winOrd
    iframe HVc
    isplitr
    · iexists F0; iframe Hc HC
    · unfold dynOn; ileft; ipureintro; exact Hdyn
  · ihave #Hcd := winner_campDynR γ γr id T V F0w kw Hdyn (CfgAt.member Hwp.2.2 Hwp.2.1)
      $$ HS Hvs HcK
    icases Hcd with ⟨%tmc, -, -, #HcmF0⟩
    icases certR_establish γ γr F0w kw tmc n $$ Ha HW HcmF0 with ⟨Ha, #Hcr⟩
    imodintro
    iframe Ha HS
    unfold winOrd
    iframe HVc
    isplitr
    · iexists F0; iframe Hc HC
    · unfold dynOn; iright; iexists F0w, kw; iframe HcK Hcr

end ghost

end LcRank
end EtcdGrove
end Perennial

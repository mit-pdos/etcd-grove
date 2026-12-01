/-
(hraft_robust L0, R1 §1.3–§3; stage R2 proves it) **The crash laws of one server**: opening its crash
invariant `srvDurInv` (with the generation's crash token), the views' agreement and update, arming a
generation (`raft_arm`, at boot, before the generation's WP) and the crash (`raft_crash`: the next
generation's vacant state from the dead one's, firing its pending steps).

The definitions (`SrvDur`, `durBody`, `srvDurInv`, the views `srvV`/`srvVP`/`stV`/`termV`/`cidxV`,
`Pend`/`winRes`) are in `core/Defs.lean`. Statements marked "(R2)" are proved by stage R2; their exact
form may be refined there (with the lead's OK, `/shared/tmp/ps2/hraft/robust/HANDOFF.md`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft

open proto gprot

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

variable (γ : GNames) (rc : RCtx GF) (i : SID)

/-! ## Opening the crash invariant -/

/-- **Opening `srvDurInv`** with the generation's crash token (`inv_nc_acc`): the crash state's
body, and the closing update. The generic accessor; the laws below are its uses. -/
theorem durAcc {E : CoPset} (hE : ↑durN ⊆ E) :
    srvDurInvRaw γ rc i ⊢ |NC={E, E \ ↑durN}=> ▷ (∃ X : SrvDur, durBody γ rc i X) ∗
      (▷ (∃ X : SrvDur, durBody γ rc i X) ={E \ ↑durN, E}=∗ True) := by
  unfold srvDurInvRaw
  exact inv_nc_acc hE

/-! ## The body's timeless core and its stores

`durBody` minus the stores' client authorities and `latestDur` (which mention the client's
predicates, not known to be timeless) is timeless: opening `srvDurInv` strips its later. -/

/-- (R2) `latApplOk` over the fields it reads. -/
def latApplF (rc : RCtx GF) (lat : SnapLatest) (pend : Option (Nat × Nat × GoString))
    (dp : Option DiscPend) : IProp GF :=
  match lat with
  | none => iprop(True)
  | some (m, _) => iprop(⌜pend ≠ none ∨ dp ≠ none⌝ ∨ applLb rc (uint.nat m.Index'))

theorem latApplOk_eq (rc : RCtx GF) (X : SrvDur) : latApplOk rc X = latApplF rc X.lat X.pend X.dp := by
  unfold latApplOk latApplF; rfl

/-- (R2) The boot pin after the boot (`bootOver`): the latest snapshot's `lastApplied` bound. -/
def bootPinF (rc : RCtx GF) (lat : SnapLatest) (pend : Option (Nat × Nat × GoString))
    (dp : Option DiscPend) : IProp GF :=
  latApplF rc lat pend dp

/-- (R2) **The timeless part of `durBody`**: gprot's halves, the views' halves, the couplings, the
compaction bound, the pending-install record's half and the pending steps' premises. -/
def durCore (X : SrvDur) : IProp GF :=
  iprop(srvOwn γ i X.s ∗ durView γ i (1 : Qp).half X.s.dur.1 ∗ logCouple γ i X.s.log ∗
    termCouple γ i X.s.term ∗ cidxCouple γ i X.s.cidx ∗
    ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗ ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged) ∗
    tvOwn γ rc i X.s.term X.tp ∗ ghostVar rc.dur.cv (1 : Qp).half X.s.cidx ∗
    ⌜logOk rc.fx X.A X.s.log X.lo ∧ X.lo ≤ X.c + 1 ∧ voteMatches X.D X.s ∧ termDurOk X.D X.s X.tp ∧
      uint.nat X.A.ci ≤ X.s.dur.1 ∧ (((∀ d, X.dp = some d → X.lo ≤ d.x) ∧
      (∀ x st id, X.pend = some (x, st, id) → (∃ ℓ, X.dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch X.s.log x st ∧ x ≤ X.s.dur.1)) ∧ X.lo ≤ latIdxD X.lat + 1) ∧
      ((∀ d, X.dp = some d → X.c < d.x) ∧ ((X.tp = none ∨ X.dp = none) ∧
        (∀ d, X.dp = some d → ∃ m b, X.lat = some (m, b) ∧ uint.nat m.Index' = d.x ∧ uint.nat m.Term' = d.st))))⌝ ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗ ghostVar rc.dur.pend (1 : Qp).half X.pend ∗
    tpRes γ X.tp ∗ dpRes γ i X.s X.dp ∗ latLoAuth rc X.lat X.lo ∗
    bootPinF rc X.lat X.pend X.dp ∗ imgDur γ i X.D)

/-- (R2) **The rest of `durBody`**: the stores' client authorities and what raft keeps about the
snapshot store (`latestDur`). -/
def durStores (X : SrvDur) : IProp GF :=
  iprop(rc.ownL X.A ∗ rc.ownS X.D ∗ rc.ownSS X.lat ∗ latestDur γ rc i X.lat X.pend X.dp)

section timeless
open gprot

instance crash_srvOwn_timeless γ i s : Timeless (srvOwn (GF := GF) γ i s) := by
  unfold srvOwn; infer_instance
instance crash_durView_timeless γ i q d : Timeless (durView (GF := GF) γ i q d) := by
  unfold durView; infer_instance
instance crash_logCouple_timeless γ i L : Timeless (logCouple (GF := GF) γ i L) := by
  unfold logCouple; infer_instance
instance crash_termCouple_timeless γ i t : Timeless (termCouple (GF := GF) γ i t) := by
  unfold termCouple; infer_instance
instance crash_cidxCouple_timeless γ i c : Timeless (cidxCouple (GF := GF) γ i c) := by
  unfold cidxCouple; infer_instance
instance crash_compLb_timeless rc c : Timeless (compLb (GF := GF) rc c) := by
  unfold compLb; infer_instance
instance crash_isSrv_timeless γ i : Timeless (isSrv (GF := GF) γ i) := by
  unfold isSrv; infer_instance
instance crash_leaderIs_timeless γ T ℓ : Timeless (leaderIs (GF := GF) γ T ℓ) := by
  unfold leaderIs; infer_instance
instance crash_candIs_timeless γ c T li lt : Timeless (candIs (GF := GF) γ c T li lt) := by
  unfold candIs; infer_instance
instance crash_termLb_timeless γ i t : Timeless (termLb (GF := GF) γ i t) := by
  unfold termLb; infer_instance
instance crash_llogIdx_timeless γ T k e : Timeless (llogIdx (GF := GF) γ T k e) := by
  unfold llogIdx; infer_instance
instance crash_commitIs_timeless γ T k p : Timeless (commitIs (GF := GF) γ T k p) := by
  unfold commitIs; infer_instance
instance crash_pubIs_timeless γ T k : Timeless (pubIs (GF := GF) γ T k) := by
  unfold pubIs; infer_instance
instance crash_termOk_timeless γ t : Timeless (termOk (GF := GF) γ t) := by
  unfold termOk; infer_instance
instance crash_lciOk_timeless γ T lci : Timeless (lciOk (GF := GF) γ T lci) := by
  unfold lciOk; infer_instance
instance crash_aeValid_timeless γ T prev pt ents lci :
    Timeless (aeValid (GF := GF) γ T prev pt ents lci) := by
  unfold aeValid; infer_instance
instance crash_tpRes_timeless γ tp : Timeless (tpRes (GF := GF) γ tp) := by
  unfold tpRes; rcases tp with _ | (_ | _) <;> infer_instance
instance crash_dpRes_timeless γ i s dp : Timeless (dpRes (GF := GF) γ i s dp) := by
  unfold dpRes; rcases dp with _ | _ <;> infer_instance

end timeless

instance crash_latApplF_timeless (rc : RCtx GF) (lat : SnapLatest) (pend : Option (Nat × Nat × GoString))
    (dp : Option DiscPend) : Timeless (latApplF rc lat pend dp) := by
  unfold latApplF applLb; rcases lat with _ | ⟨m, b⟩ <;> infer_instance

instance crash_bootPinF_timeless (rc : RCtx GF) (lat : SnapLatest) (pend : Option (Nat × Nat × GoString))
    (dp : Option DiscPend) : Timeless (bootPinF rc lat pend dp) := by
  unfold bootPinF; infer_instance

instance crash_latLoAuth_timeless (rc : RCtx GF) (lat : SnapLatest) (lo : Nat) :
    Timeless (latLoAuth rc lat lo) := by
  unfold latLoAuth; infer_instance

/-- (hraft_robust lo) Raising the latest snapshot's index in `latLoAuth`. -/
theorem latLoAuth_update (rc : RCtx GF) {lat : SnapLatest} {lo : Nat} (lat' : SnapLatest)
    (h : latIdxD lat ≤ latIdxD lat') :
    ⊢ latLoAuth rc lat lo ==∗ latLoAuth rc lat' lo ∗ monoNatLbOwn rc.dur.lat (latIdxD lat') := by
  iintro H
  iunfold latLoAuth at H
  icases H with ⟨Hl, Hlo⟩
  imod mono_nat_own_update (latIdxD lat') h $$ Hl with ⟨Hl, #Hlb⟩
  imodintro
  iunfold latLoAuth
  iframe; iframe #

/-- (hraft_robust lo) The latest snapshot's index's lower bound, from `latLoAuth`. -/
theorem latLoAuth_get (rc : RCtx GF) {lat : SnapLatest} {lo : Nat} :
    ⊢ latLoAuth rc lat lo -∗ monoNatLbOwn rc.dur.lat (latIdxD lat) := by
  iintro H
  iunfold latLoAuth at H
  icases H with ⟨Hl, -⟩
  iapply monoNatLbOwn_get $$ Hl

/-- (hraft_robust dsc) The log store's lower bound's lower bound (`latLoAuth`). -/
theorem latLoAuth_getLo (rc : RCtx GF) {lat : SnapLatest} {lo : Nat} :
    ⊢ latLoAuth rc lat lo -∗ loLb rc lo := by
  iintro H
  iunfold latLoAuth at H
  icases H with ⟨-, Hl⟩
  unfold loLb
  iapply monoNatLbOwn_get $$ Hl

/-- (hraft_robust lo) The latest snapshot's index's lower bounds are below it (`latLoAuth`). -/
theorem latLoAuth_valid (rc : RCtx GF) {lat : SnapLatest} {lo : Nat} (x : Nat) :
    ⊢ latLoAuth rc lat lo -∗ monoNatLbOwn rc.dur.lat x -∗ ⌜x ≤ latIdxD lat⌝ := by
  iintro H Hb
  iunfold latLoAuth at H
  icases H with ⟨Hl, -⟩
  ihave %h := monoNatLbOwn_valid _ _ _ _ $$ Hl Hb
  ipureintro; exact h.2

instance durCore_timeless (X : SrvDur) : Timeless (durCore γ rc i X) := by
  unfold durCore; infer_instance

/-- (R2) `durBody`, after the boot (`bootOver`), is its core and its stores. -/
theorem durBody_split (X : SrvDur) :
    bootOver rc ∗ durBody γ rc i X ⊢ durCore γ rc i X ∗ durStores γ rc i X := by
  unfold durBody durCore durStores bootPin bootOver
  iintro ⟨#Hbo, H1, H2, H3, H4, H5, H6, H7, H8, H9, HL, HS, HSS, %Hp, %Hq, Hb, Hc, %Hr, %Hs5, Hla, Hl, Hpe, Ht, Hd, Him⟩
  icases Hb with (Hb | ⟨-, Hlo⟩)
  · icombine Hb Hbo gives %h
    exact absurd h.2 (by simp)
  · iframe
    isplitl []
    · ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2, Hq, Hr, Hs5⟩
    unfold bootPinF; rw [← latApplOk_eq]; iexact Hlo

theorem durBody_join (X : SrvDur) :
    bootOver rc ∗ durCore γ rc i X ∗ durStores γ rc i X ⊢ durBody γ rc i X := by
  unfold durBody durCore durStores bootPin bootOver bootPinF
  iintro ⟨#Hbo, ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, %Hp, Hc, Hpe, Ht, Hd, Hla, Hbp, Him⟩, ⟨HL, HS, HSS, Hl⟩⟩
  iframe
  isplitl []
  · ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2.1⟩
  isplitl []
  · ipureintro; exact Hp.2.2.2.2.2.1
  isplitl [Hbp]
  · iright; iframe Hbo; rw [latApplOk_eq]; iexact Hbp
  iframe
  ipureintro; exact Hp.2.2.2.2.2.2

/-- (R2) **Opening `srvDurInv`**, the core without its later (timeless), the stores under it. -/
theorem durOpen {E : CoPset} (hE : ↑durN ⊆ E) :
    srvDurInv γ rc i ⊢ |NC={E, E \ ↑durN}=> ∃ X : SrvDur, durCore γ rc i X ∗ ▷ durStores γ rc i X ∗
      (∀ X' : SrvDur, durCore γ rc i X' -∗ ▷ durStores γ rc i X' ={E \ ↑durN, E}=∗ True) := by
  unfold srvDurInv
  iintro ⟨#Hi, #Hbo, -⟩ Hnc
  imod (durAcc γ rc i hE) $$ Hi Hnc with ⟨Hnc, HX, Hcl⟩
  imod later_exists_except0 $$ HX with ⟨%X, HX⟩
  ihave HX := later_mono (durBody_split γ rc i X) $$ [HX]
  · iapply later_sep.2; iframe; inext; iexact Hbo
  icases HX with ⟨>Hc, Hs⟩
  imodintro
  iframe Hnc
  iexists X
  iframe Hc Hs
  iintro %X' Hc' Hs'
  iapply Hcl
  iapply later_exists_mp
  iexists X'
  inext
  iapply (durBody_join γ rc i X')
  iframe Hc' Hs'
  iexact Hbo

/-- (R2) The main goroutine's view agrees with the crash state. -/
theorem durCore_srvVP_agree (X : SrvDur) (s : SState) (tp : Option TermPend) (dp : Option DiscPend) :
    durCore γ rc i X ∗ srvVP rc s tp dp ⊢
      durCore γ rc i X ∗ srvVP rc s tp dp ∗ ⌜X.s = s ∧ X.tp = tp ∧ X.dp = dp⌝ := by
  iintro ⟨Hc, Hv⟩
  unfold durCore srvVP
  icases Hc with ⟨H1, H2, H3, H4, H5, Hsv, H7⟩
  icombine Hsv Hv gives %H
  have H := H.2
  simp only [Prod.mk.injEq] at H
  iframe
  ipureintro; exact H

/-- (R2) The stable store's view (with the staged commit index) agrees with the crash state. -/
theorem durCore_stVS_agree (X : SrvDur) (D : StableAbs) (g : w64) :
    durCore γ rc i X ∗ stVS rc D g ⊢ durCore γ rc i X ∗ stVS rc D g ∗ ⌜X.D = D ∧ X.A.staged = g⌝ := by
  iintro ⟨Hc, Hv⟩
  unfold durCore stVS
  icases Hc with ⟨H1, H2, H3, H4, H5, H6, Hst, H8⟩
  icombine Hst Hv gives %H
  have H := H.2
  simp only [Prod.mk.injEq] at H
  iframe
  ipureintro; exact H

/-- (R2) The term atomic's view agrees with the crash state's term. -/
theorem durCore_termV_agree (X : SrvDur) (t : Nat) :
    durCore γ rc i X ∗ termV rc t ⊢ durCore γ rc i X ∗ termV rc t ∗ ⌜X.s.term = t⌝ := by
  iintro ⟨Hc, Hv⟩
  unfold durCore termV tvOwn
  icases Hc with ⟨H1, H2, H3, H4, H5, H6, H7, ⟨Htv, Hro⟩, H9⟩
  icombine Htv Hv gives %H
  iframe
  ipureintro; exact H.2

/-! ### (#68 H2b, helper lc) The term view's role quarter (`tvOwn`) -/

/-- A term step fired (the term moved, from a pending step `tp`): a pending step's role is not `Leader`, so the
quarter stays where it is, with nothing to say. -/
theorem tvOwn_step (t : Nat) (tp : Option TermPend) (htp : tp ≠ none) :
    tvOwn γ rc i t tp ⊢ ∃ st : w32, ghostVar rc.dur.tv (1 : Qp).half t ∗
      (∀ t'', ghostVar rc.dur.tv (1 : Qp).half t'' -∗ tvOwn γ rc i t'' none) := by
  unfold tvOwn
  iintro ⟨Htv, %st, Hr, Hf⟩
  iexists st
  iframe Htv
  iintro %t'' Htv
  iframe Htv
  iexists st
  iframe Hr
  unfold ldrFacts
  by_cases h : st = stLeader
  · simp only [if_pos h]
    icases Hf with ⟨%hn, -⟩
    exact absurd hn htp
  · simp only [if_neg h]; itrivial

/-- No pending term step (`tp := none`), the term unchanged: what a leader's role says still holds. -/
theorem tvOwn_none (t : Nat) (tp : Option TermPend) :
    tvOwn γ rc i t tp ⊢ tvOwn γ rc i t none := by
  unfold tvOwn
  iintro ⟨Htv, %st, Hr, Hf⟩
  iframe Htv
  iexists st
  iframe Hr
  unfold ldrFacts
  by_cases h : st = stLeader
  · simp only [if_pos h]
    icases Hf with ⟨%hn, Hl⟩
    isplitl []
    · ipureintro; trivial
    iexact Hl
  · simp only [if_neg h]; itrivial

/-- A term step recorded (`tp := some`), by a holder of a part of the role at `st ≠ Leader` (its window). -/
theorem tvOwn_some (t : Nat) (tp : Option TermPend) (tp' : TermPend) (q : Qp) (st : w32) (hst : st ≠ stLeader) :
    tvOwn γ rc i t tp ∗ ghostVar rc.dur.role q st ⊢ tvOwn γ rc i t (some tp') ∗ ghostVar rc.dur.role q st := by
  unfold tvOwn
  iintro ⟨⟨Htv, %st', Hr, Hf⟩, Hq⟩
  icombine Hr Hq gives %h
  have h := h.2
  subst h
  iframe Htv Hq
  iexists st'
  iframe Hr
  unfold ldrFacts
  simp only [if_neg hst]; itrivial

/-- (#68 H2b, helper lc) **The whole role, at a role change** (`setState`): the main goroutine's half, the `state`
cell's quarter and the crash state's (`tvOwn`) agree and make the whole; the crash state is closed again with a
quarter at the new role and what a leader's role says there (`ldrFacts`). -/
theorem durCore_role (X : SrvDur) (st0 y : w32) :
    durCore γ rc i X ∗ ghostVar rc.dur.role (1 : Qp).half st0 ∗ ghostVar rc.dur.role (1 : Qp).half.half y ⊢
      ⌜y = st0⌝ ∗ ghostVar rc.dur.role 1 st0 ∗
      (∀ st : w32, ghostVar rc.dur.role (1 : Qp).half.half st -∗ ldrFacts γ rc.hk i X.s.term X.tp st -∗ durCore γ rc i X) := by
  iintro ⟨Hc, Hm, Hy⟩
  unfold durCore tvOwn
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, ⟨Htv, %sd, Hr, -⟩, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  icombine Hm Hy gives %h1
  icombine Hm Hr gives %h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  subst h1 h2
  ihave Hq := (ghostVar_split_half rc.dur.role (1 : Qp).half st0).2 $$ [Hy Hr]
  · iframe
  ihave Hw := (ghostVar_split_half rc.dur.role 1 st0).2 $$ [Hm Hq]
  · iframe
  iframe Hw
  isplitr
  · ipureintro; rfl
  iintro %st Hq Hf
  iframe Ho Hdv Hlc Htc Hcc Hsv Hst0 Hcv Hcomp Hpend Htp Hdp Hla Hbp Him
  isplitl [Htv Hq Hf]
  · iframe Htv; iexists st; iframe
  ipureintro; exact Hp

/-- (#68 H2b, helper lc) `setState`'s argument is a role. -/
theorem ldrArg_valid (s : SState) (st0 st : w32) :
    ldrArg rc s st0 st ⊢ ldrArg rc s st0 st ∗
      ⌜(st = stFollower ∨ st = stCandidate ∨ st = stLeader) ∧ (st = stLeader → st0 = stCandidate)⌝ := by
  unfold ldrArg
  iintro (%h | ⟨%h, Hs⟩)
  · isplitl []
    · ileft
      ipureintro
      exact h
    ipureintro
    rcases h with h | h
    · refine ⟨Or.inl h, fun hl => ?_⟩; rw [h] at hl; cases hl
    · refine ⟨Or.inr (Or.inl h), fun hl => ?_⟩; rw [h] at hl; cases hl
  · isplitl [Hs]
    · iright
      iframe Hs
      ipureintro
      exact h
    ipureintro
    exact ⟨Or.inr (Or.inr h.1), fun _ => h.2⟩

/-- (#68 H2b, helper lc) The whole role excludes any other part of it. -/
theorem role_one_excl (st a : w32) (q : Qp) :
    ghostVar rc.dur.role 1 st ∗ ghostVar rc.dur.role q a ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  exact absurd h.1 (Qp_one_add_not_le q)

/-- (#68 H2b, helper lc) **At a role change the `state` cell is settled** (`cellObs`): an observation in progress
holds a quarter of the role, which the whole role excludes. -/
theorem cellObs_ready (st0 st : w32) :
    cellObs rc i st0 ∗ ghostVar rc.dur.role 1 st ⊢
      rc.hk.elect.ready i ∗ ghostVar rc.names.ob 1 false ∗ ghostVar rc.dur.role 1 st := by
  unfold cellObs
  iintro ⟨Hc, Hw⟩
  icases Hc with (⟨Hr, Ho⟩ | ⟨Hq, -⟩)
  · iframe
  · iexfalso
    iapply role_one_excl rc st st0 _
    iframe

/-- (#68 H2b, helper hx: X3) **Between role changes the `state` cell is settled**: the main goroutine's half of the
role, the cell's quarter and the crash state's (`tvOwn`) make the whole, which excludes an observation's quarter in
progress (`cellObs`'s second case); the cell's value is main's, and the cell holds the client's `ready`. -/
theorem durCore_cellObs (X : SrvDur) (st y : w32) :
    durCore γ rc i X ∗ ghostVar rc.dur.role (1 : Qp).half st ∗ ghostVar rc.dur.role (1 : Qp).half.half y ∗
      ▷ cellObs rc i y ⊢
    ◇ (durCore γ rc i X ∗ ghostVar rc.dur.role (1 : Qp).half st ∗ ghostVar rc.dur.role (1 : Qp).half.half y ∗
      ⌜y = st⌝ ∗ ▷ rc.hk.elect.ready i ∗ ghostVar rc.names.ob 1 false) := by
  iintro ⟨Hc, Hm, Hy, Hob⟩
  unfold durCore tvOwn
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, ⟨Htv, %sd, Hr, Hf⟩, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  icombine Hm Hy gives %h1
  icombine Hm Hr gives %h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  subst h1 h2
  unfold cellObs
  icases Hob with (⟨Hrd, >Hob⟩ | ⟨>Hq, -⟩)
  · imodintro
    isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Hcv Hcomp Hpend Htp Hdp Hla Hbp Him Htv Hr Hf]
    · iframe Ho Hdv Hlc Htc Hcc Hsv Hst0 Hcv Hcomp Hpend Htp Hdp Hla Hbp Him
      isplitl [Htv Hr Hf]
      · iframe Htv; iexists _; iframe Hr Hf
      ipureintro; exact Hp
    iframe Hm Hy Hrd Hob
    ipureintro; rfl
  · iexfalso
    ihave Hq2 := (ghostVar_split_half rc.dur.role (1 : Qp).half _).2 $$ [Hy Hr]
    · iframe
    ihave Hw := (ghostVar_split_half rc.dur.role 1 _).2 $$ [Hm Hq2]
    · iframe
    iapply role_one_excl rc _ _ _
    iframe

/-- (#68 H2b, helper lc) **At a `setState`'s end its observation is in progress** (its half of `ob` at `true`): the
quarter it put in the `state` cell back, and the flag whole. -/
theorem cellObs_back (st : w32) :
    ▷ cellObs rc i st ∗ ghostVar rc.names.ob (1 : Qp).half true ⊢
      ◇ (ghostVar rc.dur.role (1 : Qp).half.half st ∗ ghostVar rc.names.ob 1 true) := by
  unfold cellObs
  iintro ⟨Hc, Hm⟩
  icases Hc with (⟨-, >Ho⟩ | ⟨>Hq, >Ho⟩)
  · icombine Ho Hm gives %h
    exact absurd h.1 (Qp_one_add_not_le _)
  · ihave Ho := (ghostVar_split_half rc.names.ob 1 true).2 $$ [Ho Hm]
    · iframe
    imodintro; iframe

/-- (#68 H2b, helper lc) **A `setState`'s end**: the `state` cell (at the new role `st`, whose quarter the caller
holds) gets the client's `ready` back, and the caller the quarter of the role it left there. -/
theorem cellObs_close (r : Loc) (st : w32) :
    stateCell r rc i ∗ ghostVar rc.dur.role (1 : Qp).half.half st ∗ ghostVar rc.names.ob (1 : Qp).half true ∗
      rc.hk.elect.ready i ⊢ |={⊤}=> ghostVar rc.dur.role (1 : Qp).half st := by
  iintro ⟨#Hc, Hq, Hm, Hr⟩
  unfold stateCell
  iinv Hc with ⟨%y, Hpt, >Hg, Hro, >%Hv, Hob⟩ Hclose
  icombine Hq Hg gives %h
  obtain ⟨-, h⟩ := h
  subst h
  imod cellObs_back rc i st $$ [Hob Hm] with ⟨Hq2, Hob⟩
  · iframe
  imod (ghostVar_update false rc.names.ob true) $$ Hob with Hob
  imod Hclose $$ [Hpt Hg Hro Hr Hob] with -
  · inext; iexists st; iframe; isplitr; · ipureintro; exact Hv
    unfold cellObs; ileft; iframe
  imodintro
  iapply (ghostVar_split_half rc.dur.role (1 : Qp).half st).2
  iframe

/-- (R2) The commit index atomic's view agrees with the crash state's `cidx`. -/
theorem durCore_cidxV_agree (X : SrvDur) (c : Nat) :
    durCore γ rc i X ∗ cidxV rc c ⊢ durCore γ rc i X ∗ cidxV rc c ∗ ⌜X.s.cidx = c⌝ := by
  iintro ⟨Hc, Hv⟩
  unfold durCore cidxV
  icases Hc with ⟨H1, H2, H3, H4, H5, H6, H7, H8, Hcv, H10⟩
  icombine Hcv Hv gives %H
  iframe
  ipureintro; exact H.2

/-- (R2) **A step of the main goroutine on the crash state** (generic): with its view of `s` (and
the pending records `tp`, `dp`), any update of the core and the view together, the stores passed
through under their later (the continuation may use gprot's laws on the core's halves and must
re-establish the couplings). The wrapper laws (`core/CrashLaws.lean`) are its instances. -/
theorem durStep {E : CoPset} (hE : ↑durN ⊆ E) (s : SState) (tp : Option TermPend)
    (dp : Option DiscPend) (P : IProp GF) (Q : SrvDur → IProp GF) :
    srvDurInv γ rc i ∗ srvVP rc s tp dp ∗ P ∗
      (∀ X : SrvDur, ⌜X.s = s ∧ X.tp = tp ∧ X.dp = dp⌝ -∗ durCore γ rc i X -∗ ▷ durStores γ rc i X -∗
        srvVP rc s tp dp -∗ P -∗
        |={E \ ↑durN}=> ∃ X' : SrvDur, durCore γ rc i X' ∗ ▷ durStores γ rc i X' ∗
          srvVP rc X'.s X'.tp X'.dp ∗ Q X') ⊢
      |NC={E}=> ∃ X' : SrvDur, srvVP rc X'.s X'.tp X'.dp ∗ Q X' := by
  iintro ⟨#Hi, Hv, HP, Hf⟩ Hnc
  imod (durOpen γ rc i hE) $$ Hi Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s tp dp $$ [Hc Hv]
  · iframe
  imod Hf $$ %X %Hag Hc Hs Hv HP with ⟨%X', Hc', Hs', Hv', HQ⟩
  imod Hcl $$ %X' Hc' Hs' with -
  imodintro
  iframe Hnc
  iexists X'
  iframe

/-! ## Arming and crashing -/

/-- (R2) **What a vacant server keeps of its snapshot store** (`latestDur` with no install pending and
without the dead generation's `lastApplied` half, which a generation's arm makes afresh): the latest's
facts, and its index durable or installed while following with its discard pending. -/
def latestDurV (lat : SnapLatest) (dp : Option DiscPend) : IProp GF :=
  iprop(latestOk γ rc lat ∗
    (⌜lat = none⌝ ∨ ∃ (m : SnapshotMeta) (b : List w8), ⌜lat = some (m, b)⌝ ∗
      (durLb γ i (uint.nat m.Index') ∗ ⌜dp = none⌝ ∨ snapFollow γ i (uint.nat m.Index') (uint.nat m.Term') ∗
        ⌜∃ ℓ, dp = some ⟨uint.nat m.Index', uint.nat m.Term', ℓ⟩⌝)))

/-- (hraft_robust L0, R1 §1.3, §6.1) **What a generation of server `i` starts from**: gprot's halves
and the stores' client authorities (`rc.ownL`, `rc.ownS`, `rc.ownSS`: the generation's handles, fixed before it
runs; `rc`'s names are not used) at the crash state `X`, with the couplings, but no generation's names yet (`raft_arm` allocates
them). A fresh server's is its genesis state; a restarted one's comes from `raft_crash`. -/
def srvVacant (X : SrvDur) : IProp GF :=
  iprop(srvOwn γ i X.s ∗ durView γ i (1 : Qp).half X.s.dur.1 ∗ logCouple γ i X.s.log ∗
    termCouple γ i X.s.term ∗ cidxCouple γ i X.s.cidx ∗
    rc.ownL X.A ∗ rc.ownS X.D ∗ rc.ownSS X.lat ∗
    ⌜logOk rc.fx X.A X.s.log X.lo ∧ X.lo ≤ X.c + 1 ∧ voteMatches X.D X.s ∧ termDurOk X.D X.s X.tp ∧
      uint.nat X.A.ci ≤ X.s.dur.1 ∧ uint.nat X.A.staged ≤ X.s.dur.1 ∧ X.pend = none ∧
      (((∀ d, X.dp = some d → X.lo ≤ d.x) ∧
        (∀ x st id, X.pend = some (x, st, id) → (∃ ℓ, X.dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch X.s.log x st ∧ x ≤ X.s.dur.1)) ∧ X.lo ≤ latIdxD X.lat + 1) ∧
        ((∀ d, X.dp = some d → X.c < d.x) ∧ ((X.tp = none ∨ X.dp = none) ∧
        (∀ d, X.dp = some d → ∃ m b, X.lat = some (m, b) ∧ uint.nat m.Index' = d.x ∧ uint.nat m.Term' = d.st))))⌝ ∗
    latestDurV γ rc i X.lat X.dp ∗
    tpRes γ X.tp ∗ dpRes γ i X.s X.dp ∗ ∃ m : Img, imgQ γ i m)

/-- (#68 H2b, helper tp) **`srvVacant` with raft's quarter of the image at a known value `m`** (`srvVacant` hides
it): what a server that knows its image (a fresh bootstrap voter's is `img0`) arms with `raft_arm_at_img`. -/
def srvVacantI (X : SrvDur) (m : Img) : IProp GF :=
  iprop(srvOwn γ i X.s ∗ durView γ i (1 : Qp).half X.s.dur.1 ∗ logCouple γ i X.s.log ∗
    termCouple γ i X.s.term ∗ cidxCouple γ i X.s.cidx ∗
    rc.ownL X.A ∗ rc.ownS X.D ∗ rc.ownSS X.lat ∗
    ⌜logOk rc.fx X.A X.s.log X.lo ∧ X.lo ≤ X.c + 1 ∧ voteMatches X.D X.s ∧ termDurOk X.D X.s X.tp ∧
      uint.nat X.A.ci ≤ X.s.dur.1 ∧ uint.nat X.A.staged ≤ X.s.dur.1 ∧ X.pend = none ∧
      (((∀ d, X.dp = some d → X.lo ≤ d.x) ∧
        (∀ x st id, X.pend = some (x, st, id) → (∃ ℓ, X.dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch X.s.log x st ∧ x ≤ X.s.dur.1)) ∧ X.lo ≤ latIdxD X.lat + 1) ∧
        ((∀ d, X.dp = some d → X.c < d.x) ∧ ((X.tp = none ∨ X.dp = none) ∧
        (∀ d, X.dp = some d → ∃ m b, X.lat = some (m, b) ∧ uint.nat m.Index' = d.x ∧ uint.nat m.Term' = d.st))))⌝ ∗
    latestDurV γ rc i X.lat X.dp ∗
    tpRes γ X.tp ∗ dpRes γ i X.s X.dp ∗ imgQ γ i m)

theorem srvVacant_I (X : SrvDur) : srvVacant γ rc i X ⊢ ∃ m : Img, srvVacantI γ rc i X m := by
  unfold srvVacant srvVacantI
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, %Hp, H9, H10, H11, %m, Hq⟩
  iexists m
  iframe
  try (ipureintro; exact Hp)

/-- (hraft_robust R6) **A generation's crash-state names, allocated and unused** (`durNames_alloc`): every ghost
resource of `DurNames` whole, at some value (the monotone counters at `0`). The stores' window families name
`rc.dur` (`logWin`, `stWin`), so the names are allocated before the stores are booted, and armed later
(`raft_arm_at`). -/
def durNamesOwn (dn : DurNames) : IProp GF :=
  iprop((∃ v : SState × Option TermPend × Option DiscPend, ghostVar dn.sv 1 v) ∗
    (∃ v : StableAbs × w64, ghostVar dn.st 1 v) ∗ (∃ t : Nat, ghostVar dn.tv 1 t) ∗
    (∃ c : Nat, ghostVar dn.cv 1 c) ∗ monoNatAuthOwn dn.applied 1 0 ∗ monoNatAuthOwn dn.comp 1 0 ∗
    ghostVar dn.pend 1 (none : Option (Nat × Nat × GoString)) ∗ ghostVar dn.tok 1 () ∗
    (ghostVar dn.pw 1 (none : Option Pend) ∗ (∃ v : w32, ghostVar dn.role 1 v) ∗ monoNatAuthOwn dn.ci 1 0 ∗ monoNatAuthOwn dn.reg 1 0) ∗
    (∃ b : Option (LogAbs × SnapLatest), dghostVar dn.boot (DFrac.own 1) b) ∗ monoNatAuthOwn dn.lat 1 0 ∗
    monoNatAuthOwn dn.lo 1 0)

theorem latestOk_snapP (rc0 rc1 : RCtx GF) (lat : SnapLatest) (h : rc1.snapP = rc0.snapP) :
    latestOk γ rc1 lat = latestOk γ rc0 lat := by
  rcases lat with _ | ⟨m, b⟩
  · rfl
  · simp only [latestOk, h]

theorem latestOk_dur (rc0 : RCtx GF) (dn : DurNames) (lat : SnapLatest) :
    latestOk γ { rc0 with dur := dn } lat = latestOk γ rc0 lat := by
  rcases lat with _ | ⟨m, b⟩ <;> rfl

/-- (hraft_robust R6) **Allocating a generation's crash-state names** (`durNamesOwn`), before its stores are
booted (their window families name them). -/
theorem durNames_alloc : ⊢ |==> ∃ dn : DurNames, durNamesOwn (GF := GF) dn := by
  imod (ghostVar_alloc ((⟨0, [], 0, [], (0, 0), 0⟩ : SState), (none : Option TermPend), (none : Option DiscPend))) with ⟨%gsv, Hsv⟩
  imod (ghostVar_alloc ((⟨∅, ∅⟩ : StableAbs), (W64 0))) with ⟨%gst, Hst⟩
  imod (ghostVar_alloc (0 : Nat)) with ⟨%gtv, Htv⟩
  imod (ghostVar_alloc (0 : Nat)) with ⟨%gcv, Hcv⟩
  imod (mono_nat_own_alloc 0) with ⟨%gap, Hap, -⟩
  imod (mono_nat_own_alloc 0) with ⟨%gcomp, Hcomp, -⟩
  imod (ghostVar_alloc (none : Option (Nat × Nat × GoString))) with ⟨%gpend, Hpend⟩
  imod (ghostVar_alloc ()) with ⟨%gtok, Htok⟩
  imod (ghostVar_alloc (none : Option Pend)) with ⟨%gpw, Hpw⟩
  imod (ghostVar_alloc (W32 0)) with ⟨%grole, Hrole⟩
  imod (dghostVar_alloc (none : Option (LogAbs × SnapLatest))) with ⟨%gboot, Hboot⟩
  imod (mono_nat_own_alloc 0) with ⟨%glat, Hla, -⟩
  imod (mono_nat_own_alloc 0) with ⟨%glo, Hlo, -⟩
  imod (mono_nat_own_alloc 0) with ⟨%gci, Hci, -⟩
  imod (mono_nat_own_alloc 0) with ⟨%greg, Hreg, -⟩
  imodintro
  iexists ⟨gsv, gst, gtv, gcv, gap, gcomp, gpend, gtok, gpw, gboot, glat, glo, grole, gci, greg⟩
  unfold durNamesOwn
  dsimp only
  iframe

/-- (R2; hraft_robust R6: at names allocated before, `durNames_alloc`) **Arming a generation** (at boot, before
its WP): the crash invariant (for the context `rc0` with the names `dn` and the generation's store handles), the
crash token for the crash wand, and the generation's initial resources: the main goroutine's views, the atomics'
views, the `lastApplied` authority (at `0`, both halves), the compaction frontier's authority (at `X.c`), the main
goroutine's half of the pending-install record (none) and its pending-write record (`pw`, none). -/
theorem raft_arm_at_img [ReceiptBoundLe GF (2 ^ 62)] {E : CoPset} (hE : ↑gprotN ⊆ E) (rc0 : RCtx GF) (dn : DurNames) (X : SrvDur) (m mc : Img) :
    Inv γ ∗ srvVacantI γ rc0 i X m ∗ durNamesOwn dn ∗ imgQ γ i mc ⊢ |={E}=>
      srvDurInvRaw γ { rc0 with dur := dn } i ∗ srvCrashTok { rc0 with dur := dn } ∗
      srvVP { rc0 with dur := dn } X.s X.tp X.dp ∗ stVS { rc0 with dur := dn } X.D X.A.staged ∗
      termV { rc0 with dur := dn } X.s.term ∗ cidxV { rc0 with dur := dn } X.s.cidx ∗
      monoNatAuthOwn dn.applied (1 : Qp).half 0 ∗
      (monoNatAuthOwn dn.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝) ∗
      monoNatAuthOwn dn.comp (1 : Qp).half X.c ∗
      ghostVar dn.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
      (ghostVar dn.pw 1 (none : Option Pend) ∗ ghostVar dn.role (1 : Qp).half stFollower ∗ ghostVar dn.role (1 : Qp).half.half stFollower ∗ monoNatAuthOwn dn.ci 1 0 ∗ monoNatAuthOwn dn.reg 1 0) ∗
      dghostVar dn.boot (DFrac.own (1 : Qp).half) (some (X.A, X.lat)) ∗
      imgQ γ i { m with ub := curTermD X.D, sc := candD X.D } ∗ ⌜mc = m⌝ := by
  iintro ⟨#HI, Hv, Hdn, Hqc⟩
  unfold srvVacantI
  icases Hv with ⟨Ho, Hdv, Hlc, Htc, Hcc, HL, HS, HSS, %Hp, Hlat, Htp, Hdp, Hq⟩
  obtain ⟨hlo, hlc, hvm, htd, hci, hstg, hpend, hdpl⟩ := Hp
  -- (#68 H2b, hook R9) the image's stored values set to the stores'
  imod (gprot.imgSet_upd γ E hE i X.s m mc (curTermD X.D) (candD X.D) (termDurOk_le _ _ _ htd)) $$ [HI Ho Hq Hqc]
    with ⟨Ho, Hq, Hqc, %Hmc⟩
  · iframe #; iframe
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists { m with ub := curTermD X.D, sc := candD X.D }; iframe; ipureintro; exact ⟨rfl, rfl⟩
  unfold durNamesOwn
  icases Hdn with ⟨⟨%v1, Hsv⟩, ⟨%v2, Hst⟩, ⟨%v3, Htv⟩, ⟨%v4, Hcv⟩, Hap, Hcomp, Hpend, Htok, ⟨Hpw, ⟨%vr, Hrole⟩, Hci, Hreg⟩, ⟨%v5, Hboot⟩, Hla, Hlo0⟩
  -- (#68 H2b, helper lc) the role, at `Follower`: a quarter for the crash state's term view (`tvOwn`)
  imod (ghostVar_update stFollower dn.role vr) $$ Hrole with Hrole
  ihave ⟨Hrole, Hrq⟩ := (ghostVar_split_half dn.role 1 stFollower).1 $$ Hrole
  ihave ⟨Hrq, Hrq'⟩ := (ghostVar_split_half dn.role (1 : Qp).half stFollower).1 $$ Hrq
  imod (ghostVar_update (X.s, X.tp, X.dp) dn.sv v1) $$ Hsv with Hsv
  imod (ghostVar_update (X.D, X.A.staged) dn.st v2) $$ Hst with Hst
  imod (ghostVar_update X.s.term dn.tv v3) $$ Htv with Htv
  imod (ghostVar_update X.s.cidx dn.cv v4) $$ Hcv with Hcv
  imod (mono_nat_own_update (γ := dn.comp) X.c (Nat.zero_le _)) $$ Hcomp with ⟨Hcomp, -⟩
  imod (dghostVar_update (some (X.A, X.lat)) dn.boot v5) $$ Hboot with Hboot
  imod (mono_nat_own_update (γ := dn.lat) (latIdxD X.lat) (Nat.zero_le _)) $$ Hla with ⟨Hla, -⟩
  imod (mono_nat_own_update (γ := dn.lo) X.lo (Nat.zero_le _)) $$ Hlo0 with ⟨Hlo0, -⟩
  ihave ⟨Hsv1, Hsv2⟩ := (ghostVar_split_half dn.sv 1 (X.s, X.tp, X.dp)).1 $$ Hsv
  ihave ⟨Hcomp1, Hcomp2⟩ := ((monoNatAuthOwn_fractional (GF := GF) dn.comp X.c).fractional (1 : Qp).half (1 : Qp).half).1 $$ [Hcomp]
  · rw [Qp.half_add_half]; iexact Hcomp
  ihave ⟨Hst1, Hst2⟩ := (ghostVar_split_half dn.st 1 (X.D, X.A.staged)).1 $$ Hst
  ihave ⟨Htv1, Htv2⟩ := (ghostVar_split_half dn.tv 1 X.s.term).1 $$ Htv
  ihave ⟨Hcv1, Hcv2⟩ := (ghostVar_split_half dn.cv 1 X.s.cidx).1 $$ Hcv
  ihave ⟨Hpend1, Hpend2⟩ := (ghostVar_split_half dn.pend 1 (none : Option (Nat × Nat × GoString))).1 $$ Hpend
  icases dghostVar_split _ _ (.own (1 : Qp).half) (.own (1 : Qp).half) $$ [Hboot] with ⟨Hb1, Hb2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hboot
  ihave ⟨Hap1, Hap2⟩ := ((monoNatAuthOwn_fractional (GF := GF) dn.applied 0).fractional (1 : Qp).half (1 : Qp).half).1 $$ [Hap]
  · rw [Qp.half_add_half]; iexact Hap
  ihave ⟨Hlat, Hap2⟩ : latestDur γ { rc0 with dur := dn } i
      X.lat none X.dp ∗ (monoNatAuthOwn dn.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝) $$ [Hlat Hap2]
  · unfold latestDurV latestDur
    icases Hlat with ⟨Hlok, Hbr⟩
    ihave Hlok : latestOk γ { rc0 with dur := dn } X.lat $$ [Hlok]
    · rw [latestOk_snapP γ rc0 { rc0 with dur := dn } X.lat rfl]; iexact Hlok
    dsimp only
    iframe Hlok
    icases Hbr with (%hn | ⟨%m, %b, %hl, (⟨#Hdl, %hdn⟩ | ⟨#Hsf, %hdpd⟩)⟩)
    · isplitl []
      · ileft; ipureintro; exact hn
      ileft; iexact Hap2
    · isplitl []
      · iright; iexists m, b; isplitl []; · ipureintro; exact hl
        ileft; iframe Hdl; ipureintro; exact hdn
      ileft; iexact Hap2
    · isplitl [Hap2]
      · iright; iexists m, b; isplitl []; · ipureintro; exact hl
        iright; iframe Hsf; isplitl []; · ipureintro; exact hdpd
        iexists 0; iframe Hap2; ipureintro; omega
      iright; ipureintro; obtain ⟨ℓ, h⟩ := hdpd; exact ⟨_, h⟩
  imod (inv_alloc durN E iprop((∃ X' : SrvDur, durBody γ { rc0 with dur := dn } i X') ∨
      crashed ∗ srvCrashTok { rc0 with dur := dn }))
    $$ [Ho Hdv Hlc Htc Hcc HL HS HSS Hlat Htp Hdp Him Hsv1 Hst1 Htv1 Hrq' Hcv1 Hpend1 Hb1 Hcomp1 Hla Hlo0] with #Hinv
  · inext
    ileft
    iexists X
    ihave Htv1 : tvOwn γ { rc0 with dur := dn } i X.s.term X.tp $$ [Htv1 Hrq']
    · unfold tvOwn ldrFacts; iframe Htv1; iexists stFollower; iframe Hrq'
      rw [if_neg (by decide)]; itrivial
    iunfold durBody
    rw [hpend]
    unfold bootPin latLoAuth
    dsimp only
    iframe
    iframe #
    isplitl []
    · ipureintro; exact ⟨hlo, hlc, hvm, htd, hci⟩
    isplitl []
    · ipureintro; rw [hpend] at hdpl; exact hdpl.1
    try (isplitl [Hb1]; · ileft; iexact Hb1)
    ipureintro; exact hdpl.2
  imodintro
  unfold srvDurInvRaw srvCrashTok srvVP stVS termV cidxV
  dsimp only
  iframe Hrole Hrq
  iframe
  iframe #
  try (ipureintro; exact Hmc)

/-- (R2; hraft_robust R6: at names allocated before, `durNames_alloc`) **Arming a generation** (at boot, before
its WP): `raft_arm_at_img` with the image's value hidden. -/
theorem raft_arm_at [ReceiptBoundLe GF (2 ^ 62)] {E : CoPset} (hE : ↑gprotN ⊆ E) (rc0 : RCtx GF) (dn : DurNames) (X : SrvDur) (mc : Img) :
    Inv γ ∗ srvVacant γ rc0 i X ∗ durNamesOwn dn ∗ imgQ γ i mc ⊢ |={E}=>
      srvDurInvRaw γ { rc0 with dur := dn } i ∗ srvCrashTok { rc0 with dur := dn } ∗
      srvVP { rc0 with dur := dn } X.s X.tp X.dp ∗ stVS { rc0 with dur := dn } X.D X.A.staged ∗
      termV { rc0 with dur := dn } X.s.term ∗ cidxV { rc0 with dur := dn } X.s.cidx ∗
      monoNatAuthOwn dn.applied (1 : Qp).half 0 ∗
      (monoNatAuthOwn dn.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝) ∗
      monoNatAuthOwn dn.comp (1 : Qp).half X.c ∗
      ghostVar dn.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
      (ghostVar dn.pw 1 (none : Option Pend) ∗ ghostVar dn.role (1 : Qp).half stFollower ∗ ghostVar dn.role (1 : Qp).half.half stFollower ∗ monoNatAuthOwn dn.ci 1 0 ∗ monoNatAuthOwn dn.reg 1 0) ∗
      dghostVar dn.boot (DFrac.own (1 : Qp).half) (some (X.A, X.lat)) ∗ (∃ m' : Img, imgQ γ i m') := by
  iintro ⟨#HI, Hv, Hdn, Hqc⟩
  ihave ⟨%m, Hv⟩ := srvVacant_I γ rc0 i X $$ Hv
  imod (raft_arm_at_img γ i hE rc0 dn X m mc) $$ [Hv Hdn Hqc] with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, Hq, -⟩
  · iframe; iframe #
  imodintro
  iframe
  try (iexists _; iexact Hq)

/-- (R2) **Arming a generation** (at boot, before its WP): fresh crash-state names (`durNames_alloc`), then
`raft_arm_at`. (R2: a fancy update, for the invariant's allocation; was `|==>`.) -/
theorem raft_arm [ReceiptBoundLe GF (2 ^ 62)] {E : CoPset} (hE : ↑gprotN ⊆ E) (rc0 : RCtx GF) (X : SrvDur) (mc : Img) :
    Inv γ ∗ srvVacant γ rc0 i X ∗ imgQ γ i mc ⊢ |={E}=> ∃ dn : DurNames,
      srvDurInvRaw γ { rc0 with dur := dn } i ∗ srvCrashTok { rc0 with dur := dn } ∗
      srvVP { rc0 with dur := dn } X.s X.tp X.dp ∗ stVS { rc0 with dur := dn } X.D X.A.staged ∗
      termV { rc0 with dur := dn } X.s.term ∗ cidxV { rc0 with dur := dn } X.s.cidx ∗
      monoNatAuthOwn dn.applied (1 : Qp).half 0 ∗
      (monoNatAuthOwn dn.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝) ∗
      monoNatAuthOwn dn.comp (1 : Qp).half X.c ∗
      ghostVar dn.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
      (ghostVar dn.pw 1 (none : Option Pend) ∗ ghostVar dn.role (1 : Qp).half stFollower ∗ ghostVar dn.role (1 : Qp).half.half stFollower ∗ monoNatAuthOwn dn.ci 1 0 ∗ monoNatAuthOwn dn.reg 1 0) ∗
      dghostVar dn.boot (DFrac.own (1 : Qp).half) (some (X.A, X.lat)) ∗ (∃ m' : Img, imgQ γ i m') := by
  iintro ⟨#HI, Hv, Hqc⟩
  imod durNames_alloc with ⟨%dn, Hdn⟩
  imod (raft_arm_at γ i hE rc0 dn X mc) $$ [Hv Hdn Hqc] with H
  · iframe; iframe #
  imodintro
  iexists dn
  iexact H

/-- (R2) **The dead generation's crash state, without the stores' authorities**: gprot's halves, the
couplings (with the dead stores' states `X.A`, `X.D`), `latestDur`, the pending steps' premises. -/
def deadCore (X : SrvDur) : IProp GF :=
  iprop(srvOwn γ i X.s ∗ durView γ i (1 : Qp).half X.s.dur.1 ∗ logCouple γ i X.s.log ∗
    termCouple γ i X.s.term ∗ cidxCouple γ i X.s.cidx ∗
    ⌜logOk rc.fx X.A X.s.log X.lo ∧ X.lo ≤ X.c + 1 ∧ voteMatches X.D X.s ∧ termDurOk X.D X.s X.tp ∧
      uint.nat X.A.ci ≤ X.s.dur.1 ∧ (((∀ d, X.dp = some d → X.lo ≤ d.x) ∧
      (∀ x st id, X.pend = some (x, st, id) → (∃ ℓ, X.dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch X.s.log x st ∧ x ≤ X.s.dur.1)) ∧ X.lo ≤ latIdxD X.lat + 1) ∧
      ((∀ d, X.dp = some d → X.c < d.x) ∧ ((X.tp = none ∨ X.dp = none) ∧
        (∀ d, X.dp = some d → ∃ m b, X.lat = some (m, b) ∧ uint.nat m.Index' = d.x ∧ uint.nat m.Term' = d.st))))⌝ ∗
    latestDur γ rc i X.lat X.pend X.dp ∗ tpRes γ X.tp ∗ dpRes γ i X.s X.dp ∗ ∃ m : Img, imgQ γ i m)

/-- (R2) What `raft_crash` leaves: `deadCore` and `durBody`'s halves of the main goroutine's state
and stable-store views (for a surviving window's agreement, `dead_fire`), and the log store's lower bound's
authority (hraft_robust dsc: a surviving discard's `loLb`, `dead_discard_empty`). -/
def srvDead (X : SrvDur) : IProp GF :=
  iprop(deadCore γ rc i X ∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, X.dp) ∗
    ghostVar rc.dur.st (1 : Qp).half (X.D, X.A.staged) ∗ monoNatAuthOwn rc.dur.lo 1 X.lo)

/-- (R2, R1 §1.3) **The crash of a generation**: with `crashed`, the generation's crash token and a
later credit (`durBody`'s stores are not timeless), the crash state is taken out of the invariant
(its crashed side closed with the token): the dead state and the dead generation's store
authorities, for the store's crash lemma (stage R3, `diskCrash`) to re-key to the next generation's
handles at the surviving image. Then a surviving window is fired (`dead_fire`) and the next
generation's vacant state made (`dead_vacant`). (Was one law taking the window; the window can only
be fired once the store's crash lemma says what survived, and that lemma needs the authorities.) -/
theorem raft_crash {E : CoPset} (hE : ↑durN ⊆ E) :
    crashed -∗ srvCrashTok rc -∗ srvDurInvRaw γ rc i -∗ £ 1 ={E}=∗
      ∃ X : SrvDur, srvDead γ rc i X ∗ rc.ownL X.A ∗ rc.ownS X.D ∗ rc.ownSS X.lat := by
  iintro #Hcr Htok #Hd Hlc
  unfold srvDurInvRaw
  imod (inv_acc hE) $$ Hd with ⟨Hb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hb with Hb
  icases Hb with (⟨%X, Hb⟩ | ⟨-, Htok'⟩)
  · imod Hclose $$ [Htok] with -
    · inext; iright; iframe Htok; iexact Hcr
    imodintro
    iexists X
    iunfold durBody at Hb
    icases Hb with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, HL, HS, HSS, %Hp, %Hq, -, Hcomp, %Hr, %Hs5, Hlaa, Hlat, Hpend, Htp, Hdp, Him⟩
    iunfold imgDur at Him
    icases Him with ⟨%m, Him, -⟩
    iunfold latLoAuth at Hlaa
    icases Hlaa with ⟨-, Hloa⟩
    unfold srvDead deadCore
    iframe
    ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2, Hq, Hr, Hs5⟩
  · unfold srvCrashTok
    icombine Htok Htok' gives %H
    exact absurd H.1 (Qp_one_add_not_le _)

/-- (hraft_robust R6) `raft_crash` with the dead generation's compaction frontier's half authority and the latest
index's authority (a surviving compaction's window, `logWin`'s second disjunct, is bounded by them: `dead_compact`). -/
theorem raft_crash_auth {E : CoPset} (hE : ↑durN ⊆ E) :
    crashed -∗ srvCrashTok rc -∗ srvDurInvRaw γ rc i -∗ £ 1 ={E}=∗
      ∃ X : SrvDur, srvDead γ rc i X ∗ rc.ownL X.A ∗ rc.ownS X.D ∗ rc.ownSS X.lat ∗
        monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗ monoNatAuthOwn rc.dur.lat 1 (latIdxD X.lat) := by
  iintro #Hcr Htok #Hd Hlc
  unfold srvDurInvRaw
  imod (inv_acc hE) $$ Hd with ⟨Hb, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hb with Hb
  icases Hb with (⟨%X, Hb⟩ | ⟨-, Htok'⟩)
  · imod Hclose $$ [Htok] with -
    · inext; iright; iframe Htok; iexact Hcr
    imodintro
    iexists X
    iunfold durBody at Hb
    icases Hb with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, HL, HS, HSS, %Hp, %Hq, -, Hcomp, %Hr, %Hs5, Hlaa, Hlat, Hpend, Htp, Hdp, Him⟩
    iunfold imgDur at Him
    icases Him with ⟨%m, Him, -⟩
    iunfold latLoAuth at Hlaa
    icases Hlaa with ⟨Hlaa, Hloa⟩
    unfold srvDead deadCore
    iframe
    ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2, Hq, Hr, Hs5⟩
  · unfold srvCrashTok
    icombine Htok Htok' gives %H
    exact absurd H.1 (Qp_one_add_not_le _)

end crash

end github_com.hashicorp.raft

end Perennial

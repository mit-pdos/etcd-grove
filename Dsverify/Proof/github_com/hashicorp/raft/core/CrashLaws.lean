/-
(hraft_robust R2, R1 §1.4 step 2) **The wrapper laws**: gprot's laws on the main goroutine's state
(`srvOwn` and the couples, now in `srvDurInv`), restated over the views (`srvV`/`srvVP`, `stVS`,
`termV`, `cidxV`) and the crash invariant, as crash-token updates (`|NC={E}=>`, the mask containing
`↑gprotN ∪ ↑durN`). A site that applied `L` now applies `L_R`:
`imod (L_R …) $$ [Hs …] Hnc with ⟨Hnc, …⟩` (or `iapply`, with `Hnc` from a store's or channel's
atomic update, `wp_atomic_nc` or `wp_ncfupd`).

* **No change of the state** (`*_R` of the fact laws), and the in-memory commit learnt (`dur` grows).
* **The atomics' cells**: the term step (`setTerm_R`/`electTerm_R`, the pending `tp` fired at the
  `currentTerm` store), the commit index (`setCidx_R`), the readers' agreements and bounds.
* **The stores' atomic updates** (R1 §2.2's table): generic builders (`logWrite_au`, `logDelete_au`,
  `logRead_au`, `stableWrite_au`, `stableRead_au`, `snapWrite_au`, `snapRead_au`) whose
  continuation gets the opened core (`durCore`) and re-establishes it, and the commit of each
  durable write that fires a step (`storeLogs_app_win`, `storeLogs_cfg_win`, `storeLogs_fstore_win`,
  `deleteRange_trunc_win`, `setUint64_term_win`, `set_voteCand_win`, `setUint64_vote_win`): both
  arguments of the write's contract, its window (`logWin`/`stWin`) and its atomic update.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Crash

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft

open proto gprot

section crashLaws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

variable (γ : GNames) (rc : RCtx GF) (i : SID)

/-- The least `m < n` with `P m`, if any. -/
theorem crash_least (P : Nat → Prop) (n : Nat) :
    (∀ m, m < n → ¬ P m) ∨ ∃ m, m < n ∧ P m ∧ ∀ j, j < m → ¬ P j := by
  induction n with
  | zero => exact Or.inl (fun m h => absurd h (Nat.not_lt_zero _))
  | succ n ih =>
    rcases ih with h | ⟨m, hm, hP, hj⟩
    · rcases Classical.em (P n) with hn | hn
      · exact Or.inr ⟨n, by omega, hn, fun j hj' => h j hj'⟩
      · refine Or.inl (fun m hm => ?_)
        rcases Nat.lt_or_ge m n with h1 | h1
        · exact h m h1
        · rw [show m = n by omega]; exact hn
    · exact Or.inr ⟨m, by omega, hP, hj⟩

/-! ### The pending install's prefix through a log step -/

theorem prevMatch_append (L es : RLog) (x st : Nat) (h : prevMatch L x st) : prevMatch (L ++ es) x st := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨by simp; omega, by rw [termAt_append_left _ _ _ h1]; exact h2⟩

theorem prevMatch_take (L : RLog) (n x st : Nat) (hx : x ≤ n) (h : prevMatch L x st) :
    prevMatch (L.take n) x st := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨by simp; omega, by rw [termAt_take _ _ _ hx]; exact h2⟩

/-- (R2) The pending-install facts through a log step that keeps the durable prefix. -/
theorem q2_step (lo : Nat) (lat : SnapLatest) (pend : Option (Nat × Nat × GoString)) (dp : Option DiscPend)
    (L L' : RLog) (d d' : Nat) (hd : d ≤ d')
    (hL : ∀ x st, x ≤ d → prevMatch L x st → prevMatch L' x st)
    (h : (∀ dd, dp = some dd → lo ≤ dd.x) ∧
      (∀ x st id, pend = some (x, st, id) → (∃ ℓ, dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch L x st ∧ x ≤ d)) ∧
      lo ≤ latIdxD lat + 1) :
    (∀ dd, dp = some dd → lo ≤ dd.x) ∧
      (∀ x st id, pend = some (x, st, id) → (∃ ℓ, dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch L' x st ∧ x ≤ d')) ∧
      lo ≤ latIdxD lat + 1 := by
  refine ⟨h.1, fun x st id hp => ?_, h.2.2⟩
  rcases h.2.1 x st id hp with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hL x st h2 h1, by omega⟩

/-! ## Masks -/

theorem crash_hE_dur {E : CoPset} (hE : ↑gprotN ∪ ↑durN ⊆ E) : (↑durN : CoPset) ⊆ E :=
  fun x hx => hE x (Iris.Std.LawfulSet.mem_union.2 (Or.inr hx))

theorem crash_gprot_not_dur : (↑gprotN : CoPset) ⊆ ⊤ \ ↑durN := by
  unfold gprotN durN raftN; solve_ndisj

theorem crash_hE_gprot {E : CoPset} (hE : ↑gprotN ∪ ↑durN ⊆ E) : (↑gprotN : CoPset) ⊆ E \ ↑durN := by
  intro x hx
  rw [Iris.Std.LawfulSet.mem_diff]
  refine ⟨hE x (Iris.Std.LawfulSet.mem_union.2 (Or.inl hx)), ?_⟩
  have h := crash_gprot_not_dur x hx
  rw [Iris.Std.LawfulSet.mem_diff] at h
  exact h.2

/-! ## (#68 H2b, hook R9) The image law -/

/-- The image law's namespace inside a store's atomic update with `srvDurInv` open. -/
theorem img_masks (hk : ImgHooks GF) :
    (↑hk.N : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN ∧ (↑gprotN : CoPset) ⊆ ((⊤ \ ↑storeN) \ ↑durN) \ ↑hk.N := by
  obtain ⟨h1, h2, h3⟩ := hk.N_disj
  unfold storeN durN raftN gprotN
  exact ⟨by solve_ndisj, by solve_ndisj⟩

/-- The image law's namespace at a mask `E` holding gprot's and `durN`, with `srvDurInv` open. -/
theorem img_masks_E {E : CoPset} (hk : ImgHooks GF) (hE : ↑gprotN ∪ ↑durN ⊆ E) (hN : ↑hk.N ⊆ E) :
    (↑hk.N : CoPset) ⊆ E \ ↑durN ∧ (↑gprotN : CoPset) ⊆ (E \ ↑durN) \ ↑hk.N := by
  obtain ⟨h1, h2, h3⟩ := hk.N_disj
  unfold durN raftN gprotN at *
  exact ⟨by solve_ndisj, by solve_ndisj⟩

/-- The client's image law, from `srvDurInv`. -/
theorem srvDurInv_img : srvDurInv γ rc i ⊢ imgLaw γ rc.hk rc.ownSS i := by
  unfold srvDurInv
  iintro ⟨-, -, #H, -⟩
  iexact H

omit hRB in
/-- (#68 H2b, helper fmc: Q1) The client's tie of the pending-write record's name, from `srvDurInv`. -/
theorem srvDurInv_tie : srvDurInv γ rc i ⊢ □ rc.hk.net.tie i rc.dur.pw := by
  unfold srvDurInv
  iintro ⟨-, -, -, #H, -⟩
  iexact H

omit hRB in
/-- (#68 H2b, helper hc: FC2) The client's tie of the commit index's monotone ghost, from `srvDurInv`. -/
theorem srvDurInv_tieC : srvDurInv γ rc i ⊢ □ rc.hk.net.tieC i rc.dur.ci := by
  unfold srvDurInv
  iintro ⟨-, -, -, -, #H⟩
  iexact H

theorem img_open' {E : CoPset} (e : ImgEv) (g : GName) (v : Option Pend)
    (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N) :
    imgLaw γ rc.hk rc.ownSS i ∗ imgPre rc.hk rc.ownSS i g v e ⊢ |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep e mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗ imgPost rc.hk rc.ownSS i g v e) := by
  unfold imgLaw
  iintro ⟨#HL, Har⟩
  iapply HL $$ %E %e %g %v %hm Har

/-- **Opening the client's image law at a store write's commit** (`ImgEv.w`), (#68 H2b, helper fz) lending
it the pending-write record, whole; (helper ht: P5-G8) and a log write's epoch token (`pvLend`), given back. -/
theorem img_open {E : CoPset} (op : WOp) (v : Option Pend) (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N) :
    imgLaw γ rc.hk rc.ownSS i ∗ rc.hk.img.ar i op ∗ □ rc.hk.net.tie i rc.dur.pw ∗
      (ghostVar rc.dur.pw (1 : Qp).half v ∗ pwW rc.hk i rc.dur.pw v ∗ pvLend rc.hk i op) ⊢
      |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep (.w op) mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗
        rc.hk.img.cl i op ∗ ghostVar rc.dur.pw 1 v ∗ pvLend rc.hk i op) := by
  show _ ⊢ |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep (.w op) mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗
        imgPost rc.hk rc.ownSS i rc.dur.pw v (.w op))
  iintro ⟨#HL, Har, #Ht, Hpw, HpwW, Hpv⟩
  iapply (img_open' γ rc i (.w op) rc.dur.pw v hm)
  iframe #; simp only [imgPre]; iframe; iexact Ht

/-- (helper ht: P5-G8) `img_open` at a log write, its epoch token `L` (`pvLend`'s value) apart. -/
theorem img_openL {E : CoPset} (op : WOp) (v : Option Pend) (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N)
    (L : IProp GF) (hL : pvLend (GF := GF) rc.hk i op = L) :
    imgLaw γ rc.hk rc.ownSS i ∗ rc.hk.img.ar i op ∗ □ rc.hk.net.tie i rc.dur.pw ∗
      (ghostVar rc.dur.pw (1 : Qp).half v ∗ pwW rc.hk i rc.dur.pw v) ∗ L ⊢
      |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep (.w op) mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗
        rc.hk.img.cl i op ∗ ghostVar rc.dur.pw 1 v ∗ L) := by
  subst hL
  iintro ⟨#HL, Har, #Ht, ⟨Hpw, HpwW⟩, Hpv⟩
  iapply (img_open γ rc i op v hm)
  iframe; iframe #

/-- (helper ht: P5-G8) `img_open` at a write that is no log write (its `pvLend` is `True`). -/
theorem img_openT {E : CoPset} (op : WOp) (v : Option Pend) (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N)
    (hv : ⊢ pvLend (GF := GF) rc.hk i op) :
    imgLaw γ rc.hk rc.ownSS i ∗ rc.hk.img.ar i op ∗ □ rc.hk.net.tie i rc.dur.pw ∗
      (ghostVar rc.dur.pw (1 : Qp).half v ∗ pwW rc.hk i rc.dur.pw v) ⊢
      |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep (.w op) mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗
        rc.hk.img.cl i op ∗ ghostVar rc.dur.pw 1 v) := by
  iintro ⟨#HL, Har, #Ht, Hpw, HpwW⟩
  ihave Hpv := hv
  imod (img_open γ rc i op v hm) $$ [HL Har Ht Hpw HpwW Hpv] with ⟨%mc, Hq, Hcl⟩
  · iframe; iframe #
  imodintro
  iexists mc
  iframe Hq
  iintro %m' %h Hq'
  imod Hcl $$ %m' %h Hq' with ⟨H1, H2, -⟩
  imodintro
  iframe

/-- `img_open` with the record held whole (a write whose window carries none of it: `NewRaft`'s pre write). -/
theorem img_open1 {E : CoPset} (op : WOp) (v : Option Pend) (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N)
    (hv : ⊢ pvLend (GF := GF) rc.hk i op) :
    imgLaw γ rc.hk rc.ownSS i ∗ rc.hk.img.ar i op ∗ □ rc.hk.net.tie i rc.dur.pw ∗ ghostVar rc.dur.pw 1 v ⊢
      |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep (.w op) mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗
        rc.hk.img.cl i op ∗ ghostVar rc.dur.pw 1 v) := by
  iintro ⟨#HL, Har, #Ht, Hpw⟩
  ihave Hpw := pw_lend rc.hk i rc.dur.pw v $$ Hpw
  iapply (img_openT γ rc i op v hm hv)
  iframe; iframe #

/-- **Opening the client's image law at a write under a snapshot** (`ImgEv.wsnap`). -/
theorem img_open_snap {E : CoPset} (op : WOp) (lat : SnapLatest) (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N) :
    imgLaw γ rc.hk rc.ownSS i ∗ iprop(rc.hk.img.ar i op ∗ ▷ rc.ownSS lat ∗ ⌜lat ≠ none⌝) ⊢
      |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep (.wsnap op lat) mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗
        iprop(rc.hk.img.cl i op ∗ ▷ rc.ownSS lat)) :=
  img_open' γ rc i (.wsnap op lat) rc.dur.pw none hm

/-- **Opening the client's image law at a step under a snapshot with no write** (`ImgEv.snap`). -/
theorem img_open_snap0 {E : CoPset} (lat : SnapLatest) (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N) :
    imgLaw γ rc.hk rc.ownSS i ∗ iprop(▷ rc.ownSS lat ∗ ⌜lat ≠ none⌝) ⊢
      |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep (.snap lat) mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗ ▷ rc.ownSS lat) :=
  img_open' γ rc i (.snap lat) rc.dur.pw none hm

/-- **Opening the client's image law at an election** (`ImgEv.lead`). -/
theorem img_open_lead {E : CoPset} (hm : ↑rc.hk.img.N ⊆ E ∧ ↑gprotN ⊆ E \ ↑rc.hk.img.N) :
    imgLaw γ rc.hk rc.ownSS i ⊢ |={E, E \ ↑rc.hk.img.N}=> ∃ mc : Img, imgQ γ i mc ∗
      (∀ m', ⌜ImgStep .lead mc m'⌝ -∗ imgQ γ i m' ={E \ ↑rc.hk.img.N, E}=∗ True) :=
  (sep_emp.2.trans (sep_mono_right true_intro)).trans (img_open' γ rc i .lead rc.dur.pw none hm)

/-- A leader's append (`StoreLogs` at the log's end, in its term) is the image's step. -/
theorem imgStep_app (m : Img) (T : Nat) (es : RLog) (L : RLog) (hl : m.log = L) (hub : m.ub = T) :
    ImgStep (.w (.store (L.length + 1) es)) m (m.app T es) := by
  subst hl hub
  unfold ImgStep Img.app
  refine ⟨?_, Or.inr rfl⟩
  simp

/-- The stored term's write is the image's step. -/
theorem imgStep_term (m : Img) (v : Nat) :
    ImgStep (.w (.setU (go!"CurrentTerm" : List w8) v)) m { m with ub := v, sc := m.sc } := by
  unfold ImgStep
  simp

/-- The stored candidate's write is the image's step. -/
theorem imgStep_cand (m : Img) (vb : List w8) :
    ImgStep (.w (.set (go!"LastVoteCand" : List w8) vb)) m { m with ub := m.ub, sc := vb } := by
  unfold ImgStep
  simp

/-- The vote's write (`LastVoteTerm`, for the stored candidate) is the image's step. -/
theorem imgStep_vote (m : Img) (T : Nat) (c : SID) (hc : m.sc = c) :
    ImgStep (.w (.setU (go!"LastVoteTerm" : List w8) T)) m (m.vote T c) := by
  unfold ImgStep Img.vote
  have hne : (go!"LastVoteTerm" : List w8) ≠ (go!"CurrentTerm" : List w8) := by decide
  simp only [hne, if_false, if_true]
  refine ⟨?_, ?_, ?_⟩
  · first | trivial | rfl | simp
  · rw [hc]; simp
  · intro x hx; simp [hx]

/-- A follower's append (`StoreLogs` at the log's end) is the image's step. -/
theorem imgStep_fstore (m : Img) (L es : RLog) (n : Nat) (hl : m.log = L) (hn : L.length = n) :
    ImgStep (.w (.store (n + 1) es)) m { m with log := L ++ es } := by
  subst hl hn
  unfold ImgStep
  refine ⟨?_, Or.inl rfl⟩
  simp

/-- A follower's truncation (`DeleteRange` from `n + 1`) is the image's step. -/
theorem imgStep_trunc (m : Img) (L : RLog) (n mx : Nat) (hl : m.log = L) :
    ImgStep (.w (.del (n + 1) mx)) m { m with log := L.take n } := by
  subst hl
  unfold ImgStep
  simp

/-- (crash) **The image's stored values set** (`imgSet_upd`), the client's quarter from `imgFree`. -/
theorem img_resync {E : CoPset} (N : Namespace) (hEN : ↑N ⊆ E ∧ ↑gprotN ⊆ E \ ↑N) (s : SState) (m : Img)
    (u : Nat) (c : List w8) (hu : s.term ≤ u) :
    Inv (GF := GF) γ ∗ imgFree γ N i ∗ srvOwn γ i s ∗ imgQ γ i m ⊢ |={E}=>
      srvOwn γ i s ∗ imgQ γ i { m with ub := u, sc := c } := by
  iintro ⟨#HI, #HF, Ho, Hq⟩
  imod (imgFree_open γ N i E hEN.1) $$ HF with ⟨%mc, Hqc, Hcl⟩
  imod (gprot.imgSet_upd γ _ hEN.2 i s m mc u c hu) $$ [HI Ho Hq Hqc] with ⟨Ho, Hq, Hqc, -⟩
  · iframe #; iframe
  imod Hcl $$ %_ Hqc with -
  imodintro
  iframe

/-- With no term step pending, the stored term is the server's. -/
theorem termDurOk_none (D : StableAbs) (s : SState) (h : termDurOk D s none) : curTermD D = s.term := by
  unfold termDurOk at h; unfold curTermD
  rcases h with ⟨_, h⟩ | ⟨t, h, _⟩ | ⟨h, _⟩
  · exact h
  · cases h
  · cases h

/-! ## Generic: a step of gprot's halves with the main goroutine's view -/

/-- (R2) The main goroutine's plain view agrees with the crash state (no pending step). -/
theorem durCore_srvV_agree (X : SrvDur) (s : SState) :
    durCore γ rc i X ∗ srvV rc s ⊢ durCore γ rc i X ∗ srvV rc s ∗ ⌜X.s = s ∧ X.tp = none ∧ X.dp = none⌝ :=
  durCore_srvVP_agree γ rc i X s none none

theorem durStores_with (X : SrvDur) (s : SState) (tp : Option TermPend) :
    durStores γ rc i { X with s := s, tp := tp } = durStores γ rc i X := rfl

theorem dpRes_dur (s : SState) (d : Nat × Nat) (dp : Option DiscPend) :
    dpRes (GF := GF) γ i { s with dur := d } dp = dpRes γ i s dp := by
  cases dp <;> rfl

/-- (R2) **A look at gprot's `srvOwn`** with the main goroutine's view, the state unchanged. -/
theorem durPeek {E : CoPset} (hE : ↑durN ⊆ E) (s : SState) (tp : Option TermPend)
    (dp : Option DiscPend) (P Q : IProp GF) :
    srvDurInv γ rc i ∗ srvVP rc s tp dp ∗ P ∗
      (srvOwn γ i s -∗ P -∗ |={E \ ↑durN}=> srvOwn γ i s ∗ Q) ⊢
      |NC={E}=> srvVP rc s tp dp ∗ Q := by
  iintro ⟨#Hi, Hv, HP, Hf⟩ Hnc
  imod (durOpen γ rc i hE) $$ Hi Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s tp dp $$ [Hc Hv]
  · iframe
  obtain ⟨hs, -, -⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hc⟩
  ihave Ho : srvOwn γ i s $$ [Ho]
  · rw [← hs]; iexact Ho
  imod Hf $$ Ho HP with ⟨Ho, HQ⟩
  imod Hcl $$ %X [Ho Hc] Hs with -
  · iunfold durCore; rw [hs]; iframe
  imodintro
  iframe

/-- (R2) **An in-memory step of the main goroutine**: only the durable prefix `dur` changes, and
only up (what the commit laws do); the couplings are unchanged. -/
theorem durStepV {E : CoPset} (hE : ↑durN ⊆ E) (s : SState) (tp : Option TermPend)
    (dp : Option DiscPend) (P : IProp GF) (Q : SState → IProp GF) :
    srvDurInv γ rc i ∗ srvVP rc s tp dp ∗ P ∗
      (srvOwn γ i s -∗ durView γ i (1 : Qp).half s.dur.1 -∗ P -∗
        |={E \ ↑durN}=> ∃ d : Nat × Nat, srvOwn γ i { s with dur := d } ∗
          durView γ i (1 : Qp).half d.1 ∗ ⌜s.dur.1 ≤ d.1⌝ ∗ Q { s with dur := d }) ⊢
      |NC={E}=> ∃ d : Nat × Nat, srvVP rc { s with dur := d } tp dp ∗ Q { s with dur := d } := by
  iintro ⟨#Hd, Hv, HP, Hf⟩ Hnc
  imod (durOpen γ rc i hE) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s tp dp $$ [Hc Hv]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  imod Hf $$ Ho Hdv HP with ⟨%d, Ho, Hdv, %hle, HQ⟩
  unfold srvVP
  imod (ghostVar_update_halves ({ s with dur := d }, tp, dp) rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  rw [← dpRes_dur γ i s d dp]
  rw [← durStores_with γ rc i X { s with dur := d } tp]
  imod Hcl $$ %({ X with s := { s with dur := d }, tp := tp }) [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla] Hs with -
  · iunfold durCore
    dsimp only
    try rw [hdp]
    iframe
    ipureintro
    exact ⟨hlo, hlc, hvm, htd, by have := hci.1; omega, ⟨q2_step _ _ _ _ _ _ _ _ hle (fun x st _ h => h) hci.2.1, hci.2.2⟩⟩
  imodintro
  iframe Hnc
  iexists d
  iframe

/-- (R2) `durPeek` at the main goroutine's plain view. -/
theorem durPeekV {E : CoPset} (hE : ↑durN ⊆ E) (s : SState) (P Q : IProp GF) :
    srvDurInv γ rc i ∗ srvV rc s ∗ P ∗
      (srvOwn γ i s -∗ P -∗ |={E \ ↑durN}=> srvOwn γ i s ∗ Q) ⊢
      |NC={E}=> srvV rc s ∗ Q :=
  durPeek γ rc i hE s none none P Q

/-- (R2) `durStepV` at the main goroutine's plain view. -/
theorem durStepVV {E : CoPset} (hE : ↑durN ⊆ E) (s : SState) (P : IProp GF) (Q : SState → IProp GF) :
    srvDurInv γ rc i ∗ srvV rc s ∗ P ∗
      (srvOwn γ i s -∗ durView γ i (1 : Qp).half s.dur.1 -∗ P -∗
        |={E \ ↑durN}=> ∃ d : Nat × Nat, srvOwn γ i { s with dur := d } ∗
          durView γ i (1 : Qp).half d.1 ∗ ⌜s.dur.1 ≤ d.1⌝ ∗ Q { s with dur := d }) ⊢
      |NC={E}=> ∃ d : Nat × Nat, srvV rc { s with dur := d } ∗ Q { s with dur := d } :=
  durStepV γ rc i hE s none none P Q

/-- (R2) The request's entries agree with the log below a committed index `k` of the current term
(`cmtIdx_llog`, entry by entry). -/
theorem crash_ents_match {E : CoPset} (hE : ↑gprotN ⊆ E) (s : SState) (prev : Nat) (ents : RLog) (k n : Nat) (hn : n = 0 ∨ prev + n ≤ k)
    (hn2 : n ≤ ents.length) :
    Inv (GF := GF) γ ∗ srvOwn γ i s ∗ cmtIdx γ s.term s.log k ∗
      ([∗list] j ↦ e ∈ ents, llogIdx γ s.term (prev + 1 + j) e) ⊢ |={E}=>
      srvOwn γ i s ∗ ⌜∀ m, m < n → ent s.log (prev + m + 1) = ents[m]?⌝ := by
  induction n with
  | zero =>
    iintro ⟨-, Ho, -, -⟩
    imodintro; iframe; ipureintro; intro m hm; omega
  | succ n ih =>
    iintro ⟨#HI, Ho, #Hc, #Hl⟩
    imod (ih (by omega) (by omega)) $$ [Ho] with ⟨Ho, %h⟩
    · iframe; iframe #
    obtain ⟨e, he⟩ : ∃ e, ents[n]? = some e := ⟨ents[n]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    ihave #He := BigSepL.bigSepL_lookup (Φ := fun j e => llogIdx (GF := GF) γ s.term (prev + 1 + j) e) he $$ Hl
    imod (gprot.cmtIdx_llog γ _ hE i s k (prev + 1 + n) e (by omega)) $$ [HI Ho Hc He] with ⟨Ho, %hen⟩
    · iframe #; try iframe
    imodintro
    iframe
    ipureintro
    intro m hm
    rcases Nat.lt_or_ge m n with h1 | h1
    · exact h m h1
    · rw [show m = n by omega, he, show prev + n + 1 = prev + 1 + n by omega]; exact hen

/-! ## The fact laws (the state unchanged) -/

section facts
variable {E : CoPset} (hE : ↑gprotN ∪ ↑durN ⊆ E) (s : SState)
include hE

theorem srvOwn_facts_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ isSrv γ i ∗
      ⌜(s.log = [] ∨ ent s.log 1 = some γ.g) ∧ s.dur.1 ≤ s.log.length ∧ s.cidx ≤ s.dur.1 ∧
        s.vterm ≤ s.term ∧ (s.log ≠ [] → 1 ≤ s.term) ∧ s.term < 2 ^ 62 ∧ s.log.length < 2 ^ 62 ∧
        (∀ k e, ent s.log k = some e → e.kind = kConfig → cfgValid γ.srvs (γ.cv e.data)) ∧
        (∀ k e, ent s.log k = some e →
          e.kind = kCommand ∨ e.kind = kNoop ∨ e.kind = kBarrier ∨ e.kind = kConfig)⌝ := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.srvOwn_facts γ _ (crash_hE_gprot hE) i s) $$ [HI Ho]
  iframe HI Ho

/-- (#68 H2b, helper la) The last entry's term is at most the server's term. -/
theorem srvOwn_lastTerm_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ ⌜lastTerm s.log ≤ s.term⌝ := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.srvOwn_lastTerm γ _ (crash_hE_gprot hE) i s) $$ [HI Ho]
  iframe HI Ho

theorem srvOwn_durLb_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ durLb γ i s.dur.1 := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.srvOwn_durLb γ _ (crash_hE_gprot hE) i s) $$ [HI Ho]
  iframe HI Ho

theorem durLb_le_R (k : Nat) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ durLb γ i k ⊢ |NC={E}=> srvV rc s ∗ ⌜k ≤ s.dur.1⌝ := by
  iintro ⟨#HI, #Hd, Hv, HP⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.durLb_le γ _ (crash_hE_gprot hE) i s k) $$ [HI Ho HP]
  iframe HI Ho; iexact HP

theorem srvOwn_vcand_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢
      |NC={E}=> srvV rc s ∗ ⌜0 < s.vterm → s.vcand ∈ γ.srvs⌝ := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.srvOwn_vcand γ _ (crash_hE_gprot hE) i s) $$ [HI Ho]
  iframe HI Ho

theorem vote_again_R (hv : 0 < s.vterm) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ voteIs γ i s.vterm s.vcand := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.vote_again γ _ (crash_hE_gprot hE) i s hv) $$ [HI Ho]
  iframe HI Ho

/-- (#68 H2b, helper lc) **The main goroutine's last vote is a granted vote** (`gprot.vote_again`). -/
theorem voteAgain_R (s : SState) (hv : 0 < s.vterm) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ voteIs γ i s.vterm s.vcand := by
  iintro ⟨#HI, #Hd, Hv⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s $$ [Hc Hv]
  · iframe
  obtain ⟨hs, -, -⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  subst hs
  imod (gprot.vote_again γ _ (crash_hE_gprot hE) i X.s hv) $$ [HI Ho] with ⟨Ho, #Hvote⟩
  · iframe #; iframe
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him] Hs with -
  · iunfold durCore; iframe; ipureintro; exact Hp
  imodintro
  iframe; iframe #

/-- (#68 H2b, hook R9: the client's image law at the election, `ImgEv.lead`.) -/
theorem becomeLeader_upd_R (Q : List SID) (hQ : isQuorumOf (cfgOfC γ.cv s.log) Q) (hN : ↑rc.hk.img.N ⊆ E) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ candIs γ i s.term s.log.length (lastTerm s.log) ∗
      ([∗list] j ∈ Q, voteIs γ j s.term i) ∗ ccfgOwn γ i s.term 0 ∗ ccfgOwn γ i s.term 0 ⊢
      |NC={E}=> srvV rc s ∗ leaderIs γ s.term i ∗ len0Is γ s.term s.log.length ∗
        ccfgOwn γ i s.term (lastCfgIdx s.log) ∗ ccfgOwn γ i s.term (lastCfgIdx s.log) := by
  iintro ⟨#HI, #Hd, Hv, H1, H2, H3, H4⟩ Hnc
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s $$ [Hc Hv]
  · iframe
  obtain ⟨hs, -, -⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  subst hs
  imod (img_open_lead γ rc i (img_masks_E rc.hk.img hE hN)) $$ HL with ⟨%mc, Hqc, Hicl⟩
  imod (gprot.becomeLeader_upd γ _ (img_masks_E rc.hk.img hE hN).2 i X.s Q hQ m mc)
    $$ [HI Ho H1 H2 H3 H4 Hq Hqc] with ⟨Ho, #Hl, #Hlen, Hc1, Hc2, %m', Hq, Hqc, %hm'⟩
  · iframe #; iframe
  obtain ⟨hmc, he, hsub⟩ := hm'
  have hst : ImgStep .lead mc m' := by rw [hmc]; exact ⟨he, hsub⟩
  imod Hicl $$ %m' %hst Hqc with -
  have hm2 : m'.ub = curTermD X.D ∧ m'.sc = candD X.D :=
    ⟨(congrArg Img.ub he).trans hm.1, (congrArg Img.sc he).trans hm.2⟩
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists m'; iframe; ipureintro; exact hm2
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him] Hs with -
  · iunfold durCore; iframe; ipureintro; exact Hp
  imodintro
  iframe
  iframe #

theorem installCfg_upd_R (p : Nat) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ∗ ccfgOwn γ i s.term p ∗
      ccfgOwn γ i s.term p ⊢
      |NC={E}=> srvV rc s ∗ ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
        ccfgOwn γ i s.term (lastCfgIdx s.log) := by
  iintro ⟨#HI, #Hd, Hv, H1, H2, H3⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.installCfg_upd γ _ (crash_hE_gprot hE) i s p)
  iframe
  iexact HI

theorem ackLeader_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ⊢
      |NC={E}=> srvV rc s ∗ ackIs γ i s.term s.log.length := by
  iintro ⟨#HI, #Hd, Hv, HP⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.ackLeader γ _ (crash_hE_gprot hE) i s) $$ [HI Ho HP]
  iframe HI Ho; iexact HP

theorem ackFollower_R (prev pt : Nat) (ents : RLog) (lci : Nat)
    (hpre : prevMatch s.log prev pt ∧ matchedUpTo s.log prev ents ents.length) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ aeValid γ s.term prev pt ents lci ⊢
      |NC={E}=> srvV rc s ∗ ackIs γ i s.term (prev + ents.length) := by
  iintro ⟨#HI, #Hd, Hv, HP⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.ackFollower γ _ (crash_hE_gprot hE) i s prev pt ents lci hpre) $$ [HI Ho HP]
  iframe HI Ho; iexact HP

theorem append_bound_R (n : Nat) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ receipt n ⊢
      |NC={E}=> srvV rc s ∗ receipt n ∗ ⌜s.log.length + n < 2 ^ 62⌝ := by
  iintro ⟨#HI, #Hd, Hv, HP⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.append_bound γ _ (crash_hE_gprot hE) i s n) $$ [HI Ho HP]
  iframe HI Ho; iexact HP

theorem llogIdx_leader_R (k : Nat) (e : Entry) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ∗ llogIdx γ s.term k e ⊢
      |NC={E}=> srvV rc s ∗ ⌜ent s.log k = some e⌝ := by
  iintro ⟨#HI, #Hd, Hv, H1, H2⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.llogIdx_leader γ _ (crash_hE_gprot hE) i s k e)
  iframe
  iexact HI

/-- (#68 H2b, helper rb) A leader's election-time log is within its log (`gprot.len0_le_log`). -/
theorem len0_le_log_R (n0 : Nat) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ∗ len0Is γ s.term n0 ⊢
      |NC={E}=> srvV rc s ∗ ⌜n0 ≤ s.log.length⌝ := by
  iintro ⟨#HI, #Hd, Hv, H1, H2⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.len0_le_log γ _ (crash_hE_gprot hE) i s n0)
  iframe
  iexact HI

theorem applied_C_R (x : Nat) (e : Entry) (hx : 1 ≤ x ∧ x ≤ s.dur.1) (he : ent s.log x = some e) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ CIdx γ x e := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.applied_C γ _ (crash_hE_gprot hE) i s x e hx he) $$ [HI Ho]
  iframe HI Ho

theorem cfgPrevCommitted_R (p : Nat) (e : Entry) (he : ent s.log p = some e) (hk : e.kind = kConfig) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢
      |NC={E}=> srvV rc s ∗ cmtIdx γ s.term s.log (lastCfgIdx (s.log.take (p - 1))) := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.cfgPrevCommitted γ _ (crash_hE_gprot hE) i s p e he hk) $$ [HI Ho]
  iframe HI Ho

theorem cmtIdx_dur_R (k : Nat) (hk : k ≤ s.dur.1) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ cmtIdx γ s.term s.log k := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.cmtIdx_dur γ _ (crash_hE_gprot hE) i s k hk) $$ [HI Ho]
  iframe HI Ho

theorem cmtIdx_llog_R (k j : Nat) (e : Entry) (hj : j ≤ k) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ cmtIdx γ s.term s.log k ∗ llogIdx γ s.term j e ⊢
      |NC={E}=> srvV rc s ∗ ⌜ent s.log j = some e⌝ := by
  iintro ⟨#HI, #Hd, Hv, H1, H2⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.cmtIdx_llog γ _ (crash_hE_gprot hE) i s k j e hj)
  iframe
  iexact HI

theorem srvOwn_CLb_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ CLb γ (s.log.take s.dur.1) := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.srvOwn_CLb γ _ (crash_hE_gprot hE) i s) $$ [HI Ho]
  iframe HI Ho

theorem llogPre_leader_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ⊢
      |NC={E}=> srvV rc s ∗ llogPre γ s.term s.log := by
  iintro ⟨#HI, #Hd, Hv, HP⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.llogPre_leader γ _ (crash_hE_gprot hE) i s) $$ [HI Ho HP]
  iframe HI Ho; iexact HP

theorem llogPre_srv_R :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ⊢ |NC={E}=> srvV rc s ∗ llogPre γ (lastTerm s.log) s.log := by
  iintro ⟨#HI, #Hd, Hv⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.llogPre_srv γ _ (crash_hE_gprot hE) i s) $$ [HI Ho]
  iframe HI Ho

theorem srvOwn_now_R (s0 : Snap) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ histLb γ s0 ⊢ |NC={E}=> srvV rc s ∗
      ∃ s', histLb γ s' ∗ ⌜snapLe s0 s' ∧ s'.term i = s.term ∧ s'.dur i = s.dur.1⌝ := by
  iintro ⟨#HI, #Hd, Hv, HP⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.srvOwn_now γ _ (crash_hE_gprot hE) i s s0) $$ [HI Ho HP]
  iframe HI Ho; iexact HP

theorem srvOwn_now_leader_R (s0 : Snap) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ∗ histLb γ s0 ⊢ |NC={E}=> srvV rc s ∗
      ∃ s', histLb γ s' ∗
        ⌜snapLe s0 s' ∧ s'.term i = s.term ∧ s'.dur i = s.dur.1 ∧ s'.llen s.term = s.log.length⌝ := by
  iintro ⟨#HI, #Hd, Hv, H1, H2⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.srvOwn_now_leader γ _ (crash_hE_gprot hE) i s s0)
  iframe
  iexact HI

theorem truncate_gt_dur_R (prev pt : Nat) (ents : RLog) (lci j : Nat)
    (hpre : prevMatch s.log prev pt ∧ matchedUpTo s.log prev ents j ∧ j < ents.length ∧
      prev + 1 + j ≤ s.log.length ∧ termAt s.log (prev + 1 + j) ≠ termAt ents (j + 1)) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ aeValid γ s.term prev pt ents lci ⊢
      |NC={E}=> srvV rc s ∗ ⌜s.dur.1 < prev + 1 + j⌝ := by
  iintro ⟨#HI, #Hd, Hv, HP⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  iapply (gprot.truncate_gt_dur γ _ (crash_hE_gprot hE) i s prev pt ents lci j hpre) $$ [HI Ho HP]
  iframe HI Ho; iexact HP

/-- (R2, for R4a's appendEntries) **A valid request matches the log up to the durable prefix**: with its
previous entry matched, its entries agree with the log up to `dur` (a mismatch below `dur` would be a
truncation of a durable entry: `truncate_gt_dur`). -/
theorem aeValid_match_dur_R (prev pt : Nat) (ents : RLog) (lci : Nat) (hp : prevMatch s.log prev pt) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ aeValid γ s.term prev pt ents lci ⊢
      |NC={E}=> srvV rc s ∗ ⌜matchedUpTo s.log prev ents (Min.min ents.length (s.dur.1 - prev)) ∧
        ∀ m, m < Min.min ents.length (s.dur.1 - prev) → ent s.log (prev + m + 1) = ents[m]?⌝ := by
  iintro ⟨#HI, #Hd, Hv, #Hae⟩
  iapply (durPeekV γ rc i (crash_hE_dur hE) s iprop(True) _)
  iframe Hd Hv
  isplitl []
  · itrivial
  iintro Ho -
  imod (gprot.srvOwn_facts γ _ (crash_hE_gprot hE) i s) $$ [HI Ho] with ⟨Ho, -, %hf⟩
  · iframe #; try iframe
  have hdl := hf.2.1
  imod (gprot.cmtIdx_dur γ _ (crash_hE_gprot hE) i s s.dur.1 (Nat.le_refl _)) $$ [HI Ho] with ⟨Ho, #Hcm⟩
  · iframe #; try iframe
  ihave #Hae' := Hae
  iunfold aeValid at Hae'
  icases Hae' with ⟨-, -, #Hents, -⟩
  imod (crash_ents_match γ i (crash_hE_gprot hE) s prev ents s.dur.1 (Min.min ents.length (s.dur.1 - prev))
    (by omega) (by omega)) $$ [HI Ho Hcm Hents] with ⟨Ho, %hents⟩
  · iframe #; try iframe
  rcases crash_least (fun m => termAt s.log (prev + 1 + m) ≠ termAt ents (m + 1))
      (Min.min ents.length (s.dur.1 - prev)) with hall | ⟨m, hm, hne, hmin⟩
  · imodintro
    iframe
    ipureintro
    refine ⟨⟨by omega, fun j' hj' => ⟨by omega, ?_⟩⟩, hents⟩
    exact Classical.byContradiction (hall j' hj')
  · have hmin' : ∀ j', j' < m → termAt s.log (prev + 1 + j') = termAt ents (j' + 1) :=
      fun j' hj' => Classical.byContradiction (hmin j' hj')
    imod (gprot.truncate_gt_dur γ _ (crash_hE_gprot hE) i s prev pt ents lci m
      ⟨hp, ⟨by omega, fun j' hj' => ⟨by omega, hmin' j' hj'⟩⟩, by omega, by omega, hne⟩)
      $$ [HI Ho Hae] with ⟨Ho, %hgt⟩
    · iframe #; try iframe
    exfalso; omega

/-! ## In-memory commits (`dur` grows) -/

theorem learnCommitLeader_R (k k' p m : Nat) (hk : k ≤ k') :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ leaderIs γ s.term i ∗ commitIs γ s.term k' p ∗
      pubOwn γ i s.term m ⊢
      |NC={E}=> ∃ d : Nat × Nat, srvV rc { s with dur := d } ∗ durLb γ i k ∗
        pubOwn γ i s.term (Max.max m k) ∗ pubIs γ s.term k ∗ ⌜d.1 = Max.max s.dur.1 k⌝ := by
  iintro ⟨#HI, #Hd, Hv, #Hl, #Hc, Hp⟩ Hnc
  imod (durStepVV γ rc i (crash_hE_dur hE) s (pubOwn γ i s.term m)
    (fun s' => iprop(durLb γ i k ∗ pubOwn γ i s.term (Max.max m k) ∗ pubIs γ s.term k ∗
      ⌜s'.dur.1 = Max.max s.dur.1 k⌝))) $$ [Hd Hv Hp] Hnc with ⟨Hnc, %d, Hv, #Hlb, Hp, #Hpub, %hd⟩
  · iframe Hd Hv Hp
    iintro Ho Hdv Hp
    imod (gprot.learnCommitLeader γ _ (crash_hE_gprot hE) i s k k' p m hk) $$ [HI Ho Hdv Hl Hc Hp]
      with ⟨%d, Ho, Hdv, #Hlb, Hp, #Hpub, %hd⟩
    · iframe #; try iframe
    imodintro
    iexists d
    iframe
    iframe #
    ipureintro
    exact ⟨by omega, hd⟩
  imodintro
  iframe Hnc
  iexists d
  iframe
  iframe #
  ipureintro
  exact hd

theorem learnCommitFollower_R (prev pt : Nat) (ents : RLog) (lci v : Nat)
    (hpre : prevMatch s.log prev pt ∧ matchedUpTo s.log prev ents ents.length ∧
      v ≤ prev + ents.length ∧ 0 < Min.min lci v) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ aeValid γ s.term prev pt ents lci ⊢
      |NC={E}=> ∃ d : Nat × Nat, srvV rc { s with dur := d } ∗ durLb γ i (Min.min lci v) ∗
        ⌜d.1 = Max.max s.dur.1 (Min.min lci v)⌝ := by
  iintro ⟨#HI, #Hd, Hv, #Hae⟩ Hnc
  imod (durStepVV γ rc i (crash_hE_dur hE) s iprop(True)
    (fun s' => iprop(durLb γ i (Min.min lci v) ∗ ⌜s'.dur.1 = Max.max s.dur.1 (Min.min lci v)⌝)))
    $$ [Hd Hv] Hnc with ⟨Hnc, %d, Hv, #Hlb, %hd⟩
  · iframe Hd Hv
    isplitl []
    · itrivial
    iintro Ho Hdv -
    imod (gprot.learnCommitFollower γ _ (crash_hE_gprot hE) i s prev pt ents lci v hpre) $$ [HI Ho Hdv Hae]
      with ⟨%d, Ho, Hdv, #Hlb, %hd⟩
    · iframe #; try iframe
    imodintro
    iexists d
    iframe
    iframe #
    ipureintro
    exact ⟨by omega, hd⟩
  imodintro
  iframe Hnc
  iexists d
  iframe
  iframe #
  ipureintro
  exact hd

end facts

/-! ## The atomics' cells -/

section cells
variable {E : CoPset} (hE : ↑gprotN ∪ ↑durN ⊆ E)
include hE

/-- (R2) **The term step at the `currentTerm` store** (inside `termCell`'s update, `E = ⊤ \ ↑termN`),
adopting `t`: the pending `tp = .set t` (recorded at `SetUint64`'s commit, `setUint64_term_au`)
fired (`setTerm_upd`, its `termOk` from `tpRes`). -/
theorem setTerm_R (s : SState) (t t0 : Nat) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvVP rc s (some (.set t)) none ∗ termV rc t0 ⊢
      |NC={E}=> srvV rc { s with term := t } ∗ termV rc t ∗ termLb γ i t := by
  iintro ⟨#HI, #Hd, Hv, Ht⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s _ _ $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_termV_agree γ rc i X t0 $$ [Hc Ht]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  have hle : s.term ≤ t := by
    unfold termDurOk at htd
    rcases htd with ⟨h, _⟩ | ⟨t', h, _, h'⟩ | ⟨h, _⟩
    · cases h
    · cases h; exact h'
    · cases h
  have hdt : uint.nat ((X.D.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0)) = t := by
    unfold termDurOk at htd
    rcases htd with ⟨h, _⟩ | ⟨t', h, h1, _⟩ | ⟨h, _⟩
    · cases h
    · cases h; exact h1
    · cases h
  iunfold tpRes at Htp
  have hub : t ≤ m.ub := by rw [hm.1]; exact Nat.le_of_eq hdt.symm
  imod (gprot.setTerm_upd γ _ (crash_hE_gprot hE) i s t hle m hub) $$ [HI Ho Htc Htp Hq] with ⟨Ho, Htc, #Hlb, Hq⟩
  · iframe #; try iframe
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists m; iframe; ipureintro; exact hm
  unfold srvVP termV
  imod (ghostVar_update_halves ({ s with term := t }, (none : Option TermPend), (none : Option DiscPend))
    rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  ihave ⟨%stq, Htv, Htvk⟩ := tvOwn_step γ rc i s.term (some (.set t)) (by simp) $$ Htv
  imod (ghostVar_update_halves t rc.dur.tv _ _) $$ Htv Ht with ⟨Htv, Ht⟩
  ihave Htv := Htvk $$ %_ Htv
  rw [← durStores_with γ rc i X { s with term := t } none]
  imod Hcl $$ %({ X with s := { s with term := t }, tp := none }) [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Hla Hbp Him] Hs with -
  · iunfold durCore
    dsimp only
    try rw [hdp]
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨hlo, hlc, ?_, ?_, ⟨hci.1, hci.2.1, hci.2.2.1, (by simp), (by simp)⟩⟩
    · unfold voteMatches at hvm ⊢
      obtain ⟨h1, h2⟩ := hvm
      refine ⟨h1, ?_⟩
      rcases h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp only; omega))
      · exact Or.inr (Or.inr h)
    · unfold termDurOk
      exact Or.inl ⟨rfl, hdt⟩
  imodintro
  unfold srvV
  iframe
  iframe #

/-- (R2) **The election's term step at the `currentTerm` store** (`electTerm_upd`, its receipt from
`tpRes`). -/
theorem electTerm_R (s : SState) (t0 : Nat) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvVP rc s (some .elect) none ∗ termV rc t0 ⊢
      |NC={E}=> srvV rc { s with term := s.term + 1 } ∗ termV rc (s.term + 1) ∗
        termLb γ i (s.term + 1) ∗ candIs γ i (s.term + 1) s.log.length (lastTerm s.log) ∗
        pubOwn γ i (s.term + 1) 0 ∗ ccfgOwn γ i (s.term + 1) 0 ∗ ccfgOwn γ i (s.term + 1) 0 := by
  iintro ⟨#HI, #Hd, Hv, Ht⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s _ _ $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_termV_agree γ rc i X t0 $$ [Hc Ht]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  have hdt : uint.nat ((X.D.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0)) = s.term + 1 := by
    unfold termDurOk at htd
    rcases htd with ⟨h, _⟩ | ⟨t', h, h1, _⟩ | ⟨h, h1⟩
    · cases h
    · cases h
    · exact h1
  iunfold tpRes at Htp
  have hub : s.term + 1 ≤ m.ub := by rw [hm.1]; exact Nat.le_of_eq hdt.symm
  imod (gprot.electTerm_upd γ _ (crash_hE_gprot hE) i s m hub) $$ [HI Ho Htc Htp Hq]
    with ⟨Ho, Htc, #Hlb, #Hcand, Hpub, Hcc1, Hcc2, Hq⟩
  · iframe #; try iframe
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists m; iframe; ipureintro; exact hm
  unfold srvVP termV
  imod (ghostVar_update_halves ({ s with term := s.term + 1 }, (none : Option TermPend), (none : Option DiscPend))
    rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  ihave ⟨%stq, Htv, Htvk⟩ := tvOwn_step γ rc i s.term (some .elect) (by simp) $$ Htv
  imod (ghostVar_update_halves (s.term + 1) rc.dur.tv _ _) $$ Htv Ht with ⟨Htv, Ht⟩
  ihave Htv := Htvk $$ %_ Htv
  rw [← durStores_with γ rc i X { s with term := s.term + 1 } none]
  imod Hcl $$ %({ X with s := { s with term := s.term + 1 }, tp := none }) [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Hla Hbp Him] Hs with -
  · iunfold durCore
    dsimp only
    try rw [hdp]
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨hlo, hlc, ?_, ?_, ⟨hci.1, hci.2.1, hci.2.2.1, (by simp), (by simp)⟩⟩
    · unfold voteMatches at hvm ⊢
      obtain ⟨h1, h2⟩ := hvm
      refine ⟨h1, ?_⟩
      rcases h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simp only; omega))
      · exact Or.inr (Or.inr h)
    · unfold termDurOk
      exact Or.inl ⟨rfl, hdt⟩
  imodintro
  unfold srvV
  iframe
  iframe #

/-- (R2) **The commit index at the `commitIndex` store** (inside `cidxCell`'s update,
`E = ⊤ \ ↑cidxN`; `setCidx_upd`). -/
theorem setCidx_R (s : SState) (c c0 : Nat) (hc : c ≤ s.dur.1) :
    Inv γ ∗ srvDurInv γ rc i ∗ srvV rc s ∗ cidxV rc c0 ⊢
      |NC={E}=> srvV rc { s with cidx := c } ∗ cidxV rc c ∗ ⌜c0 = s.cidx⌝ := by
  iintro ⟨#HI, #Hd, Hv, Ht⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_cidxV_agree γ rc i X c0 $$ [Hc Ht]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  imod (gprot.setCidx_upd γ _ (crash_hE_gprot hE) i s c hc) $$ [HI Ho Hcc] with ⟨Ho, Hcc⟩
  · iframe #; try iframe
  unfold srvV cidxV
  imod (ghostVar_update_halves ({ s with cidx := c }, (none : Option TermPend), (none : Option DiscPend))
    rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  imod (ghostVar_update_halves c rc.dur.cv _ _) $$ Hcv Ht with ⟨Hcv, Ht⟩
  rw [← durStores_with γ rc i X { s with cidx := c } none]
  imod Hcl $$ %({ X with s := { s with cidx := c }, tp := none }) [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla] Hs with -
  · iunfold durCore
    dsimp only
    try rw [hdp]
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    exact ⟨hlo, hlc, hvm, htd, ⟨hci.1, hci.2.1, hci.2.2.1, (by simp), (by simp)⟩⟩
  imodintro
  iframe
  ipureintro; rw [← Hat, hs]

/-- (R2) The term atomic's view is the main goroutine's term (was `termCouple_agree`). -/
theorem termV_agree_R (s : SState) (tp : Option TermPend) (dp : Option DiscPend) (t : Nat) :
    srvDurInv γ rc i ∗ srvVP rc s tp dp ∗ termV rc t ⊢
      |NC={E}=> srvVP rc s tp dp ∗ termV rc t ∗ ⌜t = s.term⌝ := by
  iintro ⟨#Hd, Hv, Ht⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s tp dp $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_termV_agree γ rc i X t $$ [Hc Ht]
  · iframe
  imod Hcl $$ %X Hc Hs with -
  imodintro
  iframe
  ipureintro
  rw [← Hat, Hag.1]

/-- (R2) The commit index atomic's view is the main goroutine's (was `cidxCouple_agree`). -/
theorem cidxV_agree_R (s : SState) (tp : Option TermPend) (dp : Option DiscPend) (c : Nat) :
    srvDurInv γ rc i ∗ srvVP rc s tp dp ∗ cidxV rc c ⊢
      |NC={E}=> srvVP rc s tp dp ∗ cidxV rc c ∗ ⌜c = s.cidx⌝ := by
  iintro ⟨#Hd, Hv, Ht⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s tp dp $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_cidxV_agree γ rc i X c $$ [Hc Ht]
  · iframe
  imod Hcl $$ %X Hc Hs with -
  imodintro
  iframe
  ipureintro
  rw [← Hat, Hag.1]

/-- (R2) The term atomic's value is a lower bound of the server's term (was `termCouple_get_lb`). -/
theorem termV_lb_R (t : Nat) :
    srvDurInv γ rc i ∗ termV rc t ⊢ |NC={E}=> termV rc t ∗ termLb γ i t := by
  iintro ⟨#Hd, Ht⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_termV_agree γ rc i X t $$ [Hc Ht]
  · iframe
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  rw [Hat]
  ihave ⟨Htc, #Hlb⟩ := gprot.termCouple_get_lb γ i t $$ Htc
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla] Hs with -
  · iunfold durCore; rw [Hat]; iframe
    ipureintro; exact Hp
  imodintro
  iframe
  all_goals first | (ipureintro; assumption) | iframe #

/-- (R2) A lower bound of the server's term is at most the atomic's value (was `termCouple_lb`). -/
theorem termV_le_R (t t' : Nat) :
    srvDurInv γ rc i ∗ termV rc t ∗ termLb γ i t' ⊢ |NC={E}=> termV rc t ∗ ⌜t' ≤ t⌝ := by
  iintro ⟨#Hd, Ht, #Hlb⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_termV_agree γ rc i X t $$ [Hc Ht]
  · iframe
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  rw [Hat]
  ihave %hle := gprot.termCouple_lb γ i t t' $$ [Htc Hlb]
  · iframe #; try iframe
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla] Hs with -
  · iunfold durCore; rw [Hat]; iframe
    ipureintro; exact Hp
  imodintro
  iframe
  all_goals first | (ipureintro; assumption) | iframe #

/-- (R2) A snapshot of the history at the atomic's term (was `termCouple_now`). -/
theorem termV_now_R (t : Nat) (s0 : Snap) :
    Inv γ ∗ srvDurInv γ rc i ∗ isSrv γ i ∗ termV rc t ∗ histLb γ s0 ⊢
      |NC={E}=> termV rc t ∗ ∃ s', histLb γ s' ∗ ⌜snapLe s0 s' ∧ s'.term i = t⌝ := by
  iintro ⟨#HI, #Hd, #Hsrv, Ht, #Hh⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_termV_agree γ rc i X t $$ [Hc Ht]
  · iframe
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  rw [Hat]
  imod (gprot.termCouple_now γ _ (crash_hE_gprot hE) i t s0) $$ [HI Hsrv Htc Hh] with ⟨Htc, HQ⟩
  · iframe #; try iframe
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla] Hs with -
  · iunfold durCore; rw [Hat]; iframe
    ipureintro; exact Hp
  imodintro
  iframe
  all_goals first | (ipureintro; assumption) | iframe #

/-- (R2) A leader's replication reads the commit index (was `readCidx_repl`). -/
theorem readCidx_repl_R (T c : Nat) :
    Inv γ ∗ srvDurInv γ rc i ∗ cidxV rc c ∗ leaderIs γ T i ∗ termLb γ i T ⊢
      |NC={E}=> cidxV rc c ∗ (lciOk γ T c ∨ termLb γ i (T + 1)) := by
  iintro ⟨#HI, #Hd, Ht, #Hl, #Hlb⟩ Hnc
  imod (durOpen γ rc i (crash_hE_dur hE)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Ht, %Hat⟩ := durCore_cidxV_agree γ rc i X c $$ [Hc Ht]
  · iframe
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  rw [Hat]
  imod (gprot.readCidx_repl γ _ (crash_hE_gprot hE) i T c) $$ [HI Hcc Hl Hlb] with ⟨Hcc, HQ⟩
  · iframe #; try iframe
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst Htv Hcv Hcomp Hpend Htp Hdp Hla] Hs with -
  · iunfold durCore; rw [Hat]; iframe
    ipureintro; exact Hp
  imodintro
  iframe
  all_goals first | (ipureintro; assumption) | iframe #

end cells

/-! ## Inside an opened core (for the stores' atomic updates) -/

section core
variable {E : CoPset} (hE : ↑gprotN ⊆ E)
include hE

/-- (R2) A leader's replication reads entry `k` from the log store (inside `logRead_au`, the entry
the store's `logOk` gives; was `readLog_repl` over `logCell`). -/
theorem readLog_repl_core (X : SrvDur) (T k : Nat) (e : Entry) (he : ent X.s.log k = some e) :
    Inv γ ∗ durCore γ rc i X ∗ leaderIs γ T i ∗ termLb γ i T ⊢ |={E}=>
      durCore γ rc i X ∗ (llogIdx γ T k e ∨ termLb γ i (T + 1)) := by
  iintro ⟨#HI, Hc, #Hl, #Hlb⟩
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  imod (gprot.readLog_repl γ _ hE i T k X.s.log e he) $$ [HI Hlc Hl Hlb] with ⟨Hlc, HQ⟩
  · iframe #; try iframe
  imodintro
  iframe HQ
  iunfold durCore
  iframe
  ipureintro; exact Hp

/-- (R2) The stored entries are the protocol log's (from `logOk`). -/
theorem durCore_logOk (X : SrvDur) :
    durCore γ rc i X ⊢ durCore γ rc i X ∗
      ⌜logOk rc.fx X.A X.s.log X.lo ∧ X.lo ≤ X.c + 1 ∧ uint.nat X.A.ci ≤ X.s.dur.1⌝ := by
  iintro Hc
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  iunfold durCore
  iframe
  ipureintro
  exact ⟨Hp, Hp.1, Hp.2.1, Hp.2.2.2.2.1⟩

/-- (R2) The protocol facts of the core's state (`srvOwn_facts` on it). -/
theorem durCore_facts (X : SrvDur) :
    Inv γ ∗ durCore γ rc i X ⊢ |={E}=> durCore γ rc i X ∗
      ⌜X.s.dur.1 ≤ X.s.log.length ∧ X.s.cidx ≤ X.s.dur.1 ∧ X.s.vterm ≤ X.s.term ∧
        X.s.log.length < 2 ^ 62⌝ := by
  iintro ⟨#HI, Hc⟩
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  imod (gprot.srvOwn_facts γ _ hE i X.s) $$ [HI Ho] with ⟨Ho, -, %hf⟩
  · iframe #; try iframe
  imodintro
  iunfold durCore
  iframe
  ipureintro
  exact ⟨Hp, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2.1⟩

/-- (R2) The installed snapshot's discard on the opened core (`installDiscard_upd`, R4b/R5's
`DeleteRange` with `Pend.discard`): the new log and durable prefix, the main goroutine's view (lent
in the window) and the pending discard cleared, the store emptied by the delete (`A'.m = ∅`, R5 Q4:
the log after the discard is the committed prefix of length `d.x`, none of which the store keeps),
the store's lower bound `d.x + 1` and the compaction frontier raised to `d.x` (with the main
goroutine's half of its authority; the latest snapshot is at least `d.x`, `latLb`). -/
theorem installDiscard_core (X : SrvDur) (s : SState) (d : DiscPend) (A' : LogAbs) (c0 : Nat) (mc : Img)
    (hd : X.s = s ∧ X.dp = some d ∧ X.pend = none)
    (hA : A'.m = ∅ ∧ A'.staged = X.A.staged ∧ A'.ci = X.A.ci) :
    Inv γ ∗ durCore γ rc i X ∗ srvVP rc s X.tp (some d) ∗ monoNatAuthOwn rc.dur.comp (1 : Qp).half c0 ∗
      latLb rc d.x ∗ applLb rc d.x ∗ imgQ γ i mc ⊢ |={E}=>
      ∃ (X' : SrvDur), durCore γ rc i X' ∗ srvVP rc X'.s X.tp none ∗
        (∃ m' : Img, imgQ γ i m' ∗ ⌜m' = { mc with log := m'.log }⌝) ∗
        monoNatAuthOwn rc.dur.comp (1 : Qp).half d.x ∗ durLb γ i d.x ∗
        ([∗list] k ↦ e ∈ X'.s.log, CIdx γ (k + 1) e) ∗
        ⌜X'.A = A' ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = none ∧ X'.c = d.x ∧
          X'.lo = d.x + 1 ∧ X'.s.log.length = d.x ∧ lastTerm X'.s.log = d.st ∧ X'.s.dur.1 = d.x ∧
          X'.s.term = s.term ∧ X'.s.vterm = s.vterm ∧ X'.s.vcand = s.vcand ∧ X'.s.cidx = s.cidx⌝ := by
  iintro ⟨#HI, Hc, Hv, Hcm, #Hll, #Happ, Hqc⟩
  obtain ⟨hs, hdp, hpe⟩ := hd
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  rw [hs, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
  have hcx := hcd d rfl
  iunfold dpRes at Hdp
  icases Hdp with ⟨#Hae, #Hl, %hpre⟩
  imod (gprot.srvOwn_durLb γ _ hE i s) $$ [HI Ho] with ⟨Ho, #Hdl0⟩
  · iframe #; try iframe
  imod (gprot.installDiscard_upd γ _ hE i s d.x d.st d.ℓ hpre.1 hpre.2.1 hpre.2.2 m mc) $$ [HI Ho Hlc Hdv Hae Hl Hq Hqc]
    with ⟨%L', %dd, Ho, Hlc, Hdv, #Hlbx, %hL, HC, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists { m with log := L' }; iframe; ipureintro; exact hm
  ihave %hmono := gprot.durView_lb γ i _ dd.1 s.dur.1 $$ [Hdv Hdl0]
  · iframe #; try iframe
  unfold latLb
  iunfold latLoAuth at Hla
  icases Hla with ⟨Hla, Hlo⟩
  ihave %hlat := monoNatLbOwn_valid rc.dur.lat 1 _ d.x $$ Hla Hll
  imod (mono_nat_own_update (γ := rc.dur.lo) (d.x + 1) (show X.lo ≤ d.x + 1 by have := hdl d rfl; omega)) $$ Hlo with ⟨Hlo, -⟩
  ihave Hla : latLoAuth rc X.lat (d.x + 1) $$ [Hla Hlo]
  · iunfold latLoAuth; iframe
  imod (gprot.monoNat_update_halves rc.dur.comp X.c c0 d.x (by omega)) $$ [Hcomp Hcm] with ⟨Hcomp, Hcm, -⟩
  · iframe
  unfold srvVP
  imod (ghostVar_update_halves ({ s with log := L', dur := dd }, X.tp, (none : Option DiscPend)) rc.dur.sv _ _)
    $$ Hsv Hv with ⟨Hsv, Hv⟩
  ihave Hbp' : bootPinF rc X.lat X.pend none $$ [Hbp]
  · unfold bootPinF
    obtain ⟨m, b, hlm, hmi, -⟩ := hq5b d rfl
    rw [hlm]
    unfold latApplF
    iright
    rw [hmi]
    iexact Happ
  imodintro
  iexists ({ X with s := { s with log := L', dur := dd }, A := A', lo := d.x + 1, c := d.x, dp := none })
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hla Hbp' Him]
  · iunfold durCore
    dsimp only
    rw [hA.2.1]
    simp only [dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨?_, by omega, hvm, htd, by rw [hA.2.2]; exact Nat.le_trans hci hmono, ⟨⟨fun d' h => (by cases h), ?_, by have := hlat.2; omega⟩, fun d' h => (by cases h), (by simp), (by simp)⟩⟩
    · unfold logOk
      rw [hA.1]
      refine ⟨?_, ?_, ?_⟩
      · intro k e h; simp at h
      · intro k h1 h2; omega
      · intro _ k e h; simp at h
    · intro x st id h; rw [hpe] at h; cases h
  iframe Hv
  isplitl [Hqc]
  · iexists { m with log := L' }; iframe; ipureintro; rw [hmc]
  iframe
  iframe #
  ipureintro
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hL.1, hL.2.1, hL.2.2, rfl, rfl, rfl, rfl⟩

end core

/-! ## Generic atomic updates of the stores

Each builds the store's (crash-token) atomic update from `srvDurInv`: it opens the invariant (its
core without a later), hands the store's authority over, and at the commit (`f`'s new state) runs
the caller's step on the core, which must re-establish it with the other stores unchanged. -/

section stores

theorem crash_dur_storeN : (↑durN : CoPset) ⊆ ⊤ \ ↑storeN := by
  unfold durN raftN storeN; solve_ndisj

/-- (R2) A log-store write (`StoreLogs`, `StoreLog`, `StageCommitIndex`: `f` the write's effect). -/
theorem logWrite_au (f : LogAbs → LogAbs) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, durCore γ rc i X -∗ R -∗ |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur, durCore γ rc i X' ∗
        ⌜X'.A = f X.A ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗ |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗ (rc.ownL (f A) ={∅, ⊤ \ ↑storeN}=∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro HL
  imod Hmask
  imod Hf $$ %X Hc HR with ⟨%X', Hc', %hX', HΨ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  iexact HΨ

/-- (hraft_robust lo) With no discard pending, the store's lower bound is at most one above the durable
prefix: `lo ≤ latIdx + 1`, and the latest snapshot's index is durable (`latestDur`'s `durLb`), or, an
install pending, its index `x ≤ dur`. -/
theorem latestDur_lo (L : RLog) (lat : SnapLatest) (pend : Option (Nat × Nat × GoString)) (dp : Option DiscPend)
    (q : Qp) (d lo : Nat) (hll : lo ≤ latIdxD lat + 1)
    (hpd : ∀ x st id, pend = some (x, st, id) → (∃ ℓ, dp = some ⟨x, st, ℓ⟩) ∨ (prevMatch L x st ∧ x ≤ d)) :
    durView γ i q d ∗ latestDur γ rc i lat pend dp ⊢
      durView γ i q d ∗ latestDur γ rc i lat pend dp ∗ ⌜dp = none → lo ≤ d + 1⌝ := by
  iintro ⟨Hdv, Hld⟩
  rcases pend with _ | ⟨x, st, id⟩
  · rcases lat with _ | ⟨m, b⟩
    · iframe; ipureintro; intro _; simp only [latIdxD] at hll; omega
    · unfold latestDur
      icases Hld with ⟨Hok, (%Hn | ⟨%m', %b', %Hmb, (⟨#Hd, %Hdn⟩ | ⟨#Hsf, %Hdp, Ha⟩)⟩)⟩
      · cases Hn
      · simp only [Option.some.injEq, Prod.mk.injEq] at Hmb
        obtain ⟨rfl, rfl⟩ := Hmb
        ihave %hle := gprot.durView_lb γ i q d _ $$ [Hdv Hd]
        · iframe #; try iframe
        iframe
        isplitl []
        · iright; iexists m, b; isplitr; · ipureintro; rfl
          ileft; iframe #; ipureintro; exact Hdn
        ipureintro; intro _; simp only [latIdxD] at hll; omega
      · iframe
        isplitl [Ha]
        · iright; iexists m', b'; isplitr; · ipureintro; exact Hmb
          iright; iframe #; isplitr; · ipureintro; exact Hdp
          iexact Ha
        ipureintro; intro h; obtain ⟨ℓ, h'⟩ := Hdp; rw [h] at h'; cases h'
  · unfold latestDur
    icases Hld with ⟨Hok, ⟨%m, %b, %a, %Hm, Hsf, Ha⟩⟩
    iframe
    isplitl [Hsf Ha]
    · iexists m, b, a; iframe; ipureintro; exact Hm
    ipureintro
    intro h
    obtain ⟨hl, -, hi, -, -⟩ := Hm
    rcases hpd x st id rfl with ⟨ℓ, h'⟩ | ⟨-, hx⟩
    · rw [h] at h'; cases h'
    · subst hl; simp only [latIdxD] at hll; omega

/-- (hraft_robust lo) `logWrite_au`, the step also told that, with no discard pending, `lo ≤ dur + 1`. -/
theorem logWrite_au_lo (f : LogAbs → LogAbs) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, ⌜X.dp = none → X.lo ≤ X.s.dur.1 + 1⌝ -∗ durCore γ rc i X -∗ R -∗
        |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur, durCore γ rc i X' ∗
        ⌜X'.A = f X.A ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗ |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗ (rc.ownL (f A) ={∅, ⊤ \ ↑storeN}=∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro HL
  imod Hmask
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hrest⟩
  ihave ⟨Hdv, Hlat, %hlod⟩ := latestDur_lo γ rc i X.s.log X.lat X.pend X.dp (1 : Qp).half X.s.dur.1 X.lo
    Hp.2.2.2.2.2.1.2.2 Hp.2.2.2.2.2.1.2.1 $$ [Hdv Hlat]
  · iframe
  ihave Hc : durCore γ rc i X $$ [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hrest]
  · iunfold durCore; iframe; ipureintro; exact Hp
  imod Hf $$ %X %hlod Hc HR with ⟨%X', Hc', %hX', HΨ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  iexact HΨ

/-- (hraft_robust lo) `logDelete_au`, the step also told that, with no discard pending, `lo ≤ dur + 1`. -/
theorem logDelete_au_lo (mn mx : Nat) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ (X : SrvDur) (hi' : w64), ⌜X.dp = none → X.lo ≤ X.s.dur.1 + 1⌝ -∗ durCore γ rc i X -∗ R -∗
        |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur,
        durCore γ rc i X' ∗
        ⌜X'.A = X.A.delete mn mx hi' ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗ |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗
        (∀ hi' : w64, rc.ownL (A.delete mn mx hi') ={∅, ⊤ \ ↑storeN}=∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro %hi' HL
  imod Hmask
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hrest⟩
  ihave ⟨Hdv, Hlat, %hlod⟩ := latestDur_lo γ rc i X.s.log X.lat X.pend X.dp (1 : Qp).half X.s.dur.1 X.lo
    Hp.2.2.2.2.2.1.2.2 Hp.2.2.2.2.2.1.2.1 $$ [Hdv Hlat]
  · iframe
  ihave Hc : durCore γ rc i X $$ [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hrest]
  · iunfold durCore; iframe; ipureintro; exact Hp
  imod Hf $$ %X %hi' %hlod Hc HR with ⟨%X', Hc', %hX', HΨ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  iexact HΨ

/-- (#68 H2b, hook R9) `logWrite_au_lo` at a write's commit with the image hooks' tokens (`isLogStoreH`): the
store's evidence `ar` to the continuation, which gives back the client's `cl`. -/
theorem logWrite_auH (f : LogAbs → LogAbs) (op : WOp) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, ⌜X.dp = none → X.lo ≤ X.s.dur.1 + 1⌝ -∗ durCore γ rc i X -∗ R -∗ rc.hk.img.ar i op -∗
        |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur, durCore γ rc i X' ∗
        ⌜X'.A = f X.A ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗ rc.hk.img.cl i op ∗
        |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗
        (rc.ownL (f A) ∗ rc.hk.img.ar i op ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i op ∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro ⟨HL, Har⟩
  imod Hmask
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hrest⟩
  ihave ⟨Hdv, Hlat, %hlod⟩ := latestDur_lo γ rc i X.s.log X.lat X.pend X.dp (1 : Qp).half X.s.dur.1 X.lo
    Hp.2.2.2.2.2.1.2.2 Hp.2.2.2.2.2.1.2.1 $$ [Hdv Hlat]
  · iframe
  ihave Hc : durCore γ rc i X $$ [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hrest]
  · iunfold durCore; iframe; ipureintro; exact Hp
  imod Hf $$ %X %hlod Hc HR Har with ⟨%X', Hc', %hX', Hcl', HΨ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  imod HΨ
  imodintro
  iframe

/-- (#68 H2b, hook R9) `logDelete_au_lo` at a write's commit with the image hooks' tokens; the continuation
also gets (and gives back) the snapshot store's client view (a write under a snapshot, `ImgEv.wsnap`). -/
theorem logDelete_auH (mn mx : Nat) (op : WOp) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ (X : SrvDur) (hi' : w64), ⌜X.dp = none → X.lo ≤ X.s.dur.1 + 1⌝ -∗ durCore γ rc i X -∗ R -∗
        rc.hk.img.ar i op -∗ ▷ rc.ownSS X.lat -∗
        |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur,
        durCore γ rc i X' ∗ ▷ rc.ownSS X.lat ∗
        ⌜X'.A = X.A.delete mn mx hi' ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗
        rc.hk.img.cl i op ∗ |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗
        (∀ hi' : w64, rc.ownL (A.delete mn mx hi') ∗ rc.hk.img.ar i op ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i op ∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro %hi' ⟨HL, Har⟩
  imod Hmask
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hrest⟩
  ihave ⟨Hdv, Hlat, %hlod⟩ := latestDur_lo γ rc i X.s.log X.lat X.pend X.dp (1 : Qp).half X.s.dur.1 X.lo
    Hp.2.2.2.2.2.1.2.2 Hp.2.2.2.2.2.1.2.1 $$ [Hdv Hlat]
  · iframe
  ihave Hc : durCore γ rc i X $$ [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hrest]
  · iunfold durCore; iframe; ipureintro; exact Hp
  imod Hf $$ %X %hi' %hlod Hc HR Har [HSS] with ⟨%X', Hc', HSS, %hX', Hcl', HΨ⟩
  · inext; iexact HSS
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  imod HΨ
  imodintro
  iframe

/-- (R2) A log-store `DeleteRange(mn, mx)` (the store chooses the new `hi'`). -/
theorem logDelete_au (mn mx : Nat) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ (X : SrvDur) (hi' : w64), durCore γ rc i X -∗ R -∗ |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur,
        durCore γ rc i X' ∗
        ⌜X'.A = X.A.delete mn mx hi' ∧ X'.D = X.D ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗ |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗
        (∀ hi' : w64, rc.ownL (A.delete mn mx hi') ={∅, ⊤ \ ↑storeN}=∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro %hi' HL
  imod Hmask
  imod Hf $$ %X %hi' Hc HR with ⟨%X', Hc', %hX', HΨ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  iexact HΨ

/-- (R2) A log-store read (`GetLog`, `LastIndex`, `GetCommitIndex`): the caller's result over the
opened core (the store's state `X.A`, its coupling with `X.s`). -/
theorem logRead_au (R : IProp GF) (Ψ : LogAbs → IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, durCore γ rc i X -∗ R -∗ |={(⊤ \ ↑storeN) \ ↑durN}=> durCore γ rc i X ∗ |={⊤ \ ↑storeN}=> Ψ X.A) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗ (rc.ownL A ={∅, ⊤ \ ↑storeN}=∗ Ψ A) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  imod Hf $$ %X Hc HR with ⟨Hc, HΨ⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro HL
  imod Hmask
  imod Hcl $$ %X Hc [HL HS HSS Hlat] with -
  · iunfold durStores; inext; iframe
  iexact HΨ

/-- (#68 H2b) **A peek at the log store** (`isLogStoreH`'s `DeleteRange` lends it): from the raw invariant
alone (so also during the boot), its result discarded. -/
theorem logPeek_raw : srvDurInvRaw γ rc i ⊢ logPeek rc.ownL := by
  iintro #Hi
  iunfold logPeek
  iintro Hnc
  imod (durAcc γ rc i crash_dur_storeN) $$ Hi Hnc with ⟨Hnc, HX, Hcl⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  icases HX with ⟨%X, HX⟩
  iunfold durBody at HX
  icases HX with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, HL, Hrest⟩
  iexists X.A
  iframe HL
  iintro HL
  imod Hmask
  iapply Hcl
  inext
  iexists X
  iunfold durBody
  iframe

/-- (#68 H2b) `logPeek_raw` after the boot. -/
theorem logPeek_dur : srvDurInv γ rc i ⊢ logPeek rc.ownL := by
  iintro #Hd
  iunfold srvDurInv at Hd
  icases Hd with ⟨#Hi, -⟩
  iapply logPeek_raw γ rc i $$ Hi

/-- (R2) A stable-store write (`f` the write's effect). -/
theorem stableWrite_au (f : StableAbs → StableAbs) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, durCore γ rc i X -∗ R -∗ |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur, durCore γ rc i X' ∗
        ⌜X'.D = f X.D ∧ X'.A = X.A ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗ |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ D : StableAbs, rc.ownS D ∗ (rc.ownS (f D) ={∅, ⊤ \ ↑storeN}=∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.D
  iframe HS
  iintro HS
  imod Hmask
  imod Hf $$ %X Hc HR with ⟨%X', Hc', %hX', HΨ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  iexact HΨ

/-- (#68 H2b, hook R9) `stableWrite_au` at a write's commit with the image hooks' tokens (`isStableStoreH`). -/
theorem stableWrite_auH (f : StableAbs → StableAbs) (op : WOp) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, durCore γ rc i X -∗ R -∗ rc.hk.img.ar i op -∗
        |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur, durCore γ rc i X' ∗
        ⌜X'.D = f X.D ∧ X'.A = X.A ∧ X'.lat = X.lat ∧ X'.pend = X.pend ∧ X'.dp = X.dp⌝ ∗ rc.hk.img.cl i op ∗
        |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ D : StableAbs, rc.ownS D ∗
        (rc.ownS (f D) ∗ rc.hk.img.ar i op ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i op ∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.D
  iframe HS
  iintro ⟨HS, Har⟩
  imod Hmask
  imod Hf $$ %X Hc HR Har with ⟨%X', Hc', %hX', Hcl', HΨ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4, h5]; inext; iframe
  imod HΨ
  imodintro
  iframe

/-- (R2) A stable-store read. -/
theorem stableRead_au (R : IProp GF) (Ψ : StableAbs → IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, durCore γ rc i X -∗ R -∗ |={(⊤ \ ↑storeN) \ ↑durN}=> durCore γ rc i X ∗ |={⊤ \ ↑storeN}=> Ψ X.D) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ D : StableAbs, rc.ownS D ∗ (rc.ownS D ={∅, ⊤ \ ↑storeN}=∗ Ψ D) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  imod Hf $$ %X Hc HR with ⟨Hc, HΨ⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.D
  iframe HS
  iintro HS
  imod Hmask
  imod Hcl $$ %X Hc [HL HS HSS Hlat] with -
  · iunfold durStores; inext; iframe
  iexact HΨ

/-- (R2) A snapshot-store commit (a sink's `Close`: `f` the store's new latest); the caller's step
also gets `latestDur` (under its later: it mentions `snapP`) and re-establishes it. -/
theorem snapWrite_au (f : SnapLatest → SnapLatest) (R Ψ : IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, durCore γ rc i X -∗ ▷ latestDur γ rc i X.lat X.pend X.dp -∗ R -∗
        |={(⊤ \ ↑storeN) \ ↑durN}=> ∃ X' : SrvDur, durCore γ rc i X' ∗ ▷ latestDur γ rc i X'.lat X'.pend X'.dp ∗
          ⌜X'.lat = f X.lat ∧ X'.A = X.A ∧ X'.D = X.D ∧ X'.dp = X.dp⌝ ∗ |={⊤ \ ↑storeN}=> Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ old : SnapLatest, rc.ownSS old ∗ (rc.ownSS (f old) ={∅, ⊤ \ ↑storeN}=∗ Ψ) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.lat
  iframe HSS
  iintro HSS
  imod Hmask
  imod Hf $$ %X Hc [Hlat] HR with ⟨%X', Hc', Hlat, %hX', HΨ⟩
  · inext; iexact Hlat
  obtain ⟨h1, h2, h3, h4⟩ := hX'
  imod Hcl $$ %X' Hc' [HL HS HSS Hlat] with -
  · iunfold durStores; rw [h1, h2, h3, h4]; inext; iframe
  iexact HΨ

/-- (R2) A snapshot-store read (`List`, `Open`). -/
theorem snapRead_au (R : IProp GF) (Ψ : SnapLatest → IProp GF) :
    srvDurInv γ rc i -∗ R -∗
      (∀ X : SrvDur, durCore γ rc i X -∗ ▷ latestDur γ rc i X.lat X.pend X.dp -∗ R -∗
        |={(⊤ \ ↑storeN) \ ↑durN}=> durCore γ rc i X ∗ ▷ latestDur γ rc i X.lat X.pend X.dp ∗ |={⊤ \ ↑storeN}=> Ψ X.lat) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ old : SnapLatest, rc.ownSS old ∗ (rc.ownSS old ={∅, ⊤ \ ↑storeN}=∗ Ψ old) := by
  iintro #Hd HR Hf Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  imod Hf $$ %X Hc Hlat HR with ⟨Hc, Hlat, HΨ⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.lat
  iframe HSS
  iintro HSS
  imod Hmask
  imod Hcl $$ %X Hc [HL HS HSS Hlat] with -
  · iunfold durStores; inext; iframe
  iexact HΨ

/-- (R2) `StageCommitIndex(idx)` by the main goroutine (its view of the staged index updated; no
window: volatile). -/
theorem stageCommit_au (D : StableAbs) (g idx : w64) (Ψ : IProp GF) :
    srvDurInv γ rc i -∗ stVS rc D g -∗ (stVS rc D idx ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs, rc.ownL A ∗ (rc.ownL { A with staged := idx } ={∅, ⊤ \ ↑storeN}=∗ Ψ) := by
  iintro #Hd Hst Hk
  iapply (logWrite_au γ rc i (fun A => { A with staged := idx })
    iprop(stVS rc D g ∗ (stVS rc D idx ={⊤ \ ↑storeN}=∗ Ψ)) Ψ) $$ Hd [Hst Hk]
  · iframe
  iintro %X Hc ⟨Hst, Hk⟩
  ihave ⟨Hc, Hst, %Hag⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hD, hg⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla⟩
  unfold stVS
  imod (ghostVar_update_halves (X.D, idx) rc.dur.st _ _) $$ Hst0 Hst with ⟨Hst0, Hst⟩
  imodintro
  iexists { X with A := { X.A with staged := idx } }
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla]
  · iunfold durCore
    iframe
    ipureintro
    exact Hp
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hD]
  iapply Hk $$ Hst

end stores

/-! ### Windows: making and taking back `winRes` -/

theorem crash_gprot_store : (↑gprotN : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN := by
  unfold gprotN storeN durN raftN; solve_ndisj

theorem LogAbs.store_staged (A : LogAbs) (first : Nat) (es : RLog) :
    (A.store first es).staged = A.staged := rfl
theorem LogAbs.store_ci (A : LogAbs) (first : Nat) (es : RLog) :
    (A.store first es).ci = A.staged := rfl
theorem LogAbs.store_m (A : LogAbs) (first : Nat) (es : RLog) :
    (A.store first es).m = LogAbs.ins A.m first es := rfl
theorem LogAbs.delete_staged (A : LogAbs) (mn mx : Nat) (hi : w64) :
    (A.delete mn mx hi).staged = A.staged := rfl
theorem LogAbs.delete_ci (A : LogAbs) (mn mx : Nat) (hi : w64) :
    (A.delete mn mx hi).ci = A.ci := rfl
theorem LogAbs.delete_m (A : LogAbs) (mn mx : Nat) (hi : w64) :
    (A.delete mn mx hi).m = LogAbs.del A.m mn mx := rfl

/-- `LogAbs.ins` pointwise (as `InmemStore__StoreLogs`'s, which a defs module cannot import). -/
theorem crash_lookup_ins (m : GMap Nat Entry) (first : Nat) (es : RLog) (k : Nat) :
    (LogAbs.ins m first es).lookup k =
      if first ≤ k ∧ k < first + es.length then es[k - first]? else m.lookup k := by
  induction es generalizing m first with
  | nil => simp only [LogAbs.ins, List.length_nil]; rw [if_neg (by omega)]
  | cons e es ih =>
    simp only [LogAbs.ins]
    rw [ih]
    show _ = _
    by_cases h1 : first + 1 ≤ k ∧ k < first + 1 + es.length
    · rw [if_pos h1, if_pos (by simp; omega)]
      rw [show k - first = (k - (first + 1)) + 1 by omega, List.getElem?_cons_succ]
    · rw [if_neg h1]
      by_cases h2 : first = k
      · subst h2
        rw [if_pos (by simp), Nat.sub_self, List.getElem?_cons_zero]
        exact (GMap.lookup_insert m first e)
      · rw [GMap.lookup_insert_ne m e h2, if_neg (by simp; omega)]

/-- (R2) Appending `es` at the log's end keeps the store's coupling. -/
theorem logOk_store (fx : Bool) (A : LogAbs) (L es : RLog) (lo : Nat) (h : logOk fx A L lo)
    (hl : fx = true → lo ≤ L.length + 1) :
    logOk fx (A.store (L.length + 1) es) (L ++ es) lo := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold logOk
  rw [LogAbs.store_m]
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  rotate_left
  · intro hfx k e hk
    rw [crash_lookup_ins] at hk
    split at hk
    · have := hl hfx; omega
    · exact h3 hfx k e hk
  · intro k e hk
    rw [crash_lookup_ins] at hk
    split at hk
    · rename_i hr
      have hk' : k = L.length + 1 + (k - (L.length + 1)) := by omega
      rw [hk', gprot.ent_append_right]; exact hk
    · exact gprot.ent_prefix (List.prefix_append L es) (h1 k e hk)
  · intro k hlo hk
    rw [crash_lookup_ins]
    split
    · rename_i hr
      have hk' : k = L.length + 1 + (k - (L.length + 1)) := by omega
      conv => rhs; rw [hk']
      rw [gprot.ent_append_right]
    · rename_i hr
      simp only [List.length_append] at hk
      rw [gprot.ent_append_left L es k (by omega)]
      exact h2 k hlo (by omega)

/-- (R2) The follower's append matches the request (as `handlers/Base`'s `matched_store`, which a core
module cannot import). -/
theorem crash_matched_store (L : RLog) (prev pt : Nat) (ents : RLog) (j : Nat)
    (hp : prevMatch L prev pt) (hm : matchedUpTo L prev ents j) (hl : L.length = prev + j)
    (hj : j ≤ ents.length) :
    prevMatch (L ++ ents.drop j) prev pt ∧ matchedUpTo (L ++ ents.drop j) prev ents ents.length := by
  refine ⟨?_, ⟨Nat.le_refl _, fun j' hj' => ?_⟩⟩
  · rcases hp with hp | ⟨h1, h2⟩
    · left; exact hp
    · right; refine ⟨by simp; omega, ?_⟩; rw [termAt_append_left _ _ _ h1]; exact h2
  · by_cases hjj : j' < j
    · obtain ⟨h1, h2⟩ := hm.2 j' hjj
      refine ⟨by simp; omega, ?_⟩
      rw [termAt_append_left _ _ _ h1]; exact h2
    · refine ⟨by simp; omega, ?_⟩
      rw [termAt_append_right _ _ _ (by omega), termAt_drop _ _ _ (by omega)]
      congr 1; omega

/-- `LogAbs.del` pointwise. -/
theorem crash_lookup_del (m : GMap Nat Entry) (mn mx k : Nat) :
    (LogAbs.del m mn mx).lookup k = if mn ≤ k ∧ k ≤ mx then none else m.lookup k := by
  unfold LogAbs.del
  show (GMap.filter _ m) !! k = _
  rw [GMap.lookup_filter]
  by_cases hr : mn ≤ k ∧ k ≤ mx
  · rw [if_pos hr]; cases m !! k <;> simp [Option.filter, hr]
  · rw [if_neg hr]; cases hc : m !! k <;> simp [Option.filter, hr]

/-- (R2) Deleting the log's tail from `n + 1` keeps the store's coupling with the log's prefix. -/
theorem logOk_delete (fx : Bool) (A : LogAbs) (L : RLog) (lo n mx : Nat) (hi : w64) (h : logOk fx A L lo)
    (hmx : L.length ≤ mx) : logOk fx (A.delete (n + 1) mx hi) (L.take n) lo := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold logOk
  rw [LogAbs.delete_m]
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  rotate_left
  · intro hfx k e hk
    rw [crash_lookup_del] at hk
    split at hk
    · cases hk
    · exact h3 hfx k e hk
  · intro k e hk
    rw [crash_lookup_del] at hk
    split at hk
    · cases hk
    · rename_i hr
      have he := h1 k e hk
      have hkL := gprot.ent_le_length he
      rw [ent_take _ _ _ (by omega)]; exact he
  · intro k hlo hk
    rw [crash_lookup_del]
    have hkn : k ≤ n := by simp at hk; omega
    rw [if_neg (by omega), ent_take _ _ _ hkn]
    exact h2 k hlo (by simp at hk; omega)

/-- (R2) **A store of `es` at `first` keeps the coupling** with the log `L ++ X` when the stored entries
are the new log's and every index of the new log outside them is one of `L`'s. -/
theorem logOk_store_gen (fx : Bool) (A : LogAbs) (L X : RLog) (lo first : Nat) (es : RLog) (h : logOk fx A L lo)
    (hin : ∀ t, t < es.length → ent (L ++ X) (first + t) = es[t]?)
    (hout : ∀ x, lo ≤ x → x ≤ (L ++ X).length → ¬ (first ≤ x ∧ x < first + es.length) → x ≤ L.length)
    (hfirst : fx = true → es ≠ [] → lo ≤ first) :
    logOk fx (A.store first es) (L ++ X) lo := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold logOk
  rw [LogAbs.store_m]
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  rotate_left
  · intro hfx k e hk
    rw [crash_lookup_ins] at hk
    split at hk
    · rename_i hr
      have hne : es ≠ [] := by intro h; subst h; simp at hr; omega
      have := hfirst hfx hne; omega
    · exact h3 hfx k e hk
  · intro k e hk
    rw [crash_lookup_ins] at hk
    split at hk
    · rename_i hr
      have := hin (k - first) (by omega)
      rw [show first + (k - first) = k by omega] at this
      rw [this]; exact hk
    · exact gprot.ent_prefix (List.prefix_append L X) (h1 k e hk)
  · intro k hlo hk
    rw [crash_lookup_ins]
    split
    · rename_i hr
      have := hin (k - first) (by omega)
      rw [show first + (k - first) = k by omega] at this
      rw [this]
    · rename_i hr
      have hkL := hout k hlo hk hr
      rw [gprot.ent_append_left L X k hkL]
      exact h2 k hlo hkL

/-- (R2) The follower's (re-)store of `ents.drop k` at `prev + k + 1` with the log becoming
`L ++ ents.drop j` (`k ≤ j`, the entries `k..j-1` already the log's). -/
theorem logOk_fstore (fx : Bool) (A : LogAbs) (L ents : RLog) (lo prev j k : Nat) (h : logOk fx A L lo)
    (hkj : k ≤ j) (hov : ∀ m, k ≤ m → m < j → ent L (prev + m + 1) = ents[m]?)
    (hl : (j < ents.length ∧ L.length = prev + j) ∨ (j = ents.length ∧ prev + j ≤ L.length))
    (hfirst : fx = true → ents.drop k ≠ [] → lo ≤ prev + k + 1) :
    logOk fx (A.store (prev + k + 1) (ents.drop k)) (L ++ ents.drop j) lo := by
  apply logOk_store_gen fx A L (ents.drop j) lo (prev + k + 1) (ents.drop k) h
  · intro t ht
    simp only [List.length_drop] at ht
    rw [List.getElem?_drop]
    by_cases hm : k + t < j
    · rw [gprot.ent_append_left L _ _ (by omega), show prev + k + 1 + t = prev + (k + t) + 1 by omega]
      exact hov (k + t) (by omega) hm
    · rcases hl with ⟨hj, hlen⟩ | ⟨hj, hlen⟩
      · rw [show prev + k + 1 + t = L.length + 1 + (k + t - j) by omega, gprot.ent_append_right,
          List.getElem?_drop]
        congr 1; omega
      · omega
  · intro x hlo hx hr
    simp only [List.length_append, List.length_drop] at hx hr
    rcases hl with ⟨hj, hlen⟩ | ⟨hj, hlen⟩ <;> omega
  · exact hfirst

/-- (helper fy) A non-discard window's half of the record is its two quarters (`pwW`). -/
theorem pwWin_nd (p : Pend) (hp0 : pendDp p = none) :
    pwWin rc i p ⊣⊢ pwW rc.hk i rc.dur.pw (some p) := by
  cases p <;> simp only [pendDp, reduceCtorEq] at hp0 <;> simp only [pwWin] <;>
    exact ⟨by iintro H; iexact H, by iintro H; iexact H⟩

/-- (helper fy) A half of the record at `some p` makes a non-discard window's. -/
theorem pwWin_mk (p : Pend) (hp0 : pendDp p = none) :
    ghostVar rc.dur.pw (1 : Qp).half (some p) ⊢ pwWin rc i p :=
  (pwW_of rc.hk i rc.dur.pw (some p)).trans (pwWin_nd rc i p hp0).2

/-- (helper fy) A window's half of the record agrees with the lender's. -/
theorem pwWin_agree (p p' : Pend) :
    pwWin rc i p' ∗ ghostVar rc.dur.pw (1 : Qp).half (some p) ⊢
      ⌜p' = p⌝ ∗ pwWin rc i p' ∗ ghostVar rc.dur.pw (1 : Qp).half (some p) := by
  cases p' <;> simp only [pwWin]
  case discard d =>
    iintro ⟨H1, H⟩
    icombine H1 H gives %h
    have e := h.2
    simp only [Option.some.injEq] at e
    iframe; ipureintro; exact e
  all_goals
    iintro H
    ihave ⟨%e, H⟩ := pwW_agree rc.hk i rc.dur.pw _ (some p) (1 : Qp).half $$ H
    simp only [Option.some.injEq] at e
    iframe; ipureintro; exact e

/-- (R2) **Lending a window**: the pending-write record set to `p` (half lent), a quarter of each
view lent. -/
theorem winRes_make (s : SState) (p : Pend) (D : StableAbs) (g : w64) (st : w32)
    (h : pendPre γ i s p ∧ winPure s D g p) (hp0 : pendDp p = none)
    (hrole : winRoleOk s p st) :
    ghostVar rc.dur.pw 1 (none : Option Pend) ∗ srvV rc s ∗ stVS rc D g ∗ pendHyps γ i s p ∗
      pendAnn rc.hk i s p ∗ ghostVar rc.dur.role (1 : Qp).half st ∗ winElect γ rc i s p ∗
      winFlight rc.hk i s p ⊢
      |==> (winRes γ rc i s p ∗ ghostVar rc.dur.pw (1 : Qp).half (some p) ∗ srvVq rc s ∗
        stVq rc D g ∗ roleW rc st) := by
  iintro ⟨Hpw, Hv, Hst, Hh, Ha, Hro, Hwe, Hfl⟩
  ihave Hpw := ghostVar_update (some p) rc.dur.pw (none : Option Pend) $$ Hpw
  imod Hpw
  ihave ⟨Hpw1, Hpw2⟩ := (ghostVar_split_half rc.dur.pw 1 (some p)).1 $$ Hpw
  ihave Hpw2 := pwWin_mk rc i p hp0 $$ Hpw2
  unfold srvV stVS
  ihave ⟨Hv1, Hv2⟩ := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).1 $$ Hv
  ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half rc.dur.st (1 : Qp).half _).1 $$ Hst
  ihave ⟨Hro1, Hro2⟩ := (ghostVar_split_half rc.dur.role (1 : Qp).half st).1 $$ Hro
  imodintro
  unfold winRes srvVq srvVPq stVq winRole roleW
  rw [hp0]
  iframe Hpw2 Hv2 Hs2 Hro2 Hwe Hfl
  iframe
  isplitr
  · ipureintro; exact h.2
  first
  | (ipureintro; exact h.1)
  | (isplitr
     · ipureintro; exact h.1
     ileft; iexists st; iframe Hro1; ipureintro; exact hrole)

/-- (R2) **A window given back**: its state and step are the lender's (the kept halves agree), and
the lender's views and record are whole again. (#68 H2b, helper ht: P5-G7) Of the window as a store gives it back
(`winResB`); `winRes_back` of the window as lent. -/
theorem winResB_back (s s' : SState) (p p' : Pend) (D : StableAbs) (g : w64) (st : w32) (hp0 : pendDp p = none) :
    winResB γ rc i s' p' ∗ ghostVar rc.dur.pw (1 : Qp).half (some p) ∗ srvVq rc s ∗ stVq rc D g ∗ roleW rc st ⊢
      ⌜s' = s ∧ p' = p⌝ ∗ (ghostVar rc.dur.pw (1 : Qp).half (some p) ∗ pwW rc.hk i rc.dur.pw (some p)) ∗ srvV rc s ∗ stVS rc D g ∗
        pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p ∧ winPure s D g p⌝ ∗
        ghostVar rc.dur.role (1 : Qp).half st ∗ winFlight rc.hk i s p := by
  iintro ⟨HW, Hpw, Hq, Hsq, Hro⟩
  unfold winResB srvVq srvVPq stVq winRole roleW
  icases HW with ⟨Hpw', Hq', ⟨%D', %g', Hs', %hw⟩, Hh, Ha, %hp, Hro', Hfl⟩
  ihave ⟨%e1, Hpw', Hpw⟩ := pwWin_agree rc i p p' $$ [Hpw' Hpw]
  · iframe
  icombine Hq' Hq gives %h2
  icombine Hs' Hsq gives %h3
  have e2 := h2.2
  have e3 := h3.2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2 e3
  obtain ⟨rfl, -, -⟩ := e2
  subst e1
  obtain ⟨rfl, rfl⟩ := e3
  ihave Hpw' := (pwWin_nd rc i p' hp0).1 $$ Hpw'
  rw [hp0]
  unfold srvV stVS
  ihave Hv := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).2 $$ [Hq' Hq]
  · iframe
  ihave Hst := (ghostVar_split_half rc.dur.st (1 : Qp).half _).2 $$ [Hs' Hsq]
  · iframe
  icases Hro' with (⟨%st', Hro', -⟩ | %hd)
  rotate_left
  · obtain ⟨d, hd⟩ := hd; subst hd; simp [pendDp] at hp0
  icombine Hro' Hro gives %h4
  have e4 := h4.2
  subst e4
  ihave Hro := (ghostVar_split_half rc.dur.role (1 : Qp).half _).2 $$ [Hro' Hro]
  · iframe
  iframe
  ipureintro
  exact ⟨⟨rfl, rfl⟩, hp, hw⟩

theorem winRes_back (s s' : SState) (p p' : Pend) (D : StableAbs) (g : w64) (st : w32) (hp0 : pendDp p = none) :
    winRes γ rc i s' p' ∗ ghostVar rc.dur.pw (1 : Qp).half (some p) ∗ srvVq rc s ∗ stVq rc D g ∗ roleW rc st ⊢
      ⌜s' = s ∧ p' = p⌝ ∗ (ghostVar rc.dur.pw (1 : Qp).half (some p) ∗ pwW rc.hk i rc.dur.pw (some p)) ∗ srvV rc s ∗ stVS rc D g ∗
        pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p ∧ winPure s D g p⌝ ∗
        ghostVar rc.dur.role (1 : Qp).half st ∗ winFlight rc.hk i s p := by
  iintro ⟨HW, H⟩
  ihave HW := winRes_winResB γ rc i s' p' $$ HW
  iapply winResB_back γ rc i s s' p p' D g st hp0
  iframe

/-- (R2) `winRes_make` from a pending-phase view (the install's discard: `srvVP s none (some d)`). -/
theorem winRes_makeP (s : SState) (p : Pend) (D : StableAbs) (g : w64)
    (h : pendPre γ i s p ∧ winPure s D g p) (hd : ∃ d, p = .discard d) :
    ghostVar rc.dur.pw 1 (none : Option Pend) ∗ srvVP rc s none (pendDp p) ∗ stVS rc D g ∗ pendHyps γ i s p ∗
      pendAnn rc.hk i s p ⊢
      |==> (winRes γ rc i s p ∗ ghostVar rc.dur.pw (1 : Qp).half (some p) ∗ srvVPq rc s none (pendDp p) ∗
        stVq rc D g) := by
  obtain ⟨d, rfl⟩ := hd
  iintro ⟨Hpw, Hv, Hst, Hh, Ha⟩
  ihave Hpw := ghostVar_update (some (Pend.discard d)) rc.dur.pw (none : Option Pend) $$ Hpw
  imod Hpw
  ihave ⟨Hpw1, Hpw2⟩ := (ghostVar_split_half rc.dur.pw 1 (some (Pend.discard d))).1 $$ Hpw
  unfold srvVP stVS
  ihave ⟨Hv1, Hv2⟩ := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).1 $$ Hv
  ihave ⟨Hs1, Hs2⟩ := (ghostVar_split_half rc.dur.st (1 : Qp).half _).1 $$ Hst
  imodintro
  unfold winRes srvVPq stVq winRole
  simp only [pwWin]
  iframe Hpw2 Hv2 Hs2
  iframe
  isplitr
  · ipureintro; exact h.2
  isplitr
  · ipureintro; exact h.1
  isplitr
  · iright; ipureintro; exact ⟨d, rfl⟩
  unfold winElect winFlight
  isplitr
  · itrivial
  · itrivial

theorem winRes_backP (s s' : SState) (p p' : Pend) (D : StableAbs) (g : w64) (hd : ∃ d, p = .discard d) :
    winRes γ rc i s' p' ∗ ghostVar rc.dur.pw (1 : Qp).half (some p) ∗ srvVPq rc s none (pendDp p) ∗
      stVq rc D g ⊢
      ⌜s' = s ∧ p' = p⌝ ∗ ghostVar rc.dur.pw 1 (some p) ∗ srvVP rc s none (pendDp p) ∗ stVS rc D g ∗
        pendHyps γ i s p ∗ pendAnn rc.hk i s p ∗ ⌜pendPre γ i s p ∧ winPure s D g p⌝ := by
  iintro ⟨HW, Hpw, Hq, Hsq⟩
  unfold winRes srvVPq stVq
  icases HW with ⟨Hpw', Hq', ⟨%D', %g', Hs', %hw⟩, Hh, Ha, %hp, -⟩
  ihave ⟨%e1, Hpw', Hpw⟩ := pwWin_agree rc i p p' $$ [Hpw' Hpw]
  · iframe
  icombine Hs' Hsq gives %h3
  have e3 := h3.2
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  subst e1
  obtain ⟨d, rfl⟩ := hd
  simp only [pwWin]
  obtain ⟨rfl, rfl⟩ := e3
  icombine Hq' Hq gives %h2
  have e2 := h2.2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, -, -⟩ := e2
  ihave Hpw := (ghostVar_split_half rc.dur.pw 1 _).2 $$ [Hpw' Hpw]
  · iframe
  unfold srvVP stVS
  ihave Hv := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).2 $$ [Hq' Hq]
  · iframe
  ihave Hst := (ghostVar_split_half rc.dur.st (1 : Qp).half _).2 $$ [Hs' Hsq]
  · iframe
  iframe
  ipureintro
  exact ⟨by first | trivial | exact ⟨rfl, rfl⟩, hp, hw⟩

/-! ## The durable writes that fire a step (R1 §2.2)

Each gives both arguments of the store's write contract: the window (`logWin`/`stWin` of the write,
made of a quarter of the caller's views and the law's premises: `winRes`) and the atomic update,
which keeps the views' other quarters and, at the commit, fires the step and hands the stepped
views to the caller's continuation. -/

section commits

/-- (R2) **The leader's appends** (no-ops, barriers, commands) at `StoreLogs`' commit
(`leaderAppendCmd_upd`), at `first = |s.log| + 1`, the staged index durable. -/
theorem storeLogs_app_win {st : w32} (s : SState) (es : RLog) (D : StableAbs) (g : w64)
    (hpre : pendPre γ i s (.app es)) (hg : uint.nat g ≤ s.dur.1) (hlen : es.length ≤ 65) (hst : st = stLeader)
    (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc D g -∗ pendHyps γ i s (.app es) -∗
      ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.elect.pvSt i none -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.elect.pvSt i none -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s with log := s.log ++ es } -∗ stVS rc D g -∗
        ([∗list] k ↦ e ∈ es, llogIdx γ s.term (s.log.length + 1 + k) e) ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (logWin γ rc i (.store (s.log.length + 1) es) ∗
      (logWin γ rc i (.store (s.log.length + 1) es) -∗ |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs,
        rc.ownL A ∗ (rc.ownL (A.store (s.log.length + 1) es) ∗ rc.hk.img.ar i (.store (s.log.length + 1) es)
          ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.store (s.log.length + 1) es) ∗ Ψ))) := by
  iintro #HI #Hd Hpw Hv Hst Hh Hro Hpv Hk
  ihave #Ha := pendAnn_true rc.hk i s (.app es) ⟨by simp, by simp⟩
  ihave We := winElect_other γ rc i s (.app es) (by simp)
  ihave Wf := winFlight_true rc.hk i s (.app es) ⟨by simp, by simp⟩
  imod (winRes_make γ rc i s (.app es) D g st ⟨hpre, hg, hlen⟩ rfl hst) $$ [Hpw Hv Hst Hh Ha Hro We Wf] with ⟨HW, Hpw, Hq, Hsq, Hrq⟩
  · iframe; iframe #
  imodintro
  isplitl [HW]
  · iunfold logWin; ileft; iexists s, (Pend.app es); isplitl []; · ipureintro; rfl
    isplitl []; · simp only [discLo]; ipureintro; trivial
    iexact HW
  iintro HW
  iunfold logWin at HW
  icases HW with (⟨%s', %p', %hok, -, HW⟩ | ⟨%mn, %mx, %hop, -⟩)
  rotate_left
  · cases hop
  ihave ⟨%heq, Hpw, Hv, Hst, Hh, -, -, Hro, -⟩ := winRes_back γ rc i s s' (.app es) p' D g st rfl $$ [HW Hpw Hq Hsq Hrq]
  · iframe
  ihave Hk := Hk $$ Hro
  obtain ⟨rfl, rfl⟩ := heq
  iapply (logWrite_auH γ rc i (fun A => A.store (s'.log.length + 1) es) (.store (s'.log.length + 1) es)
    iprop(srvV rc s' ∗ stVS rc D g ∗ pendHyps γ i s' (.app es) ∗ (ghostVar rc.dur.pw (1 : Qp).half (some (Pend.app es)) ∗ pwW rc.hk i rc.dur.pw (some (Pend.app es))) ∗ rc.hk.elect.pvSt i none ∗
      (rc.hk.elect.pvSt i none -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s' with log := s'.log ++ es } -∗ stVS rc D g -∗
        ([∗list] k ↦ e ∈ es, llogIdx γ s'.term (s'.log.length + 1 + k) e) ={⊤ \ ↑storeN}=∗ Ψ)) Ψ) $$ Hd [Hv Hst Hh Hpw Hpv Hk]
  · iframe
  iintro %X %hlod Hc ⟨Hv, Hst, Hh, Hpw, Hpv, Hk⟩ Har
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s' $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Hst, %Hag2⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  obtain ⟨hD, hstg⟩ := Hag2
  imod (durCore_facts γ rc i crash_gprot_store X) $$ [HI Hc] with ⟨Hc, %hf⟩
  · iframe #; try iframe
  have hlL : rc.fx = true → X.lo ≤ s'.log.length + 1 := fun _ => by
    have h1 := hlod hdp; have h2 := hf.1; rw [hs] at h1 h2; omega
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  have hub : m.ub = s'.term := hm.1.trans (termDurOk_none _ _ htd)
  iunfold pendHyps at Hh
  icases Hh with ⟨#Hl, Hr, Hops⟩
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  ihave #Ht := srvDurInv_tie γ rc i $$ Hd
  imod (img_openL γ rc i (.store (s'.log.length + 1) es) (some (Pend.app es)) (img_masks rc.hk.img) (rc.hk.elect.pvSt i none) rfl) $$ [HL Har Ht Hpw Hpv] with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe
  imod (gprot.imgQ_peek γ _ (img_masks rc.hk.img).2 i s' m) $$ [HI Ho Hq] with ⟨Ho, Hq, %hpk⟩
  · iframe #; try iframe
  imod (gprot.leaderAppendCmd_upd γ _ (img_masks rc.hk.img).2 i s' es hpre m mc) $$ [HI Ho Hlc Hl Hr Hops Hq Hqc]
    with ⟨Ho, Hlc, #Hidx, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  have hst : ImgStep (.w (.store (s'.log.length + 1) es)) mc (m.app s'.term es) := by
    rw [hmc]; exact imgStep_app m s'.term es s'.log hpk.1 hub
  imod Hicl $$ %(m.app s'.term es) %hst Hqc with ⟨Hcl, Hpw, Hpv⟩
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.app es)) $$ Hpw
  imod Hpw
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists (m.app s'.term es); iframe; ipureintro; exact hm
  unfold srvV
  imod (ghostVar_update_halves ({ s' with log := s'.log ++ es }, (none : Option TermPend), (none : Option DiscPend))
    rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  imodintro
  iexists ({ X with s := { s' with log := s'.log ++ es }, A := X.A.store (s'.log.length + 1) es, tp := none })
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
  · iunfold durCore
    dsimp only
    try rw [hdp]
    rw [LogAbs.store_staged, LogAbs.store_ci]
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨logOk_store _ _ _ _ _ hlo hlL, hlc, hvm, htd, ?_⟩
    exact ⟨by rw [hstg]; exact hg, q2_step _ _ _ _ _ _ _ _ (Nat.le_refl _) (fun x st _ h => prevMatch_append _ _ _ _ h) hci.2.1, hci.2.2.1, (by simp), (by simp)⟩
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
  isplitl [Hcl]; · iexact Hcl
  ihave HΨ := Hk $$ Hpv Hpw Hv Hst Hidx
  iexact HΨ

/-- (R2) **The leader's configuration entry** at `StoreLogs`' commit (`leaderAppendCfg_upd`). -/
theorem storeLogs_cfg_win {st : w32} (s : SState) (e : Entry) (k p : Nat) (D : StableAbs) (g : w64)
    (hpre : pendPre γ i s (.cfg e k p)) (hg : uint.nat g ≤ s.dur.1) (hst : st = stLeader) (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc D g -∗ pendHyps γ i s (.cfg e k p) -∗
      ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.elect.pvSt i none -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.elect.pvSt i none -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s with log := s.log ++ [e] } -∗ stVS rc D g -∗
        ccfgOwn γ i s.term (lastCfgIdx s.log) -∗
        llogIdx γ s.term (s.log.length + 1) e ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (logWin γ rc i (.store (s.log.length + 1) [e]) ∗
      (logWin γ rc i (.store (s.log.length + 1) [e]) -∗ |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs,
        rc.ownL A ∗ (rc.ownL (A.store (s.log.length + 1) [e]) ∗ rc.hk.img.ar i (.store (s.log.length + 1) [e])
          ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.store (s.log.length + 1) [e]) ∗ Ψ))) := by
  iintro #HI #Hd Hpw Hv Hst Hh Hro Hpv Hk
  ihave #Ha := pendAnn_true rc.hk i s (.cfg e k p) ⟨by simp, by simp⟩
  ihave We := winElect_other γ rc i s (.cfg e k p) (by simp)
  ihave Wf := winFlight_true rc.hk i s (.cfg e k p) ⟨by simp, by simp⟩
  imod (winRes_make γ rc i s (.cfg e k p) D g st ⟨hpre, hg⟩ rfl hst) $$ [Hpw Hv Hst Hh Ha Hro We Wf] with ⟨HW, Hpw, Hq, Hsq, Hrq⟩
  · iframe; iframe #
  imodintro
  isplitl [HW]
  · iunfold logWin; ileft; iexists s, (Pend.cfg e k p); isplitl []; · ipureintro; rfl
    isplitl []; · simp only [discLo]; ipureintro; trivial
    iexact HW
  iintro HW
  iunfold logWin at HW
  icases HW with (⟨%s', %p', %hok, -, HW⟩ | ⟨%mn, %mx, %hop, -⟩)
  rotate_left
  · cases hop
  ihave ⟨%heq, Hpw, Hv, Hst, Hh, -, -, Hro, -⟩ := winRes_back γ rc i s s' (.cfg e k p) p' D g st rfl $$ [HW Hpw Hq Hsq Hrq]
  · iframe
  ihave Hk := Hk $$ Hro
  obtain ⟨rfl, rfl⟩ := heq
  iapply (logWrite_auH γ rc i (fun A => A.store (s'.log.length + 1) [e]) (.store (s'.log.length + 1) [e])
    iprop(srvV rc s' ∗ stVS rc D g ∗ pendHyps γ i s' (.cfg e k p) ∗ (ghostVar rc.dur.pw (1 : Qp).half (some (Pend.cfg e k p)) ∗ pwW rc.hk i rc.dur.pw (some (Pend.cfg e k p))) ∗ rc.hk.elect.pvSt i none ∗
      (rc.hk.elect.pvSt i none -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s' with log := s'.log ++ [e] } -∗ stVS rc D g -∗
        ccfgOwn γ i s'.term (lastCfgIdx s'.log) -∗
        llogIdx γ s'.term (s'.log.length + 1) e ={⊤ \ ↑storeN}=∗ Ψ)) Ψ) $$ Hd [Hv Hst Hh Hpw Hpv Hk]
  · iframe
  iintro %X %hlod Hc ⟨Hv, Hst, Hh, Hpw, Hpv, Hk⟩ Har
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s' $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Hst, %Hag2⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  obtain ⟨hD, hstg⟩ := Hag2
  imod (durCore_facts γ rc i crash_gprot_store X) $$ [HI Hc] with ⟨Hc, %hf⟩
  · iframe #; try iframe
  have hlL : rc.fx = true → X.lo ≤ s'.log.length + 1 := fun _ => by
    have h1 := hlod hdp; have h2 := hf.1; rw [hs] at h1 h2; omega
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  have hub : m.ub = s'.term := hm.1.trans (termDurOk_none _ _ htd)
  iunfold pendHyps at Hh
  icases Hh with ⟨#Hl, Hcf, #Hci, Hr⟩
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  ihave #Ht := srvDurInv_tie γ rc i $$ Hd
  imod (img_openL γ rc i (.store (s'.log.length + 1) [e]) (some (Pend.cfg e k p)) (img_masks rc.hk.img) (rc.hk.elect.pvSt i none) rfl) $$ [HL Har Ht Hpw Hpv] with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe
  imod (gprot.imgQ_peek γ _ (img_masks rc.hk.img).2 i s' m) $$ [HI Ho Hq] with ⟨Ho, Hq, %hpk⟩
  · iframe #; try iframe
  imod (gprot.leaderAppendCfg_upd γ _ (img_masks rc.hk.img).2 i s' e k p hpre m mc) $$ [HI Ho Hlc Hl Hcf Hci Hr Hq Hqc]
    with ⟨Ho, Hlc, Hcf, #Hidx, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  have hst : ImgStep (.w (.store (s'.log.length + 1) [e])) mc (m.app s'.term [e]) := by
    rw [hmc]; exact imgStep_app m s'.term [e] s'.log hpk.1 hub
  imod Hicl $$ %(m.app s'.term [e]) %hst Hqc with ⟨Hcl, Hpw, Hpv⟩
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.cfg e k p)) $$ Hpw
  imod Hpw
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists (m.app s'.term [e]); iframe; ipureintro; exact hm
  unfold srvV
  imod (ghostVar_update_halves ({ s' with log := s'.log ++ [e] }, (none : Option TermPend), (none : Option DiscPend))
    rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  imodintro
  iexists ({ X with s := { s' with log := s'.log ++ [e] }, A := X.A.store (s'.log.length + 1) [e], tp := none })
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
  · iunfold durCore
    dsimp only
    try rw [hdp]
    rw [LogAbs.store_staged, LogAbs.store_ci]
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨logOk_store _ _ _ _ _ hlo hlL, hlc, hvm, htd, ?_⟩
    exact ⟨by rw [hstg]; exact hg, q2_step _ _ _ _ _ _ _ _ (Nat.le_refl _) (fun x st _ h => prevMatch_append _ _ _ _ h) hci.2.1, hci.2.2.1, (by simp), (by simp)⟩
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
  isplitl [Hcl]; · iexact Hcl
  ihave HΨ := Hk $$ Hpv Hpw Hv Hst Hcf Hidx
  iexact HΨ

/-- (R2) **The follower's append** at `StoreLogs`' commit (`followerStore_upd`), then, with
`lc = some v`, the commit learnt with it (`learnCommitFollower` of `min lci v`, so that the written
staged index `g ≤ min lci v` is durable). -/
theorem storeLogs_fstore_win_k {st : w32} (s : SState) (prev pt : Nat) (ents : RLog) (lci j k : Nat)
    (lc : Option Nat) (snd : SID) (D : StableAbs) (g : w64)
    (hpre : pendPre γ i s (.fstore prev pt ents lci j lc snd))
    (hk : k = j) (hjl : j < ents.length)
    (hg : (lc = none → uint.nat g ≤ s.dur.1) ∧ (∀ v, lc = some v → uint.nat g ≤ Min.min lci v))
    (hst : st ≠ stLeader) (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc D g -∗
      pendHyps γ i s (.fstore prev pt ents lci j lc snd) -∗
      ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.net.flight i (.ae snd s.term prev pt ents lci) -∗
      rc.hk.elect.pvSt i none -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.net.flight i (.ae snd s.term prev pt ents lci) -∗
        rc.hk.elect.pvSt i none -∗ ∀ d : Nat × Nat, ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s with log := s.log ++ ents.drop j, dur := d } -∗ stVS rc D g -∗
        ⌜s.dur.1 ≤ d.1 ∧ uint.nat g ≤ d.1 ∧
          (∀ v, lc = some v → d.1 = Max.max s.dur.1 (Min.min lci v)) ∧ (lc = none → d = s.dur)⌝ -∗
        (∀ v, ⌜lc = some v⌝ -∗ durLb γ i (Min.min lci v)) ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (logWin γ rc i (.store (prev + k + 1) (ents.drop k)) ∗
      (logWin γ rc i (.store (prev + k + 1) (ents.drop k)) -∗ |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs,
        rc.ownL A ∗ (rc.ownL (A.store (prev + k + 1) (ents.drop k)) ∗ rc.hk.img.ar i (.store (prev + k + 1) (ents.drop k))
          ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.store (prev + k + 1) (ents.drop k)) ∗ Ψ))) := by
  iintro #HI #Hd Hpw Hv Hst Hh Hro Hfl Hpv Hk
  ihave #Ha := pendAnn_true rc.hk i s (.fstore prev pt ents lci j lc snd) ⟨by simp, by simp⟩
  ihave We := winElect_other γ rc i s (.fstore prev pt ents lci j lc snd) (by simp)
  ihave Hfl : winFlight rc.hk i s (.fstore prev pt ents lci j lc snd) $$ [Hfl Hpv]
  · dsimp only [winFlight]; iframe
  imod (winRes_make γ rc i s (.fstore prev pt ents lci j lc snd) D g st ⟨hpre, hg⟩ rfl hst) $$ [Hpw Hv Hst Hh Ha Hro We Hfl] with ⟨HW, Hpw, Hq, Hsq, Hrq⟩
  · iframe; iframe #
  imodintro
  isplitl [HW]
  · iunfold logWin; ileft; iexists s, (Pend.fstore prev pt ents lci j lc snd); isplitl []; · ipureintro; rw [hk]; rfl
    isplitl []; · simp only [discLo]; ipureintro; trivial
    iexact HW
  iintro HW
  iunfold logWin at HW
  icases HW with (⟨%s', %p', %hok, -, HW⟩ | ⟨%mn, %mx, %hop, -⟩)
  rotate_left
  · cases hop
  ihave ⟨%heq, Hpw, Hv, Hst, Hh, -, -, Hro, Hfl⟩ := winRes_back γ rc i s s' (.fstore prev pt ents lci j lc snd) p' D g st rfl $$ [HW Hpw Hq Hsq Hrq]
  · iframe
  obtain ⟨rfl, rfl⟩ := heq
  ihave ⟨Hfl, Hpv⟩ : rc.hk.net.flight i (.ae snd s'.term prev pt ents lci) ∗ rc.hk.elect.pvSt i none $$ [Hfl]
  · dsimp only [winFlight]; iexact Hfl
  ihave Hk := Hk $$ Hro Hfl
  iapply (logWrite_auH γ rc i (fun A => A.store (prev + k + 1) (ents.drop k)) (.store (prev + k + 1) (ents.drop k))
    iprop(srvV rc s' ∗ stVS rc D g ∗ pendHyps γ i s' (.fstore prev pt ents lci j lc snd) ∗ (ghostVar rc.dur.pw (1 : Qp).half (some (Pend.fstore prev pt ents lci j lc snd)) ∗ pwW rc.hk i rc.dur.pw (some (Pend.fstore prev pt ents lci j lc snd))) ∗ rc.hk.elect.pvSt i none ∗
      (rc.hk.elect.pvSt i none -∗ ∀ d : Nat × Nat, ghostVar rc.dur.pw 1 (none : Option Pend) -∗
        srvV rc { s' with log := s'.log ++ ents.drop j, dur := d } -∗ stVS rc D g -∗
        ⌜s'.dur.1 ≤ d.1 ∧ uint.nat g ≤ d.1 ∧
          (∀ v, lc = some v → d.1 = Max.max s'.dur.1 (Min.min lci v)) ∧ (lc = none → d = s'.dur)⌝ -∗
        (∀ v, ⌜lc = some v⌝ -∗ durLb γ i (Min.min lci v)) ={⊤ \ ↑storeN}=∗ Ψ)) Ψ) $$ Hd [Hv Hst Hh Hpw Hpv Hk]
  · iframe
  iintro %X %hlod Hc ⟨Hv, Hst, Hh, Hpw, Hpv, Hk⟩ Har
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s' $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Hst, %Hag2⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  obtain ⟨hD, hstg⟩ := Hag2
  imod (durCore_facts γ rc i crash_gprot_store X) $$ [HI Hc] with ⟨Hc, %hf⟩
  · iframe #; try iframe
  have hlL : rc.fx = true → X.lo ≤ s'.log.length + 1 := fun _ => by
    have h1 := hlod hdp; have h2 := hf.1; rw [hs] at h1 h2; omega
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  iunfold pendHyps at Hh
  icases Hh with #Hae
  obtain ⟨hpm, hmu, hcase, hlcv⟩ := hpre
  have hlog : logOk rc.fx (X.A.store (prev + k + 1) (ents.drop k)) (s'.log ++ ents.drop j) X.lo :=
    logOk_fstore _ X.A s'.log ents X.lo prev j k hlo (by omega) (fun m h1 h2 => by omega) hcase
      (fun hfx hne => by
        rcases hcase with ⟨_, hlen⟩ | ⟨hj, _⟩
        · have := hlL hfx; omega
        · subst hk; subst hj; simp at hne)
  have hpmm : prevMatch (s'.log ++ ents.drop j) prev pt ∧
      matchedUpTo (s'.log ++ ents.drop j) prev ents ents.length := by
    rcases hcase with ⟨hjl, hlen⟩ | ⟨hj, hlen⟩
    · exact crash_matched_store s'.log prev pt ents j hpm hmu hlen (by omega)
    · subst hj; rw [List.drop_length, List.append_nil]; exact ⟨hpm, hmu⟩
  obtain ⟨hpm', hmu'⟩ := hpmm
  have hcase1 : j < ents.length ∧ s'.log.length = prev + j := by
    rcases hcase with h | ⟨hj, _⟩
    · exact h
    · omega
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  ihave #Ht := srvDurInv_tie γ rc i $$ Hd
  imod (img_openL γ rc i (.store (prev + k + 1) (ents.drop k)) (some (Pend.fstore prev pt ents lci j lc snd)) (img_masks rc.hk.img) (rc.hk.elect.pvSt i none) rfl) $$ [HL Har Ht Hpw Hpv] with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe
  imod (gprot.imgQ_peek γ _ (img_masks rc.hk.img).2 i s' m) $$ [HI Ho Hq] with ⟨Ho, Hq, %hpk⟩
  · iframe #; try iframe
  imod (gprot.followerStore_upd γ _ (img_masks rc.hk.img).2 i s' prev pt ents lci j ⟨hpm, hmu, hcase1.1, hcase1.2⟩ m mc)
    $$ [HI Ho Hlc Hae Hq Hqc] with ⟨Ho, Hlc, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  have hst : ImgStep (.w (.store (prev + k + 1) (ents.drop k))) mc { m with log := s'.log ++ ents.drop j } := by
    subst hk; rw [hmc]; exact imgStep_fstore m s'.log (ents.drop k) (prev + k) hpk.1 hcase1.2
  imod Hicl $$ %_ %hst Hqc with ⟨Hcl, Hpw, Hpv⟩
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.fstore prev pt ents lci j lc snd)) $$ Hpw
  imod Hpw
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists { m with log := s'.log ++ ents.drop j }; iframe; ipureintro; exact hm
  rcases lc with _ | v
  · unfold srvV
    imod (ghostVar_update_halves ({ s' with log := s'.log ++ ents.drop j, dur := s'.dur }, (none : Option TermPend), (none : Option DiscPend))
      rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
    imodintro
    iexists ({ X with s := { s' with log := s'.log ++ ents.drop j, dur := s'.dur }, A := X.A.store (prev + k + 1) (ents.drop k), tp := none })
    isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
    · iunfold durCore
      dsimp only
      try rw [hdp]
      rw [LogAbs.store_staged, LogAbs.store_ci]
      simp only [tpRes, dpRes]
      iframe
      ipureintro
      try simp only [and_true]
      refine ⟨hlog, hlc, hvm, htd, ?_, q2_step _ _ _ _ _ _ _ _ (Nat.le_refl _) (fun x st _ h => prevMatch_append _ _ _ _ h) hci.2.1, hci.2.2.1, (by simp), (by simp)⟩
      rw [hstg]; exact hg.1 rfl
    isplitl []
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
    isplitl [Hcl]; · iexact Hcl
    ihave HΨ := Hk $$ Hpv %s'.dur Hpw Hv Hst [] []
    · ipureintro
      exact ⟨Nat.le_refl _, hg.1 rfl, ⟨fun v h => (by cases h), fun _ => rfl⟩⟩
    · iintro %v %h; cases h
    iexact HΨ
  · obtain ⟨hv1, hv2⟩ := hlcv v rfl
    imod (gprot.learnCommitFollower γ _ crash_gprot_store i { s' with log := s'.log ++ ents.drop j } prev pt ents lci v
      ⟨hpm', hmu', hv1, hv2⟩) $$ [HI Ho Hdv Hae] with ⟨%d, Ho, Hdv, #Hlb, %hd⟩
    · iframe #; try iframe
    dsimp only at hd
    unfold srvV
    imod (ghostVar_update_halves ({ s' with log := s'.log ++ ents.drop j, dur := d }, (none : Option TermPend), (none : Option DiscPend))
      rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
    imodintro
    iexists ({ X with s := { s' with log := s'.log ++ ents.drop j, dur := d }, A := X.A.store (prev + k + 1) (ents.drop k), tp := none })
    isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
    · iunfold durCore
      dsimp only
      try rw [hdp]
      rw [LogAbs.store_staged, LogAbs.store_ci]
      simp only [tpRes, dpRes]
      iframe
      ipureintro
      try simp only [and_true]
      refine ⟨hlog, hlc, hvm, htd, ?_, q2_step _ _ _ _ _ _ _ _ (by omega) (fun x st _ h => prevMatch_append _ _ _ _ h) hci.2.1, hci.2.2.1, (by simp), (by simp)⟩
      rw [hstg]; have := hg.2 v rfl; omega
    isplitl []
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
    isplitl [Hcl]; · iexact Hcl
    ihave HΨ := Hk $$ Hpv %d Hpw Hv Hst [] []
    · ipureintro
      have := hg.2 v rfl
      refine ⟨by omega, by omega, ⟨fun v' h => (by cases h; exact hd), fun h => (by cases h)⟩⟩
    · iintro %v' %h; cases h; iexact Hlb
    iexact HΨ

/-- (R2) `storeLogs_fstore_win_k` at `k = j` (no overlap). -/
theorem storeLogs_fstore_win {st : w32} (s : SState) (prev pt : Nat) (ents : RLog) (lci j : Nat)
    (lc : Option Nat) (snd : SID) (D : StableAbs) (g : w64)
    (hpre : pendPre γ i s (.fstore prev pt ents lci j lc snd)) (hjl : j < ents.length)
    (hg : (lc = none → uint.nat g ≤ s.dur.1) ∧ (∀ v, lc = some v → uint.nat g ≤ Min.min lci v))
    (hst : st ≠ stLeader) (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc D g -∗
      pendHyps γ i s (.fstore prev pt ents lci j lc snd) -∗
      ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.net.flight i (.ae snd s.term prev pt ents lci) -∗
      rc.hk.elect.pvSt i none -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.net.flight i (.ae snd s.term prev pt ents lci) -∗
        rc.hk.elect.pvSt i none -∗ ∀ d : Nat × Nat, ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s with log := s.log ++ ents.drop j, dur := d } -∗ stVS rc D g -∗
        ⌜s.dur.1 ≤ d.1 ∧ uint.nat g ≤ d.1 ∧
          (∀ v, lc = some v → d.1 = Max.max s.dur.1 (Min.min lci v)) ∧ (lc = none → d = s.dur)⌝ -∗
        (∀ v, ⌜lc = some v⌝ -∗ durLb γ i (Min.min lci v)) ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (logWin γ rc i (.store (prev + j + 1) (ents.drop j)) ∗
      (logWin γ rc i (.store (prev + j + 1) (ents.drop j)) -∗ |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs,
        rc.ownL A ∗ (rc.ownL (A.store (prev + j + 1) (ents.drop j)) ∗ rc.hk.img.ar i (.store (prev + j + 1) (ents.drop j))
          ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.store (prev + j + 1) (ents.drop j)) ∗ Ψ))) :=
  storeLogs_fstore_win_k γ rc i s prev pt ents lci j j lc snd D g hpre rfl hjl hg hst Ψ

/-- (R2) **The follower's truncation** at `DeleteRange(prev + 1 + j, |s.log|)`'s commit
(`truncate_upd`). -/
theorem deleteRange_trunc_win {st : w32} (s : SState) (prev pt : Nat) (ents : RLog) (lci j : Nat)
    (snd : SID) (D : StableAbs) (g : w64) (hpre : pendPre γ i s (.trunc prev pt ents lci j snd))
    (hst : st ≠ stLeader) (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc D g -∗
      pendHyps γ i s (.trunc prev pt ents lci j snd) -∗
      ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.net.flight i (.ae snd s.term prev pt ents lci) -∗
      rc.hk.elect.pvSt i none -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ rc.hk.net.flight i (.ae snd s.term prev pt ents lci) -∗
        rc.hk.elect.pvSt i none -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s with log := s.log.take (prev + j) } -∗
        stVS rc D g -∗ ⌜s.dur.1 < prev + 1 + j⌝ ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (logWin γ rc i (.del true (prev + 1 + j) s.log.length) ∗
      (logWin γ rc i (.del true (prev + 1 + j) s.log.length) -∗ |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs,
        rc.ownL A ∗ (∀ hi' : w64, rc.ownL (A.delete (prev + 1 + j) s.log.length hi') ∗
          rc.hk.img.ar i (.del (prev + 1 + j) s.log.length)
          ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.del (prev + 1 + j) s.log.length) ∗ Ψ))) := by
  iintro #HI #Hd Hpw Hv Hst Hh Hro Hfl Hpv Hk
  iunfold pendHyps at Hh
  icases Hh with #Hh
  ihave #Ha := pendAnn_true rc.hk i s (.trunc prev pt ents lci j snd) ⟨by simp, by simp⟩
  ihave We := winElect_other γ rc i s (.trunc prev pt ents lci j snd) (by simp)
  ihave Hfl : winFlight rc.hk i s (.trunc prev pt ents lci j snd) $$ [Hfl Hpv]
  · dsimp only [winFlight]; iframe
  imod (winRes_make γ rc i s (.trunc prev pt ents lci j snd) D g st ⟨hpre, trivial⟩ rfl hst) $$ [Hpw Hv Hst Ha Hro We Hfl] with ⟨HW, Hpw, Hq, Hsq, Hrq⟩
  · iunfold pendHyps; iframe; iframe #
  imodintro
  isplitl [HW]
  · iunfold logWin; ileft; iexists s, (Pend.trunc prev pt ents lci j snd); isplitl []; · ipureintro; rfl
    isplitl []; · simp only [discLo]; ipureintro; trivial
    iexact HW
  iintro HW
  iunfold logWin at HW
  icases HW with (⟨%s', %p', %hok, -, HW⟩ | ⟨%mn, %mx, %hop, -, -, #Hlb, -⟩)
  rotate_left
  · cases hop
  ihave ⟨%heq, Hpw, Hv, Hst, Hh, -, -, Hro, Hfl⟩ := winRes_back γ rc i s s' (.trunc prev pt ents lci j snd) p' D g st rfl $$ [HW Hpw Hq Hsq Hrq]
  · iframe
  obtain ⟨rfl, rfl⟩ := heq
  ihave ⟨Hfl, Hpv⟩ : rc.hk.net.flight i (.ae snd s'.term prev pt ents lci) ∗ rc.hk.elect.pvSt i none $$ [Hfl]
  · dsimp only [winFlight]; iexact Hfl
  ihave Hk := Hk $$ Hro Hfl
  iapply (logDelete_auH γ rc i (prev + 1 + j) s'.log.length (.del (prev + 1 + j) s'.log.length)
    iprop(srvV rc s' ∗ stVS rc D g ∗ pendHyps γ i s' (.trunc prev pt ents lci j snd) ∗ (ghostVar rc.dur.pw (1 : Qp).half (some (Pend.trunc prev pt ents lci j snd)) ∗ pwW rc.hk i rc.dur.pw (some (Pend.trunc prev pt ents lci j snd))) ∗ rc.hk.elect.pvSt i none ∗
      (rc.hk.elect.pvSt i none -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s' with log := s'.log.take (prev + j) } -∗
        stVS rc D g -∗ ⌜s'.dur.1 < prev + 1 + j⌝ ={⊤ \ ↑storeN}=∗ Ψ)) Ψ) $$ Hd [Hv Hst Hh Hpw Hpv Hk]
  · iframe
  iintro %X %hi' %hlod Hc ⟨Hv, Hst, Hh, Hpw, Hpv, Hk⟩ Har HSS
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s' $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Hst, %Hag2⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  obtain ⟨hD, hstg⟩ := Hag2
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  iunfold pendHyps at Hh
  icases Hh with #Hae
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  ihave #Ht := srvDurInv_tie γ rc i $$ Hd
  imod (img_openL γ rc i (.del (prev + 1 + j) s'.log.length) (some (Pend.trunc prev pt ents lci j snd)) (img_masks rc.hk.img) (rc.hk.elect.pvSt i none) rfl) $$ [HL Har Ht Hpw Hpv] with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe
  imod (gprot.imgQ_peek γ _ (img_masks rc.hk.img).2 i s' m) $$ [HI Ho Hq] with ⟨Ho, Hq, %hpk⟩
  · iframe #; try iframe
  imod (gprot.truncate_upd γ _ (img_masks rc.hk.img).2 i s' prev pt ents lci j hpre m mc) $$ [HI Ho Hlc Hae Hq Hqc]
    with ⟨Ho, Hlc, %hdur, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  have hst : ImgStep (.w (.del (prev + 1 + j) s'.log.length)) mc { m with log := s'.log.take (prev + j) } := by
    rw [hmc, show prev + 1 + j = prev + j + 1 by omega]; exact imgStep_trunc m s'.log (prev + j) _ hpk.1
  imod Hicl $$ %_ %hst Hqc with ⟨Hcl, Hpw, Hpv⟩
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.trunc prev pt ents lci j snd)) $$ Hpw
  imod Hpw
  ihave Him : imgDur γ i X.D $$ [Hq]
  · iunfold imgDur; iexists { m with log := s'.log.take (prev + j) }; iframe; ipureintro; exact hm
  unfold srvV
  imod (ghostVar_update_halves ({ s' with log := s'.log.take (prev + j) }, (none : Option TermPend), (none : Option DiscPend))
    rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  imodintro
  iexists ({ X with s := { s' with log := s'.log.take (prev + j) }, A := X.A.delete (prev + 1 + j) s'.log.length hi', tp := none })
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
  · iunfold durCore
    dsimp only
    try rw [hdp]
    rw [LogAbs.delete_staged, LogAbs.delete_ci]
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨?_, hlc, hvm, htd, ⟨hci.1, q2_step _ _ _ _ _ _ _ _ (Nat.le_refl _) (fun x st hx h => prevMatch_take _ _ _ _ (by omega) h) hci.2.1, hci.2.2.1, (by simp), (by simp)⟩⟩
    rw [show prev + 1 + j = (prev + j) + 1 by omega]
    exact logOk_delete _ _ _ _ _ _ _ hlo (Nat.le_refl _)
  isplitl [HSS]; · iexact HSS
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
  isplitl [Hcl]; · iexact Hcl
  ihave HΨ := Hk $$ Hpv Hpw Hv Hst [] 
  · ipureintro; exact hdur
  iexact HΨ

/-- (R2, for R4b/R5) **An install's discard** at `DeleteRange(1, mx)`'s commit (`installDiscard_core`):
the log becomes the committed prefix of length `d.x` (`mx` at least the log's last index, so the
store is emptied), the snapshot store's record moves from the discard-pending case to the durable
one (its `lastApplied` half, `a ≤ d.x`, goes back to the caller), the frontier to `d.x`. Takes the
main goroutine's half of the pending-install record (none: the restore answered). -/
theorem deleteRange_discard_win (s : SState) (d : DiscPend) (D : StableAbs) (g : w64) (mx c0 : Nat)
    (hpre : pendPre γ i s (.discard d)) (hmx : s.log.length ≤ mx) (hns : rc.hk.noSnap = false) (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvVP rc s none (some d) -∗
      stVS rc D g -∗ pendHyps γ i s (.discard d) -∗ ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) -∗
      monoNatAuthOwn rc.dur.comp (1 : Qp).half c0 -∗ latLb rc d.x -∗ applLb rc d.x -∗
      (ghostVar rc.dur.pw 1 (none : Option Pend) -∗ ∀ s' : SState, srvV rc s' -∗ stVS rc D g -∗
        ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) -∗
        monoNatAuthOwn rc.dur.comp (1 : Qp).half d.x -∗ durLb γ i d.x -∗
        ⌜s'.log.length = d.x ∧ lastTerm s'.log = d.st ∧ s'.dur.1 = d.x ∧ s'.term = s.term ∧
          s'.vterm = s.vterm ∧ s'.vcand = s.vcand ∧ s'.cidx = s.cidx⌝ -∗
        ([∗list] k ↦ e ∈ s'.log, CIdx γ (k + 1) e) -∗
        (∃ a : Nat, monoNatAuthOwn rc.dur.applied (1 : Qp).half a ∗ ⌜a ≤ d.x⌝) ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (logWin γ rc i (.del true 1 mx) ∗
      (logWin γ rc i (.del true 1 mx) -∗ |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ A : LogAbs,
        rc.ownL A ∗ (∀ hi' : w64, rc.ownL (A.delete 1 mx hi') ∗ rc.hk.img.ar i (.del 1 mx)
          ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.del 1 mx) ∗ Ψ))) := by
  iintro #HI #Hd Hpw Hv Hst Hh Hpe Hcm #Hll #Happ Hk
  ihave #Ha := pendAnn_true rc.hk i s (.discard d) ⟨by simp, by simp⟩
  imod (winRes_makeP γ rc i s (.discard d) D g ⟨hpre, trivial⟩ ⟨d, rfl⟩) $$ [Hpw Hv Hst Hh Ha] with ⟨HW, Hpw, Hq, Hsq⟩
  · iframe; iframe #
  imodintro
  isplitl [HW]
  · iunfold logWin; ileft; iexists s, (Pend.discard d)
    isplitl []
    · ipureintro; exact ⟨1, mx, rfl⟩
    isplitl []
    · simp only [discLo]
      isplitl []; · ipureintro; exact hns
      iright
      isplitl []
      · ipureintro; exact hmx
      ileft; ipureintro; exact Nat.le_refl 1
    iexact HW
  iintro HW
  iunfold logWin at HW
  icases HW with (⟨%s', %p', %hok, -, HW⟩ | ⟨%mn, %mx', %hop, -⟩)
  rotate_left
  · cases hop
  ihave ⟨%heq, Hpw, Hv, Hst, Hh, -, -⟩ := winRes_backP γ rc i s s' (.discard d) p' D g ⟨d, rfl⟩ $$ [HW Hpw Hq Hsq]
  · iframe
  obtain ⟨rfl, rfl⟩ := heq
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.discard d)) $$ Hpw
  iintro Hnc
  imod (durOpen γ rc i crash_dur_storeN) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ (⊤ \ ↑storeN) \ ↑durN from Iris.Std.LawfulSet.empty_subset)
  iintro Hmask
  iframe Hnc
  inext
  iexists X.A
  iframe HL
  iintro %hi' ⟨HL, Har⟩
  imod Hmask
  imod Hpw
  -- the main goroutine's views agree with the crash state
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s' none (some d) $$ [Hc Hv]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp⟩
  icombine Hpend Hpe gives %hpe
  have hpe' : X.pend = none := hpe.2
  obtain ⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
  have hmb := hq5b d hdp
  obtain ⟨m, b, hlm, hmi, hmt⟩ := hmb
  -- the store is emptied: every stored index is an entry of the log, in `1..mx`
  have hempty : (X.A.delete 1 mx hi').m = ∅ := by
    rw [LogAbs.delete_m]
    apply GMap.ext
    intro k
    rw [crash_lookup_del, GMap.lookup_empty]
    split
    · rfl
    · rename_i hr
      rcases hk : X.A.m.lookup k with _ | e
      · rfl
      · have he := hlo.1 k e hk
        rw [hs] at he
        have := gprot.ent_pos he
        have := gprot.ent_le_length he
        exact absurd ⟨by omega, by omega⟩ hr
  -- the snapshot store's record: the discard pending, with the caller's `lastApplied` half
  unfold latestDur
  icases Hlat with ⟨Hlok, Hbr⟩
  rw [hpe']
  icases Hbr with (%hn | ⟨%m', %b', %hl', (⟨-, %hdn⟩ | ⟨#Hsf, %hdpd, Happl⟩)⟩)
  · rw [hlm] at hn; cases hn
  · rw [hdp] at hdn; cases hdn
  -- the discard on the core
  icases Happl with ⟨%a, Happl, %ha⟩
  have hax : a ≤ d.x := by
    obtain ⟨ℓ, hℓ⟩ := hdpd
    rw [hdp] at hℓ
    cases hℓ
    exact ha
  ihave Hc : durCore γ rc i X $$ [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp]
  · iunfold durCore
    rw [hpe']
    iframe
    ipureintro
    exact ⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, fun x st id h => (by cases h), hll⟩, hcd, hq5a, hq5b⟩⟩
  ihave #HIL := srvDurInv_img γ rc i $$ Hd
  imod (img_open_snap γ rc i (.del 1 mx) X.lat (img_masks rc.hk.img)) $$ [HIL Har HSS] with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe Har; isplitl [HSS]; · inext; iexact HSS
    ipureintro; rw [hlm]; simp
  try rw [hs]
  imod (installDiscard_core γ rc i (img_masks rc.hk.img).2 X s' d (X.A.delete 1 mx hi') c0 mc
    ⟨hs, hdp, hpe'⟩ ⟨hempty, rfl, rfl⟩) $$ [HI Hc Hv Hcm Hll Happ Hqc]
    with ⟨%X', Hc', Hv', ⟨%mq, Hqc, %hmq⟩, Hcm, #Hlbx, HC, %hX'⟩
  · rw [htp]; iframe; iframe #
  imod Hicl $$ %mq %(show ImgStep (.wsnap (.del 1 mx) X.lat) mc mq from hmq) Hqc with ⟨Hicl, HSS⟩
  obtain ⟨hA', hD', hlat', hpend', hdp', hc', hlo', hlen, hlt, hdur, hterm, hvt, hvc, hcx⟩ := hX'
  -- the record moves to the durable case
  ihave Hpe2 : ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) $$ [Hpe]
  · iexact Hpe
  imod Hcl $$ %X' Hc' [HL HS HSS Hlok] with -
  · iunfold durStores
    rw [hA', hD', hlat', hpend', hdp']
    inext
    iframe
    unfold latestDur
    rw [hpe']
    iframe Hlok
    iright
    iexists m, b
    isplitl []
    · ipureintro; exact hlm
    ileft
    rw [hmi]
    iframe Hlbx
    ipureintro; rfl
  rw [htp]
  ihave HΨ := Hk $$ Hpw %X'.s [Hv'] Hst Hpe2 Hcm Hlbx [] HC [Happl]
  · unfold srvV; unfold srvVP; iexact Hv'
  · ipureintro; exact ⟨hlen, hlt, hdur, hterm, hvt, hvc, hcx⟩
  · iexists a; iframe Happl; ipureintro; exact hax
  imod HΨ
  imodintro
  iframe

/-- (R2) **`SetUint64(CurrentTerm, t)`'s commit** (`setCurrentTerm`): no model step; the term step
recorded pending (`tp`, its `tpRes` moved into the crash state), fired at the atomic store
(`setTerm_R`/`electTerm_R`). `tv` the written value: `t` (`.set t`) or `s.term + 1` (`.elect`). -/
theorem setUint64_term_win {st : w32} (s : SState) (tp : TermPend) (tv : Nat) (D : StableAbs) (g : w64)
    (ht : (tp = .set tv ∧ s.term ≤ tv ∧ (s.term < tv → st = stFollower) ∧ st ≠ stLeader) ∨
      (tp = .elect ∧ tv = s.term + 1 ∧ st = stCandidate))
    (h64 : tv < 2 ^ 64)
    (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc D g -∗ tpRes γ (some tp) -∗
      pendAnn rc.hk i s (.term tp) -∗ winElect γ rc i s (.term tp) -∗
      ghostVar rc.dur.role (1 : Qp).half st -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ winPost rc.hk i s (.term tp) -∗
        ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvVP rc s (some tp) none -∗
        stVS rc { D with ints := D.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) } g
          ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (stWin γ rc i (.setU (go!"CurrentTerm" : List w8) (W64 tv)) ∗
      (stWinB γ rc i (.setU (go!"CurrentTerm" : List w8) (W64 tv)) -∗
        |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ D0 : StableAbs, rc.ownS D0 ∗
          (rc.ownS { D0 with ints := D0.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) } ∗
            rc.hk.img.ar i (.setU (go!"CurrentTerm" : List w8) (uint.nat (W64 tv)))
            ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.setU (go!"CurrentTerm" : List w8) (uint.nat (W64 tv))) ∗ Ψ))) := by
  iintro #HI #Hd Hpw Hv Hst Htp Ha We Hro Hk
  have hpre : pendPre γ i s (.term tp) := by
    rcases ht with ⟨rfl, h, -⟩ | ⟨rfl, _⟩
    · exact h
    · trivial
  have hrole : winRoleOk s (.term tp) st := by
    rcases ht with ⟨h1, -, h3, -⟩ | ⟨h1, -, h3⟩
    · subst h1; exact h3
    · subst h1; exact h3
  have hnl : st ≠ stLeader := by
    rcases ht with ⟨-, -, -, h⟩ | ⟨-, -, h⟩
    · exact h
    · subst h; decide
  ihave Wf := winFlight_true rc.hk i s (.term tp) ⟨by simp, by simp⟩
  imod (winRes_make γ rc i s (.term tp) D g st ⟨hpre, trivial⟩ rfl hrole) $$ [Hpw Hv Hst Htp Ha Hro We Wf] with ⟨HW, Hpw, Hq, Hsq, Hrq⟩
  · iunfold pendHyps; iframe; iframe #
  imodintro
  isplitl [HW]
  · iunfold stWin; ileft; iexists s, (Pend.term tp); iframe HW; ipureintro
    rcases ht with ⟨rfl, _⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  iintro HW
  iunfold stWinB at HW
  icases HW with (⟨%s', %p', %hok, HW, Hpost⟩ | ⟨%vb, %s0, %hop, -⟩ | ⟨%kb, %v, %D', %g', %hop, Hq3, Hpw3⟩)
  rotate_left
  · cases hop.1
  · icombine Hpw3 Hpw gives %h
    exact absurd h.2 (by simp)
  ihave ⟨%heq, Hpw, Hv, Hst, Htp, -, -, Hro, -⟩ := winResB_back γ rc i s s' (.term tp) p' D g st rfl $$ [HW Hpw Hq Hsq Hrq]
  · iframe
  obtain ⟨rfl, rfl⟩ := heq
  -- (#68 H2b, helper hk: X1) what the window carries back (the election's TimeoutNow token, not persistent), given now
  ihave Hk : (ghostVar rc.dur.role (1 : Qp).half st -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗
      srvVP rc s' (some tp) none -∗ stVS rc { D with ints := D.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) } g
        ={⊤ \ ↑storeN}=∗ Ψ) $$ [Hk Hpost]
  · iintro Hro; iapply Hk $$ Hro Hpost
  iapply (stableWrite_auH γ rc i (fun D0 => { D0 with ints := D0.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) })
    (.setU (go!"CurrentTerm" : List w8) (uint.nat (W64 tv)))
    iprop(srvV rc s' ∗ stVS rc D g ∗ pendHyps γ i s' (.term tp) ∗ (ghostVar rc.dur.pw (1 : Qp).half (some (Pend.term tp)) ∗ pwW rc.hk i rc.dur.pw (some (Pend.term tp))) ∗
      ghostVar rc.dur.role (1 : Qp).half st ∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvVP rc s' (some tp) none -∗
        stVS rc { D with ints := D.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) } g ={⊤ \ ↑storeN}=∗ Ψ)) Ψ) $$ Hd [Hv Hst Htp Hpw Hro Hk]
  · iframe
  iintro %X Hc ⟨Hv, Hst, Htp, Hpw, Hro, Hk⟩ Har
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s' $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Hst, %Hag2⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  obtain ⟨hD, hstg⟩ := Hag2
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, -, Hdp, Hla, Hbp, Him⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  iunfold pendHyps at Htp
  have htv : uint.nat (W64 tv) = tv := by word
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  ihave #Ht := srvDurInv_tie γ rc i $$ Hd
  imod (img_openT γ rc i (.setU (go!"CurrentTerm" : List w8) (uint.nat (W64 tv))) (some (Pend.term tp)) (img_masks rc.hk.img) (by simp only [pvLend]; iintro; itrivial)) $$ [HL Har Ht Hpw]
    with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe
  have hu : s'.term ≤ uint.nat (W64 tv) := by
    rw [htv]; rcases ht with ⟨_, h, _⟩ | ⟨_, h, -⟩ <;> omega
  imod (gprot.imgSet_upd γ _ (img_masks rc.hk.img).2 i s' m mc (uint.nat (W64 tv)) m.sc hu) $$ [HI Ho Hq Hqc]
    with ⟨Ho, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  have hst : ImgStep (.w (.setU (go!"CurrentTerm" : List w8) (uint.nat (W64 tv)))) mc
      { m with ub := uint.nat (W64 tv), sc := m.sc } := by
    rw [hmc]; exact imgStep_term m _
  imod Hicl $$ %_ %hst Hqc with ⟨Hcl, Hpw⟩
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.term tp)) $$ Hpw
  imod Hpw
  ihave Him : imgDur γ i { X.D with ints := X.D.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) } $$ [Hq]
  · iunfold imgDur; iexists { m with ub := uint.nat (W64 tv), sc := m.sc }; iframe; ipureintro
    refine ⟨?_, hm.2⟩
    show uint.nat (W64 tv) = uint.nat (((X.D.ints.insert (go!"CurrentTerm" : List w8) (W64 tv)).lookup
      (go!"CurrentTerm" : List w8)).getD (W64 0))
    rw [gprot.lookup_ins, if_pos rfl]; rfl
  unfold srvV srvVP stVS
  imod (ghostVar_update_halves (s', some tp, (none : Option DiscPend)) rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  imod (ghostVar_update_halves ({ X.D with ints := X.D.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) }, X.A.staged) rc.dur.st _ _)
    $$ Hst0 Hst with ⟨Hst0, Hst⟩
  -- (#68 H2b, helper lc) a term step is recorded by a role other than `Leader`
  ihave ⟨Htv, Hro⟩ := tvOwn_some γ rc i s'.term none tp (1 : Qp).half st hnl $$ [Htv Hro]
  · iframe
  ihave Hk := Hk $$ Hro
  imodintro
  iexists ({ X with D := { X.D with ints := X.D.ints.insert (go!"CurrentTerm" : List w8) (W64 tv) }, tp := some tp })
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
  · iunfold durCore
    dsimp only
    rw [hs]
    try rw [hdp]
    simp only [dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨hlo, hlc, ?_, ?_, ⟨hci.1, hci.2.1, hci.2.2.1, (by simp), (by simp)⟩⟩
    · unfold voteMatches at hvm ⊢
      rw [gprot.lookup_ins, if_neg (by decide)]
      exact hvm
    · unfold termDurOk
      rw [gprot.lookup_ins, if_pos rfl]
      simp only [Option.getD_some]
      rcases ht with ⟨rfl, h, -⟩ | ⟨rfl, rfl, -⟩
      · exact Or.inr (Or.inl ⟨_, rfl, htv, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, htv⟩)
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
  isplitl [Hcl]; · iexact Hcl
  rw [hD, hstg]
  dsimp only
  ihave HΨ := Hk $$ Hpw Hv Hst
  iexact HΨ

/-- (R2) **`Set(LastVoteCand, c)`'s commit** (`persistVote`'s first write, after fix 3): no step
(`voteMatches` holds by `s.vterm < s.term`); the window is `stWin`'s right disjunct. -/
theorem set_voteCand_win {st : w32} (s : SState) (D : StableAbs) (g : w64) (c : List w8) (li lt : Nat)
    (hv : s.vterm < s.term) (hu : upToDate li lt s.log) (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ srvV rc s -∗ stVS rc D g -∗ candIs γ c s.term li lt -∗
      pendAnn rc.hk i s (.vote c li lt) -∗ ghostVar rc.dur.role (1 : Qp).half st -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc { D with bytes := D.bytes.insert (go!"LastVoteCand" : List w8) c } g
        ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (stWin γ rc i (.set (go!"LastVoteCand" : List w8) c) ∗
      (stWinB γ rc i (.set (go!"LastVoteCand" : List w8) c) -∗
        |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ D0 : StableAbs, rc.ownS D0 ∗
          (rc.ownS { D0 with bytes := D0.bytes.insert (go!"LastVoteCand" : List w8) c } ∗
            rc.hk.img.ar i (.set (go!"LastVoteCand" : List w8) c)
            ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.set (go!"LastVoteCand" : List w8) c) ∗ Ψ))) := by
  iintro #HI #Hd Hv Hst Hcand Ha Hro Hpw Hk
  -- (#68 H2b, helper fy) the record set to the vote's, half lent in the window
  ihave Hpw := ghostVar_update (some (Pend.vote c li lt)) rc.dur.pw (none : Option Pend) $$ Hpw
  imod Hpw
  ihave ⟨Hpw, HpwW⟩ := pw_lend rc.hk i rc.dur.pw _ $$ Hpw
  unfold srvV
  ihave ⟨Hv1, Hv2⟩ := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).1 $$ Hv
  ihave ⟨Hro1, Hro2⟩ := (ghostVar_split_half rc.dur.role (1 : Qp).half st).1 $$ Hro
  imodintro
  isplitl [Hv2 Hcand Ha Hro2 HpwW]
  · iunfold stWin; iright; ileft; iexists c, s; unfold srvVq roleW; iframe Hv2
    isplitr [Hcand Ha Hro2 HpwW]
    · ipureintro; exact ⟨rfl, hv⟩
    isplitl [Hcand Ha HpwW]
    · iexists li, lt; iframe Hcand Ha HpwW; ipureintro; exact hu
    iexists st; iexact Hro2
  iintro HW
  ihave HW := stWinB_stWin γ rc i _ (fun _ h => by simp [pendStOk] at h) $$ HW
  iunfold stWin at HW
  icases HW with (⟨%s', %p', %hok, -⟩ | ⟨%vb, %s', %hop, Hv2, ⟨%li', %lt', -, -, -, HpwW⟩, %st', Hro2⟩ | ⟨%kb, %v, %D', %g', %hop, -⟩)
  · exfalso
    rcases p' with _ | _ | _ | _ | _ | _ | (_ | _) <;> simp [pendStOk] at hok
  rotate_left
  · exfalso; cases hop.1
  obtain ⟨hop1, -⟩ := hop
  cases hop1
  ihave ⟨%evb, HpwW, Hpw⟩ := pwW_agree rc.hk i rc.dur.pw _ _ (1 : Qp).half $$ [HpwW Hpw]
  · iframe
  simp only [Option.some.injEq, Pend.vote.injEq, true_and] at evb
  obtain ⟨h1, h2⟩ := evb
  subst li' lt'
  unfold srvVq
  icombine Hv1 Hv2 gives %h2
  have e2 := h2.2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, -, -⟩ := e2
  ihave Hv := (ghostVar_split_half rc.dur.sv (1 : Qp).half _).2 $$ [Hv1 Hv2]
  · iframe
  ihave Hv : srvV rc s $$ [Hv]
  · unfold srvV; iexact Hv
  unfold roleW
  icombine Hro1 Hro2 gives %h4
  have e4 := h4.2
  subst e4
  ihave Hro := (ghostVar_split_half rc.dur.role (1 : Qp).half _).2 $$ [Hro1 Hro2]
  · iframe
  ihave Hk := Hk $$ Hro
  iapply (stableWrite_auH γ rc i (fun D0 => { D0 with bytes := D0.bytes.insert (go!"LastVoteCand" : List w8) c })
    (.set (go!"LastVoteCand" : List w8) c)
    iprop(srvV rc s ∗ stVS rc D g ∗
      (ghostVar rc.dur.pw (1 : Qp).half (some (Pend.vote c li lt)) ∗ pwW rc.hk i rc.dur.pw (some (Pend.vote c li lt))) ∗
      (ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc { D with bytes := D.bytes.insert (go!"LastVoteCand" : List w8) c } g ={⊤ \ ↑storeN}=∗ Ψ)) Ψ)
    $$ Hd [Hv Hst Hpw HpwW Hk]
  · iframe
  iintro %X Hc ⟨Hv, Hst, Hpw, Hk⟩ Har
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Hst, %Hag2⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  obtain ⟨hD, hstg⟩ := Hag2
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  ihave #Ht := srvDurInv_tie γ rc i $$ Hd
  imod (img_openT γ rc i (.set (go!"LastVoteCand" : List w8) c) (some (Pend.vote c li lt)) (img_masks rc.hk.img) (by simp only [pvLend]; iintro; itrivial)) $$ [HL Har Ht Hpw]
    with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe
  have hu : s.term ≤ m.ub := by rw [hm.1, termDurOk_none _ _ htd]; exact Nat.le_refl _
  imod (gprot.imgSet_upd γ _ (img_masks rc.hk.img).2 i s m mc m.ub c hu) $$ [HI Ho Hq Hqc]
    with ⟨Ho, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  have hst : ImgStep (.w (.set (go!"LastVoteCand" : List w8) c)) mc { m with ub := m.ub, sc := c } := by
    rw [hmc]; exact imgStep_cand m _
  imod Hicl $$ %_ %hst Hqc with ⟨Hcl, Hpw⟩
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.vote c li lt)) $$ Hpw
  imod Hpw
  ihave Him : imgDur γ i { X.D with bytes := X.D.bytes.insert (go!"LastVoteCand" : List w8) c } $$ [Hq]
  · iunfold imgDur; iexists { m with ub := m.ub, sc := c }; iframe; ipureintro
    refine ⟨hm.1, ?_⟩
    show c = ((X.D.bytes.insert (go!"LastVoteCand" : List w8) c).lookup (go!"LastVoteCand" : List w8)).getD []
    rw [gprot.lookup_ins, if_pos rfl]; rfl
  unfold stVS
  imod (ghostVar_update_halves ({ X.D with bytes := X.D.bytes.insert (go!"LastVoteCand" : List w8) c }, X.A.staged) rc.dur.st _ _)
    $$ Hst0 Hst with ⟨Hst0, Hst⟩
  imodintro
  iexists ({ X with D := { X.D with bytes := X.D.bytes.insert (go!"LastVoteCand" : List w8) c } })
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
  · iunfold durCore
    dsimp only
    try rw [hs]
    try rw [htp]
    try rw [hdp]
    iframe
    ipureintro
    refine ⟨hlo, hlc, ?_, ?_, ⟨hci.1, hci.2.1, hci.2.2.1, (by simp), (by simp)⟩⟩
    · unfold voteMatches at hvm ⊢
      exact ⟨hvm.1, Or.inr (Or.inl hv)⟩
    · unfold termDurOk at htd ⊢
      exact htd
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
  isplitl [Hcl]; · iexact Hcl
  rw [hD, hstg]
  dsimp only
  ihave HΨ := Hk $$ Hpw Hv Hst
  iexact HΨ

/-- (R2) **`SetUint64(LastVoteTerm, s.term)`'s commit** (`persistVote`'s second write): the vote
(`grantVote_upd`), `LastVoteCand = c` already stored. -/
theorem setUint64_vote_win {st : w32} (s : SState) (c : SID) (li lt : Nat) (D : StableAbs) (g : w64)
    (hpre : pendPre γ i s (.vote c li lt))
    (hc : D.bytes.lookup (go!"LastVoteCand" : List w8) = some c) (Ψ : IProp GF) :
    Inv γ -∗ srvDurInv γ rc i -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc s -∗ stVS rc D g -∗ candIs γ c s.term li lt -∗
      pendAnn rc.hk i s (.vote c li lt) -∗
      ghostVar rc.dur.role (1 : Qp).half st -∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s with vterm := s.term, vcand := c } -∗
        stVS rc { D with ints := D.ints.insert (go!"LastVoteTerm" : List w8) (W64 s.term) } g -∗
        voteIs γ i s.term c ={⊤ \ ↑storeN}=∗ Ψ) -∗
      |==> (stWin γ rc i (.setU (go!"LastVoteTerm" : List w8) (W64 s.term)) ∗
      (stWinB γ rc i (.setU (go!"LastVoteTerm" : List w8) (W64 s.term)) -∗
        |NC={⊤ \ ↑storeN, ∅}=> ▷ ∃ D0 : StableAbs, rc.ownS D0 ∗
          (rc.ownS { D0 with ints := D0.ints.insert (go!"LastVoteTerm" : List w8) (W64 s.term) } ∗
            rc.hk.img.ar i (.setU (go!"LastVoteTerm" : List w8) (uint.nat (W64 s.term)))
            ={∅, ⊤ \ ↑storeN}=∗ rc.hk.img.cl i (.setU (go!"LastVoteTerm" : List w8) (uint.nat (W64 s.term))) ∗ Ψ))) := by
  iintro #HI #Hd Hpw Hv Hst Hcand Ha Hro Hk
  ihave We := winElect_other γ rc i s (.vote c li lt) (by simp)
  ihave Wf := winFlight_true rc.hk i s (.vote c li lt) ⟨by simp, by simp⟩
  imod (winRes_make γ rc i s (.vote c li lt) D g st ⟨hpre, hc⟩ rfl trivial) $$ [Hpw Hv Hst Hcand Ha Hro We Wf] with ⟨HW, Hpw, Hq, Hsq, Hrq⟩
  · iunfold pendHyps; iframe; iframe #
  imodintro
  isplitl [HW]
  · iunfold stWin; ileft; iexists s, (Pend.vote c li lt); iframe HW; ipureintro; rfl
  iintro HW
  ihave HW := stWinB_stWin γ rc i _
    (fun _ h => by simp only [pendStOk, StableOp.setU.injEq] at h; exact absurd h.1 (by decide)) $$ HW
  iunfold stWin at HW
  icases HW with (⟨%s', %p', %hok, HW⟩ | ⟨%vb, %s0, %hop, -⟩ | ⟨%kb, %v, %D', %g', %hop, Hq3, Hpw3⟩)
  rotate_left
  · cases hop.1
  · icombine Hpw3 Hpw gives %h
    exact absurd h.2 (by simp)
  ihave ⟨%heq, Hpw, Hv, Hst, Hcand, -, -, Hro, -⟩ := winRes_back γ rc i s s' (.vote c li lt) p' D g st rfl $$ [HW Hpw Hq Hsq Hrq]
  · iframe
  ihave Hk := Hk $$ Hro
  obtain ⟨rfl, rfl⟩ := heq
  iapply (stableWrite_auH γ rc i (fun D0 => { D0 with ints := D0.ints.insert (go!"LastVoteTerm" : List w8) (W64 s'.term) })
    (.setU (go!"LastVoteTerm" : List w8) (uint.nat (W64 s'.term)))
    iprop(srvV rc s' ∗ stVS rc D g ∗ pendHyps γ i s' (.vote c li lt) ∗ (ghostVar rc.dur.pw (1 : Qp).half (some (Pend.vote c li lt)) ∗ pwW rc.hk i rc.dur.pw (some (Pend.vote c li lt))) ∗
      (ghostVar rc.dur.pw 1 (none : Option Pend) -∗ srvV rc { s' with vterm := s'.term, vcand := c } -∗
        stVS rc { D with ints := D.ints.insert (go!"LastVoteTerm" : List w8) (W64 s'.term) } g -∗
        voteIs γ i s'.term c ={⊤ \ ↑storeN}=∗ Ψ)) Ψ) $$ Hd [Hv Hst Hcand Hpw Hk]
  · iframe
  iintro %X Hc ⟨Hv, Hst, Hcand, Hpw, Hk⟩ Har
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvV_agree γ rc i X s' $$ [Hc Hv]
  · iframe
  ihave ⟨Hc, Hst, %Hag2⟩ := durCore_stVS_agree γ rc i X D g $$ [Hc Hst]
  · iframe
  obtain ⟨hs, htp, hdp⟩ := Hag
  obtain ⟨hD, hstg⟩ := Hag2
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hla, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%m, Hq, %hm⟩
  rw [hs, htp, hdp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci⟩ := Hp
  iunfold pendHyps at Hcand
  imod (gprot.srvOwn_facts γ _ crash_gprot_store i s') $$ [HI Ho] with ⟨Ho, -, %hf⟩
  · iframe #; try iframe
  have hT : uint.nat (W64 s'.term) = s'.term := by have := hf.2.2.2.2.2.1; word
  ihave #HL := srvDurInv_img γ rc i $$ Hd
  ihave #Ht := srvDurInv_tie γ rc i $$ Hd
  imod (img_openT γ rc i (.setU (go!"LastVoteTerm" : List w8) (uint.nat (W64 s'.term))) (some (Pend.vote c li lt)) (img_masks rc.hk.img) (by simp only [pvLend]; iintro; itrivial)) $$ [HL Har Ht Hpw]
    with ⟨%mc, Hqc, Hicl⟩
  · iframe #; iframe
  imod (gprot.grantVote_upd γ _ (img_masks rc.hk.img).2 i c s' li lt hpre.1 hpre.2 m mc) $$ [HI Ho Hcand Hq Hqc]
    with ⟨Ho, #Hvote, Hq, Hqc, %hmc⟩
  · iframe #; try iframe
  have hsc : m.sc = c := by
    rw [hm.2]; unfold candD; rw [hD, hc]; rfl
  have hst : ImgStep (.w (.setU (go!"LastVoteTerm" : List w8) (uint.nat (W64 s'.term)))) mc (m.vote s'.term c) := by
    rw [hmc, hT]; exact imgStep_vote m s'.term c hsc
  imod Hicl $$ %_ %hst Hqc with ⟨Hcl, Hpw⟩
  ihave Hpw := ghostVar_update (none : Option Pend) rc.dur.pw (some (Pend.vote c li lt)) $$ Hpw
  imod Hpw
  ihave Him : imgDur γ i { X.D with ints := X.D.ints.insert (go!"LastVoteTerm" : List w8) (W64 s'.term) } $$ [Hq]
  · iunfold imgDur; iexists m.vote s'.term c; iframe; ipureintro
    refine ⟨?_, hm.2⟩
    show m.ub = uint.nat (((X.D.ints.insert (go!"LastVoteTerm" : List w8) (W64 s'.term)).lookup
      (go!"CurrentTerm" : List w8)).getD (W64 0))
    rw [gprot.lookup_ins, if_neg (by decide)]; exact hm.1
  unfold srvV stVS
  imod (ghostVar_update_halves ({ s' with vterm := s'.term, vcand := c }, (none : Option TermPend), (none : Option DiscPend))
    rc.dur.sv _ _) $$ Hsv Hv with ⟨Hsv, Hv⟩
  imod (ghostVar_update_halves ({ X.D with ints := X.D.ints.insert (go!"LastVoteTerm" : List w8) (W64 s'.term) }, X.A.staged) rc.dur.st _ _)
    $$ Hst0 Hst with ⟨Hst0, Hst⟩
  imodintro
  iexists ({ X with s := { s' with vterm := s'.term, vcand := c }, D := { X.D with ints := X.D.ints.insert (go!"LastVoteTerm" : List w8) (W64 s'.term) }, tp := none })
  isplitl [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hbp Him]
  · iunfold durCore
    dsimp only
    try rw [hdp]
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    try simp only [and_true]
    refine ⟨hlo, hlc, ?_, ?_, ⟨hci.1, hci.2.1, hci.2.2.1, (by simp), (by simp)⟩⟩
    · unfold voteMatches
      rw [gprot.lookup_ins, if_pos rfl]
      simp only [Option.getD_some]
      refine ⟨hT, Or.inr (Or.inr ?_)⟩
      rw [hD]; exact hc
    · unfold termDurOk at htd ⊢
      rw [gprot.lookup_ins, if_neg (by decide)]
      exact htd
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, by first | rfl | exact hdp⟩
  isplitl [Hcl]; · iexact Hcl
  rw [hD, hstg]
  dsimp only
  ihave HΨ := Hk $$ Hpw Hv Hst Hvote
  iexact HΨ

end commits

/-! ## The crash: firing a surviving window, the next generation's vacant state -/

section dead

/-- (R2) A store's coupling depends only on its entries. -/
theorem logOk_m (fx : Bool) (A A' : LogAbs) (L : RLog) (lo : Nat) (h : A'.m = A.m) : logOk fx A' L lo ↔ logOk fx A L lo := by
  unfold logOk; rw [h]

/-- (R2) The term a pending term step writes. -/
def termPendVal (s : SState) : TermPend → Nat
  | .set t => t
  | .elect => s.term + 1

/-- (R2) **What a write that fires `p` from `s` leaves in the stores** (`A'`, `D'`, against the dead
state's `X.A`, `X.D`): what the store's crash lemma must say of the surviving image, the write's op
(`pendLogOk`/`pendStOk`) applied (the stores' volatile parts, `hi` and `staged`, are not
constrained; an install's discard leaves the store empty, R5 Q4). -/
def pendStoreOk (p : Pend) (s : SState) (X : SrvDur) (A' : LogAbs) (D' : StableAbs) : Prop :=
  match p with
  | .app es => A'.m = LogAbs.ins X.A.m (s.log.length + 1) es ∧ A'.ci = X.A.staged ∧ D' = X.D
  | .cfg e _ _ => A'.m = LogAbs.ins X.A.m (s.log.length + 1) [e] ∧ A'.ci = X.A.staged ∧ D' = X.D
  | .fstore prev _ ents _ j _ _ => A'.m = LogAbs.ins X.A.m (prev + j + 1) (ents.drop j) ∧
      A'.ci = X.A.staged ∧ D' = X.D
  | .trunc prev _ _ _ j _ => A'.m = LogAbs.del X.A.m (prev + 1 + j) s.log.length ∧
      A'.ci = X.A.ci ∧ D' = X.D
  | .discard _ => A'.m = ∅ ∧ A'.ci = X.A.ci ∧ D' = X.D
  | .vote _ _ _ => A'.m = X.A.m ∧ A'.ci = X.A.ci ∧
      D' = { X.D with ints := X.D.ints.insert (go!"LastVoteTerm" : List w8) (W64 s.term) }
  | .term tp => A'.m = X.A.m ∧ A'.ci = X.A.ci ∧
      D' = { X.D with ints := X.D.ints.insert (go!"CurrentTerm" : List w8) (W64 (termPendVal s tp)) }

/-- (R2, R1 §3: `pend_fire`) **Firing a surviving window**: the window's view agrees with the dead
state's (`s = X.s`), and its step is fired with gprot's law on `deadCore`'s halves, the couplings
re-established against the surviving image `A'`, `D'` (`pendStoreOk`). A term write's step is only
recorded (`tp`), fired by `dead_vacant`. -/
theorem dead_fire {E : CoPset} (hE : ↑gprotN ⊆ E) (N : Namespace) (hEN : ↑N ⊆ E ∧ ↑gprotN ⊆ E \ ↑N)
    (p : Pend) (s : SState) (X : SrvDur) (A' : LogAbs) (D' : StableAbs)
    (hst : pendStoreOk p s X A' D') :
    Inv γ ∗ imgFree γ N i ∗ srvDead γ rc i X ∗ winRes γ rc i s p ⊢ |={E}=> ∃ X' : SrvDur, deadCore γ rc i X' ∗
      ⌜X'.A.m = A'.m ∧ X'.A.ci = A'.ci ∧ X'.D = D' ∧ X'.lat = X.lat⌝ := by
  unfold srvDead
  iintro ⟨#HI, #HF, ⟨Hc, Hsv, Hst, -⟩, HW⟩
  iunfold winRes at HW
  icases HW with ⟨-, Hq, ⟨%D0, %g0, Hsq, %hwp⟩, Hh, -, %hpre, -⟩
  unfold srvVPq stVq
  icombine Hsv Hq gives %h1
  icombine Hst Hsq gives %h2
  have e1 := h1.2
  have e2 := h2.2
  simp only [Prod.mk.injEq] at e1 e2
  obtain ⟨hs, htp, hdp⟩ := e1
  obtain ⟨hD, hg⟩ := e2
  iunfold deadCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp, ⟨%mi, Hq⟩⟩
  rw [hs, htp] at Hp ⊢
  obtain ⟨hlo, hlc, hvm, htd, hci, hgrp⟩ := Hp
  ihave ⟨Hdv, Hlat, %hlod⟩ := latestDur_lo γ rc i s.log X.lat X.pend X.dp _ s.dur.1 X.lo hgrp.1.2.2 hgrp.1.2.1 $$ [Hdv Hlat]
  · iframe
  imod (gprot.srvOwn_facts γ _ hE i s) $$ [HI Ho] with ⟨Ho, -, %hf0⟩
  · iframe #; try iframe
  have hlL : X.dp = none → rc.fx = true → X.lo ≤ s.log.length + 1 := fun h _ => by
    have := hlod h; have := hf0.2.1; omega
  -- (#68 H2b, hook R9) the client's quarter, for the step
  imod (imgFree_open γ N i E hEN.1) $$ HF with ⟨%mc, Hqc, Hicl⟩
  cases p with
  | app es =>
    simp only [pendDp] at hdp
    rw [hdp] at hgrp ⊢
    obtain ⟨hm, hc, hD'⟩ := hst
    iunfold pendHyps at Hh
    icases Hh with ⟨#Hl, Hr, Hops⟩
    imod (gprot.leaderAppendCmd_upd γ _ hEN.2 i s es hpre mi mc) $$ [HI Ho Hlc Hl Hr Hops Hq Hqc] with ⟨Ho, Hlc, -, Hq, Hqc, -⟩
    · iframe #; try iframe
    imod Hicl $$ %_ Hqc with -
    ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
    · iexists _; iexact Hq
    imodintro
    iexists ({ X with s := { s with log := s.log ++ es }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
    iunfold deadCore
    dsimp only
    try rw [hdp]
    rw [hD']
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    refine ⟨⟨?_, hlc, hvm, htd, ?_, by simpa using And.intro (q2_step X.lo X.lat X.pend none s.log (s.log ++ es) s.dur.1 (s.dur.1) (Nat.le_refl _) (fun x st _ h => prevMatch_append _ _ _ _ h) hgrp.1) hgrp.2⟩, by simp, by simp, by simp, by simp⟩
    · have := logOk_store _ X.A s.log es X.lo hlo (hlL hdp)
      rw [hm]; exact this
    · rw [hc, hg]; exact hwp.1
  | cfg e k p' =>
    simp only [pendDp] at hdp
    rw [hdp] at hgrp ⊢
    obtain ⟨hm, hc, hD'⟩ := hst
    iunfold pendHyps at Hh
    icases Hh with ⟨#Hl, Hcf, #Hci, Hr⟩
    imod (gprot.leaderAppendCfg_upd γ _ hEN.2 i s e k p' hpre mi mc) $$ [HI Ho Hlc Hl Hcf Hci Hr Hq Hqc]
      with ⟨Ho, Hlc, -, -, Hq, Hqc, -⟩
    · iframe #; try iframe
    imod Hicl $$ %_ Hqc with -
    ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
    · iexists _; iexact Hq
    imodintro
    iexists ({ X with s := { s with log := s.log ++ [e] }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
    iunfold deadCore
    dsimp only
    try rw [hdp]
    rw [hD']
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    refine ⟨⟨?_, hlc, hvm, htd, ?_, by simpa using And.intro (q2_step X.lo X.lat X.pend none s.log (s.log ++ [e]) s.dur.1 (s.dur.1) (Nat.le_refl _) (fun x st _ h => prevMatch_append _ _ _ _ h) hgrp.1) hgrp.2⟩, by simp, by simp, by simp, by simp⟩
    · have := logOk_store _ X.A s.log [e] X.lo hlo (hlL hdp)
      rw [hm]; exact this
    · rw [hc, hg]; exact hwp
  | trunc prev pt ents lci j snd =>
    simp only [pendDp] at hdp
    rw [hdp] at hgrp ⊢
    obtain ⟨hm, hc, hD'⟩ := hst
    iunfold pendHyps at Hh
    icases Hh with #Hae
    imod (gprot.truncate_upd γ _ hEN.2 i s prev pt ents lci j hpre mi mc) $$ [HI Ho Hlc Hae Hq Hqc]
      with ⟨Ho, Hlc, %hdur, Hq, Hqc, -⟩
    · iframe #; try iframe
    imod Hicl $$ %_ Hqc with -
    ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
    · iexists _; iexact Hq
    imodintro
    iexists ({ X with s := { s with log := s.log.take (prev + j) }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
    iunfold deadCore
    dsimp only
    try rw [hdp]
    rw [hD']
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    refine ⟨⟨?_, hlc, hvm, htd, ?_, by simpa using And.intro (q2_step X.lo X.lat X.pend none s.log (s.log.take (prev + j)) s.dur.1 (s.dur.1) (Nat.le_refl _) (fun x st hx h => prevMatch_take _ _ _ _ (by omega) h) hgrp.1) hgrp.2⟩, by simp, by simp, by simp, by simp⟩
    · have := logOk_delete _ X.A s.log X.lo (prev + j) s.log.length X.A.hi hlo (Nat.le_refl _)
      rw [hm, show prev + 1 + j = prev + j + 1 by omega]; exact this
    · rw [hc]; exact hci
  | vote c li lt =>
    simp only [pendDp] at hdp
    rw [hdp] at hgrp ⊢
    obtain ⟨hm, hc, hD'⟩ := hst
    iunfold pendHyps at Hh
    imod (gprot.srvOwn_facts γ _ hEN.2 i s) $$ [HI Ho] with ⟨Ho, -, %hf⟩
    · iframe #; try iframe
    imod (gprot.grantVote_upd γ _ hEN.2 i c s li lt hpre.1 hpre.2 mi mc) $$ [HI Ho Hh Hq Hqc] with ⟨Ho, -, Hq, Hqc, -⟩
    · iframe #; try iframe
    imod Hicl $$ %_ Hqc with -
    ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
    · iexists _; iexact Hq

    have hT : uint.nat (W64 s.term) = s.term := by have := hf.2.2.2.2.2.1; word
    imodintro
    iexists ({ X with s := { s with vterm := s.term, vcand := c }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
    iunfold deadCore
    dsimp only
    try rw [hdp]
    rw [hD']
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    refine ⟨⟨(logOk_m _ X.A _ _ _ hm).2 hlo, hlc, ?_, ?_, by rw [hc]; exact hci, by simpa using hgrp⟩, by simp, by simp, by simp, by simp⟩
    · unfold voteMatches
      rw [gprot.lookup_ins, if_pos rfl]
      simp only [Option.getD_some]
      refine ⟨hT, Or.inr (Or.inr ?_)⟩
      rw [hD]; exact hwp
    · unfold termDurOk at htd ⊢
      rw [gprot.lookup_ins, if_neg (by decide)]
      exact htd
  | term tp =>
    simp only [pendDp] at hdp
    rw [hdp] at hgrp ⊢
    obtain ⟨hm, hc, hD'⟩ := hst
    iunfold pendHyps at Hh
    cases tp with
    | set t =>
      iunfold tpRes at Hh
      imod (gprot.imgSet_upd γ _ hEN.2 i s mi mc t mi.sc hpre) $$ [HI Ho Hq Hqc] with ⟨Ho, Hq, Hqc, -⟩
      · iframe #; try iframe
      imod (gprot.setTerm_upd γ _ hEN.2 i s t hpre { mi with ub := t, sc := mi.sc } (Nat.le_refl _))
        $$ [HI Ho Htc Hh Hq] with ⟨Ho, Htc, -, Hq⟩
      · iframe #; try iframe
      imod Hicl $$ %_ Hqc with -
      ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
      · iexists _; iexact Hq

      imod (gprot.srvOwn_facts γ _ hE i { s with term := t }) $$ [HI Ho] with ⟨Ho, -, %hf⟩
      · iframe #; try iframe
      have ht : uint.nat (W64 t) = t := by have := hf.2.2.2.2.2.1; simp only at this; word
      imodintro
      iexists ({ X with s := { s with term := t }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
      iunfold deadCore
      dsimp only
      try rw [hdp]
      rw [hD']
      simp only [tpRes, dpRes]
      iframe
      ipureintro
      refine ⟨⟨(logOk_m _ X.A _ _ _ hm).2 hlo, hlc, ?_, ?_, by rw [hc]; exact hci, by simpa using hgrp⟩, by simp, by simp, by simp, by simp⟩
      · unfold voteMatches at hvm ⊢
        rw [gprot.lookup_ins, if_neg (by decide)]
        obtain ⟨h1, h2⟩ := hvm
        refine ⟨h1, ?_⟩
        rcases h2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by simp only; simp only [pendPre] at hpre; omega))
        · exact Or.inr (Or.inr h)
      · unfold termDurOk
        rw [gprot.lookup_ins, if_pos rfl]
        simp only [Option.getD_some, termPendVal]
        exact Or.inl ⟨trivial, ht⟩
    | elect =>
      iunfold tpRes at Hh
      imod (gprot.imgSet_upd γ _ hEN.2 i s mi mc (s.term + 1) mi.sc (Nat.le_succ _)) $$ [HI Ho Hq Hqc] with ⟨Ho, Hq, Hqc, -⟩
      · iframe #; try iframe
      imod (gprot.electTerm_upd γ _ hEN.2 i s { mi with ub := s.term + 1, sc := mi.sc } (Nat.le_refl _))
        $$ [HI Ho Htc Hh Hq] with ⟨Ho, Htc, -, -, -, -, -, Hq⟩
      · iframe #; try iframe
      imod Hicl $$ %_ Hqc with -
      ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
      · iexists _; iexact Hq

      imod (gprot.srvOwn_facts γ _ hE i { s with term := s.term + 1 }) $$ [HI Ho] with ⟨Ho, -, %hf⟩
      · iframe #; try iframe
      have ht : uint.nat (W64 (s.term + 1)) = s.term + 1 := by have := hf.2.2.2.2.2.1; simp only at this; word
      imodintro
      iexists ({ X with s := { s with term := s.term + 1 }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
      iunfold deadCore
      dsimp only
      try rw [hdp]
      rw [hD']
      simp only [tpRes, dpRes]
      iframe
      ipureintro
      refine ⟨⟨(logOk_m _ X.A _ _ _ hm).2 hlo, hlc, ?_, ?_, by rw [hc]; exact hci, by simpa using hgrp⟩, by simp, by simp, by simp, by simp⟩
      · unfold voteMatches at hvm ⊢
        rw [gprot.lookup_ins, if_neg (by decide)]
        obtain ⟨h1, h2⟩ := hvm
        refine ⟨h1, ?_⟩
        rcases h2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by simp only; omega))
        · exact Or.inr (Or.inr h)
      · unfold termDurOk
        rw [gprot.lookup_ins, if_pos rfl]
        simp only [Option.getD_some, termPendVal]
        exact Or.inl ⟨trivial, ht⟩
  | fstore prev pt ents lci j lc snd =>
    simp only [pendDp] at hdp
    rw [hdp] at hgrp ⊢
    obtain ⟨hm, hc, hD'⟩ := hst
    iunfold pendHyps at Hh
    icases Hh with #Hae
    obtain ⟨hpm, hmu, hcase, hlcv⟩ := hpre
    have hlog := logOk_fstore _ X.A s.log ents X.lo prev j j hlo (Nat.le_refl _) (fun m h1 h2 => by omega) hcase
      (fun hfx hne => by
        rcases hcase with ⟨_, hlen⟩ | ⟨hj, _⟩
        · have := hlL hdp hfx; omega
        · subst hj; simp at hne)
    have hlog' : logOk rc.fx (LogAbs.mk A'.m X.A.hi X.A.staged A'.ci) (s.log ++ ents.drop j) X.lo :=
      (logOk_m _ (X.A.store (prev + j + 1) (ents.drop j)) _ _ _ (by rw [hm]; rfl)).2 hlog
    have hpmm : prevMatch (s.log ++ ents.drop j) prev pt ∧
        matchedUpTo (s.log ++ ents.drop j) prev ents ents.length := by
      rcases hcase with ⟨hjl, hlen⟩ | ⟨hj, hlen⟩
      · exact crash_matched_store s.log prev pt ents j hpm hmu hlen (by omega)
      · subst hj; rw [List.drop_length, List.append_nil]; exact ⟨hpm, hmu⟩
    obtain ⟨hpm', hmu'⟩ := hpmm
    ihave Hol : |={E \ ↑N}=> (srvOwn γ i { s with log := s.log ++ ents.drop j } ∗
        logCouple γ i (s.log ++ ents.drop j)) ∗ (∃ m1 : Img, imgQ γ i m1) ∗ (∃ m2 : Img, imgQ γ i m2) $$ [Ho Hlc Hq Hqc]
    · rcases hcase with ⟨hjl, hlen⟩ | ⟨hj, hlen⟩
      · imod (gprot.followerStore_upd γ _ hEN.2 i s prev pt ents lci j ⟨hpm, hmu, hjl, hlen⟩ mi mc)
          $$ [HI Ho Hlc Hae Hq Hqc] with ⟨Ho, Hlc, Hq, Hqc, -⟩
        · iframe #; try iframe
        imodintro
        isplitl [Ho Hlc]; · iframe
        isplitl [Hq]; · iexists _; iexact Hq
        iexists _; iexact Hqc
      · subst hj
        rw [List.drop_length, List.append_nil, show ({ s with log := s.log } : SState) = s from rfl]
        imodintro
        isplitl [Ho Hlc]; · iframe
        isplitl [Hq]; · iexists _; iexact Hq
        iexists _; iexact Hqc
    imod Hol with ⟨⟨Ho, Hlc⟩, Hq, ⟨%m2, Hqc⟩⟩
    imod Hicl $$ %_ Hqc with -
    rcases lc with _ | v
    · imodintro
      iexists ({ X with s := { s with log := s.log ++ ents.drop j }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
      iunfold deadCore
      dsimp only
      try rw [hdp]
      rw [hD']
      simp only [tpRes, dpRes]
      iframe
      ipureintro
      refine ⟨⟨hlog', hlc, hvm, htd, ?_, by simpa using And.intro (q2_step X.lo X.lat X.pend none s.log (s.log ++ ents.drop j) s.dur.1 (s.dur.1) (Nat.le_refl _) (fun x st _ h => prevMatch_append _ _ _ _ h) hgrp.1) hgrp.2⟩, by simp, by simp, by simp, by simp⟩
      · rw [hc, hg]; exact hwp.1 rfl
    · obtain ⟨hv1, hv2⟩ := hlcv v rfl
      imod (gprot.learnCommitFollower γ _ hE i { s with log := s.log ++ ents.drop j } prev pt ents lci v
        ⟨hpm', hmu', hv1, hv2⟩) $$ [HI Ho Hdv Hae] with ⟨%d, Ho, Hdv, -, %hd⟩
      · iframe #; try iframe
      dsimp only at hd
      imodintro
      iexists ({ X with s := { s with log := s.log ++ ents.drop j, dur := d }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', tp := none })
      iunfold deadCore
      dsimp only
      try rw [hdp]
      rw [hD']
      simp only [tpRes, dpRes]
      iframe
      ipureintro
      refine ⟨⟨hlog', hlc, hvm, htd, ?_, by simpa using And.intro (q2_step X.lo X.lat X.pend none s.log (s.log ++ ents.drop j) s.dur.1 (d.1) (by omega) (fun x st _ h => prevMatch_append _ _ _ _ h) hgrp.1) hgrp.2⟩, by simp, by simp, by simp, by simp⟩
      · rw [hc, hg]; have := hwp.2 v rfl; omega
  | discard d =>
    simp only [pendDp] at hdp
    obtain ⟨hm, hc, hD'⟩ := hst
    iunfold pendHyps at Hh
    icases Hh with ⟨#Hae, #Hl⟩
    rw [hdp] at hgrp ⊢
    obtain ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩ := hgrp
    obtain ⟨m, b, hlat, hmi, hmt⟩ := hq5b d rfl
    imod (gprot.srvOwn_durLb γ _ hEN.2 i s) $$ [HI Ho] with ⟨Ho, #Hdl0⟩
    · iframe #; try iframe
    imod (gprot.installDiscard_upd γ _ hEN.2 i s d.x d.st d.ℓ hpre.1 hpre.2.1 hpre.2.2 mi mc) $$ [HI Ho Hlc Hdv Hae Hl Hq Hqc]
      with ⟨%L', %dd, Ho, Hlc, Hdv, #Hlbx, %hL, -, Hq, Hqc, -⟩
    · iframe #; try iframe
    imod Hicl $$ %_ Hqc with -
    ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
    · iexists _; iexact Hq

    ihave %hmono := gprot.durView_lb γ i _ dd.1 s.dur.1 $$ [Hdv Hdl0]
    · iframe #; try iframe
    ihave Hnl : latestDur γ rc i X.lat none none $$ [Hlat]
    · unfold latestDur
      icases Hlat with ⟨Hlok, -⟩
      iframe Hlok
      dsimp only
      iright; iexists m, b
      isplitl []
      · ipureintro; exact hlat
      ileft; rw [hmi]; iframe Hlbx; ipureintro; rfl
    imodintro
    iexists ({ X with s := { s with log := L', dur := dd }, A := LogAbs.mk A'.m X.A.hi X.A.staged A'.ci, D := D', lo := d.x + 1, c := d.x, pend := none, dp := none, tp := none })
    iunfold deadCore
    dsimp only
    rw [hD']
    simp only [tpRes, dpRes]
    iframe
    ipureintro
    refine ⟨⟨?_, by omega, hvm, htd, by rw [hc]; exact Nat.le_trans hci hmono,
      ⟨⟨fun d' h => (by cases h), fun x st id h => (by cases h), ?_⟩, fun d' h => (by cases h), by simp,
        fun d' h => (by cases h)⟩⟩, by simp, by simp, by simp, by simp⟩
    · unfold logOk
      rw [hm]
      refine ⟨?_, ?_, ?_⟩
      · intro k e h; simp at h
      · intro k h1 h2; omega
      · intro _ k e h; simp at h
    · rw [hlat]; simp only [latIdxD]; omega

/-- (hraft_robust lo, r6x R7) **A surviving `LastVoteCand` write** (the vote's first, `persistVote`): its
window's quarter view agrees with the dead state's, which had not voted in its term, so the dead state over the
image with the new candidate keeps `voteMatches` (no step fires). -/
theorem dead_voteCandV (X : SrvDur) (v : Option DiscPend) (vb : List w8) :
    deadCore γ rc i X ∗ ghostVar rc.dur.sv (1 : Qp).half (X.s, X.tp, v) ∗
      stWin γ rc i (.set (go!"LastVoteCand" : List w8) vb) ⊢
      ∃ X' : SrvDur, deadCore γ rc i X' ∗
        ⌜X'.lat = X.lat ∧ X'.A = X.A ∧ X'.D = { X.D with bytes := X.D.bytes.insert (go!"LastVoteCand" : List w8) vb }⌝ := by
  iintro ⟨Hc, Hsv, HW⟩
  iunfold stWin at HW
  icases HW with (⟨%s', %p', %hok, -⟩ | ⟨%vb', %s', %hop, Hq, -⟩ | ⟨%kb, %v, %D', %g', %hop, -⟩)
  · exfalso
    rcases p' with _ | _ | _ | _ | _ | _ | (_ | _) <;> simp [pendStOk] at hok
  rotate_left
  · exfalso; cases hop.1
  unfold srvVq
  icombine Hsv Hq gives %h1
  have e1 := h1.2
  simp only [Prod.mk.injEq] at e1
  obtain ⟨hs, -, -⟩ := e1
  have hv : X.s.vterm < X.s.term := by rw [hs]; exact hop.2
  iunfold deadCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp⟩
  iexists ({ X with D := { X.D with bytes := X.D.bytes.insert (go!"LastVoteCand" : List w8) vb } })
  isplitl
  · iunfold deadCore
    dsimp only
    iframe
    ipureintro
    obtain ⟨hlo, hlc, hvm, htd, hrest⟩ := Hp
    refine ⟨hlo, hlc, ?_, htd, hrest⟩
    unfold voteMatches at hvm ⊢
    exact ⟨hvm.1, Or.inr (Or.inl hv)⟩
  ipureintro; exact ⟨rfl, rfl, rfl⟩

/-- (hraft_robust lo, r6x R7) `dead_voteCandV` from `srvDead`. -/
theorem dead_voteCand (X : SrvDur) (vb : List w8) :
    srvDead γ rc i X ∗ stWin γ rc i (.set (go!"LastVoteCand" : List w8) vb) ⊢
      ∃ X' : SrvDur, deadCore γ rc i X' ∗
        ⌜X'.lat = X.lat ∧ X'.A = X.A ∧ X'.D = { X.D with bytes := X.D.bytes.insert (go!"LastVoteCand" : List w8) vb }⌝ := by
  unfold srvDead
  iintro ⟨⟨Hc, Hsv, -, -⟩, HW⟩
  iapply dead_voteCandV γ rc i X X.dp vb
  iframe Hc Hsv HW

/-- (R2) No window survived: the dead state as is. -/
theorem srvDead_deadCore (X : SrvDur) : srvDead γ rc i X ⊢ deadCore γ rc i X := by
  unfold srvDead
  iintro ⟨H, -, -, -⟩
  iexact H

/-- (hraft_robust dsc) With an exact `FirstIndex`'s `logOk` (every stored key in `max lo 1..|L|`), deleting a
range from at most `max lo 1` to at least `|L|` empties the store. -/
theorem del_empty_of_logOk (A : LogAbs) (L : RLog) (lo mn mx : Nat) (h : logOk true A L lo)
    (hmn : mn ≤ 1 ∨ mn ≤ lo) (hmx : L.length ≤ mx) : LogAbs.del A.m mn mx = ∅ := by
  apply GMap.ext
  intro k
  rw [crash_lookup_del, GMap.lookup_empty]
  split
  · rfl
  · rename_i hr
    rcases hk : A.m.lookup k with _ | e
    · rfl
    · have he := h.1 k e hk
      have h1 := gprot.ent_pos he
      have h2 := gprot.ent_le_length he
      have h3 := h.2.2 rfl k e hk
      exact absurd ⟨by omega, by omega⟩ hr

/-- (hraft_robust dsc) `deadCore`'s log coupling, keeping it. -/
theorem deadCore_logOk (X : SrvDur) :
    deadCore γ rc i X ⊢ deadCore γ rc i X ∗ ⌜logOk rc.fx X.A X.s.log X.lo⌝ := by
  iintro Hc
  iunfold deadCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp⟩
  isplitl
  · iunfold deadCore; iframe; ipureintro; exact Hp
  · ipureintro; exact Hp.1

open Iris.MonoNat in
private theorem dsc_auth_lb_le (γn : GName) (q : Qp) (n m : Nat) :
    monoNatAuthOwn (GF := GF) γn q n ∗ monoNatLbOwn γn m ⊢ monoNatAuthOwn γn q n ∗ ⌜m ≤ n⌝ := by
  unfold monoNatAuthOwn monoNatLbOwn
  iintro ⟨H1, #H2⟩
  icombine H1 H2 gives %Hvalid
  iframe H1
  ipureintro; exact ((both_dfrac_valid _ _ _).mp Hvalid).2

/-- (hraft_robust dsc, r6 compact_scaffold) **A surviving compaction's start is below every stored key** (with an
exact `FirstIndex`, `rc.fx = true`): `logWin`'s compaction disjunct bounds `mn` by `max lo 1` (`loLb`), the `lo`
authority (`srvDead`'s, or `dead_snapfire`'s install case) bounds it by `X.lo`, and every stored key is in
`max X.lo 1..` (`deadCore`'s `logOk`). -/
theorem dead_compact_lo (X : SrvDur) (mn : Nat) (hfx : rc.fx = true) :
    deadCore γ rc i X ∗ monoNatAuthOwn rc.dur.lo 1 X.lo ∗ (⌜rc.fx = false⌝ ∨ ⌜mn ≤ 1⌝ ∨ loLb rc mn) ⊢
      deadCore γ rc i X ∗ monoNatAuthOwn rc.dur.lo 1 X.lo ∗ ⌜∀ k e, X.A.m.lookup k = some e → mn ≤ k⌝ := by
  iintro ⟨Hc, Hloa, Hmn⟩
  ihave ⟨Hc, %hlog⟩ := deadCore_logOk γ rc i X $$ Hc
  rw [hfx] at hlog
  icases Hmn with (%hf | %h | #Hlb)
  · rw [hfx] at hf; cases hf
  · iframe Hc Hloa
    ipureintro
    intro k e hk
    have := gprot.ent_pos (hlog.1 k e hk)
    omega
  · unfold loLb
    ihave ⟨Hloa, %h⟩ := dsc_auth_lb_le rc.dur.lo 1 X.lo mn $$ [$Hloa $Hlb]
    iframe Hc Hloa
    ipureintro
    intro k e hk
    have := hlog.2.2 rfl k e hk
    omega

/-- (hraft_robust dsc, r6x R6) **A surviving discard empties the store** (with an exact `FirstIndex`,
`rc.fx = true`): the window of a main-goroutine log write `op` firing `p` at `s` (`logWin`'s first disjunct:
`pendLogOk`, `discLo`, `winRes`) over the dead state `X`: if `p` is a discard, `op` deletes `mn..mx` and the
image `LogAbs.del X.A.m mn mx` is empty (the window's view is `X.s`; `discLo` bounds the range by `|X.s.log|`
and `max X.lo 1`, `srvDead`'s `lo` authority; every stored key is in between, `logOk`). For `dead_fire`'s
`pendStoreOk (.discard _)`. -/
theorem dead_discard_empty (X : SrvDur) (s : SState) (p : Pend) (op : LogOp) (hfx : rc.fx = true)
    (hp : pendLogOk s p op) :
    srvDead γ rc i X ∗ winRes γ rc i s p ∗ discLo rc s p op ⊢
      srvDead γ rc i X ∗ winRes γ rc i s p ∗
        ⌜∀ d, p = .discard d → ∃ mn mx, op = .del true mn mx ∧ LogAbs.del X.A.m mn mx = ∅⌝ := by
  cases p
  case discard d =>
    obtain ⟨mn, mx, rfl⟩ := hp
    iintro ⟨Hd, HW, Hdl⟩
    iunfold discLo at Hdl
    icases Hdl with ⟨-, (%hf | ⟨%hmx, Hmn⟩)⟩
    · rw [hfx] at hf; cases hf
    unfold srvDead winRes
    icases Hd with ⟨Hc, Hsv, Hst, Hloa⟩
    icases HW with ⟨Hpw, Hq, Hrest⟩
    unfold srvVPq
    icombine Hsv Hq gives %h1
    have e1 := h1.2
    simp only [Prod.mk.injEq] at e1
    obtain ⟨hs, -, -⟩ := e1
    ihave ⟨Hc, %hlog⟩ := deadCore_logOk γ rc i X $$ Hc
    rw [hfx] at hlog
    ihave ⟨Hloa, %hmn⟩ : monoNatAuthOwn rc.dur.lo 1 X.lo ∗ ⌜mn ≤ 1 ∨ mn ≤ X.lo⌝ $$ [Hloa Hmn]
    · icases Hmn with (%h | #Hlb)
      · iframe Hloa; ipureintro; exact Or.inl h
      · unfold loLb
        ihave ⟨Hloa, %h⟩ := dsc_auth_lb_le rc.dur.lo 1 X.lo mn $$ [$Hloa $Hlb]
        iframe Hloa; ipureintro; exact Or.inr h
    iframe Hc Hsv Hst Hloa Hpw Hq Hrest
    ipureintro
    intro d' _
    refine ⟨mn, mx, rfl, del_empty_of_logOk X.A X.s.log X.lo mn mx hlog hmn ?_⟩
    rw [hs]; exact hmx
  all_goals
    iintro ⟨Hd, HW, -⟩
    iframe Hd HW
    ipureintro
    intro d hd
    cases hd

/-- (R2) **The next generation's vacant state**, from the dead state and the store authorities of
the next generation's handles `rc'` at the surviving image (the same entries and written commit
index; the staged index durable, `0` after a reopen): the pending term step fired
(`setTerm_upd`/`electTerm_upd` from `tpRes`), the pending install record dropped (its `snapFollow`
kept), and the commit index reset (`setCidx_upd … 0`, the atomic being volatile). A pending discard
is kept (`dp`, for `NewRaft`'s fix 2), unless the term step changed the term (then dropped). -/
theorem dead_vacant {E : CoPset} (hE : ↑gprotN ⊆ E) (N : Namespace) (hEN : ↑N ⊆ E ∧ ↑gprotN ⊆ E \ ↑N)
    (rc' : RCtx GF) (X : SrvDur) (A' : LogAbs) (D' : StableAbs) (lat' : SnapLatest)
    (h : A'.m = X.A.m ∧ A'.ci = X.A.ci ∧ uint.nat A'.staged ≤ X.s.dur.1 ∧ D' = X.D ∧
      lat' = X.lat ∧ rc'.snapP = rc.snapP) (hfx : rc'.fx = rc.fx) :
    Inv γ ∗ imgFree γ N i ∗ deadCore γ rc i X ∗ rc'.ownL A' ∗ rc'.ownS D' ∗ rc'.ownSS lat' ⊢ |={E}=>
      ∃ X' : SrvDur, srvVacant γ rc' i X' ∗
        ⌜X'.s.cidx = 0 ∧ X'.tp = none ∧ X'.A = A' ∧ X'.D = D' ∧ X'.lat = lat' ∧
          X'.s.log = X.s.log ∧ X'.s.dur = X.s.dur ∧ X'.dp = X.dp⌝ := by
  obtain ⟨hAm, hAci, hstg, hD', hlat', hsnap⟩ := h
  iintro ⟨#HI, #HF, Hc, HL, HS, HSS⟩
  iunfold deadCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, %Hp, Hlat, Htp, Hdp, ⟨%m, Hq⟩⟩
  obtain ⟨hlo, hlc, hvm, htd, hci, ⟨⟨hdl, hpd, hll⟩, hcd, hq5a, hq5b⟩⟩ := Hp
  -- (#68 H2b, hook R9) the image's stored term set to the store's
  imod (gprot.srvOwn_durLb γ _ hE i X.s) $$ [HI Ho] with ⟨Ho, #Hdd⟩
  · iframe #; try iframe
  imod (img_resync γ i N hEN X.s m (curTermD X.D) m.sc (termDurOk_le _ _ _ htd)) $$ [HI HF Ho Hq] with ⟨Ho, Hq⟩
  · iframe #; iframe
  -- the pending term step
  ihave Hs1 : |={E}=> ∃ s1 : SState, srvOwn γ i s1 ∗ termCouple γ i s1.term ∗
      ⌜s1.log = X.s.log ∧ s1.dur = X.s.dur ∧ s1.cidx = X.s.cidx ∧ s1.vterm = X.s.vterm ∧
        s1.vcand = X.s.vcand ∧ X.s.term ≤ s1.term ∧ termDurOk X.D s1 none ∧
        (X.dp ≠ none → s1.term = X.s.term)⌝ ∗ imgQ γ i { m with ub := curTermD X.D, sc := m.sc } $$ [Ho Htc Htp Hq]
  · rcases htpX : X.tp with _ | (t | _)
    · try rw [htpX] at htd
      imodintro
      iexists X.s
      iframe
      ipureintro
      exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, htd, fun _ => rfl⟩
    · try rw [htpX] at htd
      try rw [htpX] at hq5a
      try rw [htpX]
      unfold termDurOk at htd
      rcases htd with ⟨h1, _⟩ | ⟨t', h1, h2, h3⟩ | ⟨h1, _⟩
      · cases h1
      · have ht : t = t' := TermPend.set.inj (Option.some.inj h1)
        subst ht
        iunfold tpRes at Htp
        imod (gprot.setTerm_upd γ _ hE i X.s t h3 { m with ub := curTermD X.D, sc := m.sc } (Nat.le_of_eq h2.symm))
          $$ [HI Ho Htc Htp Hq] with ⟨Ho, Htc, -, Hq⟩
        · iframe #; try iframe
        imodintro
        iexists { X.s with term := t }
        iframe
        ipureintro
        refine ⟨rfl, rfl, rfl, rfl, rfl, h3, Or.inl ⟨rfl, h2⟩, fun hne => ?_⟩
        rcases hq5a with h | h
        · cases h
        · exact absurd h hne
      · cases h1
    · try rw [htpX] at htd
      try rw [htpX] at hq5a
      try rw [htpX]
      unfold termDurOk at htd
      rcases htd with ⟨h1, _⟩ | ⟨t', h1, h2, h3⟩ | ⟨h1, h2⟩
      · cases h1
      · cases h1
      · iunfold tpRes at Htp
        imod (gprot.electTerm_upd γ _ hE i X.s { m with ub := curTermD X.D, sc := m.sc } (Nat.le_of_eq h2.symm))
          $$ [HI Ho Htc Htp Hq] with ⟨Ho, Htc, -, -, -, -, -, Hq⟩
        · iframe #; try iframe
        imodintro
        iexists { X.s with term := X.s.term + 1 }
        iframe
        ipureintro
        refine ⟨rfl, rfl, rfl, rfl, rfl, by simp only; omega, Or.inl ⟨rfl, h2⟩, fun hne => ?_⟩
        rcases hq5a with h | h
        · cases h
        · exact absurd h hne
  imod Hs1 with ⟨%s1, Ho, Htc, %hs1, Hq⟩
  ihave Hq : iprop(∃ m : Img, imgQ γ i m) $$ [Hq]
  · iexists _; iexact Hq
  obtain ⟨hl1, hd1, hc1, hv1, hvc1, hle1, htd1, hdp1⟩ := hs1
  -- the commit index reset (the atomic is volatile)
  rw [← hc1]
  imod (gprot.setCidx_upd γ _ hE i s1 0 (Nat.zero_le _)) $$ [HI Ho Hcc] with ⟨Ho, Hcc⟩
  · iframe #; try iframe
  -- the snapshot store's part, without the dead generation's `lastApplied`
  ihave Hlv : latestDurV γ rc' i lat' X.dp $$ [Hlat]
  · unfold latestDur latestDurV
    rw [hlat', latestOk_snapP γ rc rc' X.lat hsnap]
    icases Hlat with ⟨Hlok, Hbr⟩
    iframe Hlok
    rcases hpX : X.pend with _ | ⟨x, st, id⟩
    · try rw [hpX]
      icases Hbr with (%hn | ⟨%m, %b, %hl, (⟨#Hdl, %hdn⟩ | ⟨#Hsf, %hdpd, -⟩)⟩)
      · ileft; ipureintro; exact hn
      · iright; iexists m, b; isplitl []; · ipureintro; exact hl
        ileft; iframe Hdl; ipureintro; exact hdn
      · iright; iexists m, b; isplitl []; · ipureintro; exact hl
        iright; iframe Hsf; ipureintro; exact hdpd
    · try rw [hpX]
      icases Hbr with ⟨%m, %b, %a, %hl, #Hsf, -⟩
      obtain ⟨hl1, hid, hx, hst, -⟩ := hl
      iright; iexists m, b; isplitl []; · ipureintro; exact hl1
      rcases hpd x st id hpX with ⟨ℓ, hℓ⟩ | ⟨hpm, hxd⟩
      · iright
        rw [hx, hst]
        iframe Hsf
        ipureintro
        exact ⟨ℓ, by rw [hℓ]⟩
      · rcases hdpX : X.dp with _ | d'
        · ileft
          rw [hx]
          ihave #Hx := gprot.durLb_mono γ i _ x hxd $$ Hdd
          iframe Hx
          ipureintro; rfl
        · obtain ⟨m', b', hl', hm1, hm2⟩ := hq5b d' hdpX
          have hl2 := hl1.symm.trans hl'
          simp only [Option.some.injEq, Prod.mk.injEq] at hl2
          obtain ⟨rfl, rfl⟩ := hl2
          iright
          rw [hx, hst]
          iframe Hsf
          ipureintro
          refine ⟨d'.ℓ, ?_⟩
          rcases d' with ⟨dx, dst, dl⟩
          simp only at hm1 hm2 ⊢
          rw [← hm1, ← hm2, hx, hst]
  ihave Hdp' : dpRes γ i { s1 with cidx := 0 } X.dp $$ [Hdp]
  · rcases hdpX : X.dp with _ | d
    · simp only [dpRes]; itrivial
    · try rw [hdpX]
      have ht1 : s1.term = X.s.term := hdp1 (by rw [hdpX]; simp)
      unfold dpRes
      dsimp only
      rw [ht1, hl1]
      iexact Hdp
  ihave Htp' : tpRes γ (none : Option TermPend) $$ []
  · simp only [tpRes]; itrivial
  imodintro
  iexists ({ X with s := { s1 with cidx := 0 }, A := A', D := D', lat := lat', pend := none, tp := none })
  unfold srvVacant
  dsimp only
  rw [hd1, hl1]
  iframe
  ipureintro
  refine ⟨⟨(logOk_m _ X.A A' _ _ hAm).2 (by rw [hfx]; exact hlo), hlc, ?_, ?_, by rw [hAci]; exact hci,
    hstg, rfl, ⟨⟨hdl, fun x st id h => (by cases h), by rw [hlat']; exact hll⟩, hcd,
      Or.inl rfl, by rw [hlat']; exact hq5b⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hD']
    unfold voteMatches at hvm ⊢
    obtain ⟨h1, h2⟩ := hvm
    refine ⟨by rw [hv1]; exact h1, ?_⟩
    rcases h2 with h | h | h
    · exact Or.inl (by rw [hv1]; exact h)
    · exact Or.inr (Or.inl (by simp only; rw [hv1]; omega))
    · exact Or.inr (Or.inr (by rw [hvc1]; exact h))
  · rw [hD']
    unfold termDurOk at htd1 ⊢
    exact htd1

end dead

/-! ## The answer's `done` (#68 H2b, R5) -/

/-- (#68 H2b, R5) **The response's freshness in raft's terms**, over the main goroutine's state `s` at
`Respond`: the response's term is `s.term` (a pre-vote's may be its request's newer term); an append's
success is of the request's term with the log matching it (`prevMatch`, `matchedUpTo` of all its entries);
a granted vote is of the request's term, the vote recorded for the candidate. -/
def respFreshS (m : NetMsg) (ok : Bool) (rt : Nat) (s : SState) : Prop :=
  match m with
  | .ae _ T prev pt ents _ => rt = s.term ∧
      (ok = true → rt = T ∧ prevMatch s.log prev pt ∧ matchedUpTo s.log prev ents ents.length)
  | .rv c T _ _ => rt = s.term ∧ (ok = true → rt = T ∧ s.vterm = T ∧ s.vcand = c)
  | .pv _ T li lt _ => (rt = s.term ∨ (rt = T ∧ s.term < T)) ∧ (ok = true → s.term ≤ T ∧ upToDate li lt s.log)
  | .tn _ => True
  | .is _ _ _ _ => rt = s.term

omit hRB in
/-- (#68 H2b, R5) The freshness in raft's terms gives it in the stores' terms (`respFresh`), through the
crash state's couplings: the log store holds only entries of the log (`logOk`), the stable store holds the
term and the vote (`termDurOk`, `voteMatches`). -/
theorem respFresh_of (m : NetMsg) (ok : Bool) (rt : Nat) (s : SState) (fx : Bool) (A : LogAbs) (B : StableAbs)
    (lo : Nat) (hf : respFreshS m ok rt s) (hlo : logOk fx A s.log lo) (hvm : voteMatches B s)
    (htd : termDurOk B s none) : respFresh m ok rt A B := by
  have hct : stCurTerm B = s.term := by
    dsimp only [termDurOk] at htd
    rcases htd with ⟨-, h⟩ | ⟨t, h, -⟩ | ⟨h, -⟩
    · exact h
    · cases h
    · cases h
  have hent : ∀ k e, A.m.lookup k = some e → termAt s.log k = e.term := fun k e h => by
    simp only [termAt, hlo.1 k e h]
  rcases m with ⟨snd, T, prev, pt, ents, lci⟩ | ⟨c, T, li, lt⟩ | ⟨c, T, li, lt, ep⟩ | ⟨c⟩ | ⟨snd, T, x, st⟩
  · dsimp only [respFreshS] at hf
    dsimp only [respFresh]
    obtain ⟨hrt, hok⟩ := hf
    refine ⟨hct.trans hrt.symm, fun h => ?_⟩
    obtain ⟨hT, hpm, hmu⟩ := hok h
    refine ⟨hT, fun e hp he => ?_, fun k e hk he => ?_⟩
    · rcases hpm with h0 | ⟨-, h1⟩
      · exact absurd h0 hp
      · rw [← hent _ _ he, h1]
    · rw [← hent _ _ he]; exact (hmu.2 k hk).2
  · dsimp only [respFreshS] at hf
    dsimp only [respFresh]
    obtain ⟨hrt, hok⟩ := hf
    refine ⟨hct.trans hrt.symm, fun h => ?_⟩
    obtain ⟨hT, hvt, hvc⟩ := hok h
    refine ⟨hT, hvm.1.trans hvt, ?_⟩
    rcases hvm.2 with h0 | h0 | h0
    · left; omega
    · omega
    · right; rw [h0, hvc]
  · dsimp only [respFreshS] at hf
    dsimp only [respFresh]
    rcases hf.1 with h | ⟨h1, h2⟩
    · left; omega
    · right; exact ⟨h1, by omega⟩
  · dsimp only [respFresh]
  · dsimp only [respFreshS] at hf
    dsimp only [respFresh]
    exact hct.trans hf.symm

omit hRB in
/-- (#68 H2b, helper fm: C2') The freshness in raft's terms gives it over raft's quarter of its image `im`
(`respFreshImg`), through the image's couplings (`imgQ_peek`: its log and vote term are raft's; `imgDur`: its
stored term and candidate are the stable store's) and the stores' freshness (`respFresh`: the stored candidate). -/
theorem respFreshImg_of (m : NetMsg) (ok : Bool) (rt : Nat) (s : SState) (A : LogAbs) (B : StableAbs) (im : Img)
    (hf : respFreshS m ok rt s) (hfr : respFresh m ok rt A B) (hl : im.log = s.log) (hv : im.vterm = s.vterm)
    (hub : im.ub = curTermD B) (hsc : im.sc = candD B) (htd : termDurOk B s none) : respFreshImg m ok rt im := by
  have hct : im.ub = s.term := by
    rw [hub]
    dsimp only [termDurOk] at htd
    rcases htd with ⟨-, h⟩ | ⟨t, h, -⟩ | ⟨h, -⟩
    · exact h
    · cases h
    · cases h
  rcases m with ⟨snd, T, prev, pt, ents, lci⟩ | ⟨c, T, li, lt⟩ | ⟨c, T, li, lt, ep⟩ | ⟨c⟩ | ⟨snd, T, x, st⟩
  · dsimp only [respFreshS] at hf
    dsimp only [respFreshImg]
    rw [hct, hl]
    exact hf
  · dsimp only [respFreshS] at hf
    dsimp only [respFresh] at hfr
    dsimp only [respFreshImg]
    obtain ⟨hrt, hok⟩ := hf
    refine ⟨hct.trans hrt.symm |>.symm, fun h => ?_⟩
    obtain ⟨hT, hvt, -⟩ := hok h
    obtain ⟨-, -, hc⟩ := hfr.2 h
    refine ⟨hT, hv.trans hvt, ?_⟩
    rcases hc with h0 | h0
    · left; exact h0
    · right; rw [hsc]; unfold candD; rw [h0]; rfl
  · dsimp only [respFreshS] at hf
    dsimp only [respFreshImg]
    rw [hct, hl]; exact hf
  · dsimp only [respFreshImg]
  · dsimp only [respFreshS] at hf
    dsimp only [respFreshImg]
    rw [hct]; exact hf

/-- (#68 H2b, R5; helper fm: C2', C3'') **The answer's `done`**, at `Respond`: the main goroutine opens
`srvDurInv` (with a crash token), its view `srvV rc s` agreeing with the crash state, peeks at its image
quarter (`imgQ_peek`), and fires the client's law (`respLaw`) on the request's flight token and its channel's
token, with the stores' client halves and their freshness (`respFresh_of`), the image quarter and the freshness
over it (`respFreshImg_of`), and half of its pending-write record at `none`, which the client keeps until the
answer is sent: the wand returned gives it back for the channel's producer token at the value sent. -/
theorem respFire (m : NetMsg) (ok : Bool) (rt : Nat) (s : SState) (γc : SpscNames) (hlaw : respLaw γ rc i)
    (hf : respFreshS m ok rt s) {st : w32} {b : Bool} :
    srvDurInv γ rc i ∗ gprot.Inv γ ∗ srvV rc s ∗ rc.hk.net.flight i m ∗ rc.hk.net.chan i m γc ∗
      ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half.half st ∗
      tnArg rc.hk i m b ⊢
    |NC={⊤}=> srvV rc s ∗ rc.hk.net.done i m γc ok rt ∗ tnArgR rc.hk i m ∗
      (∀ r : RPCResponse, spscProducer γc [r] ={⊤}=∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
        ghostVar rc.dur.role (1 : Qp).half.half st ∗ tnRet rc.hk i m) := by
  iintro ⟨#Hd, #HI, Hv, Hfl, Hch, Hpw, Hro, Htn⟩ Hnc
  ihave #Htie := srvDurInv_tie γ rc i $$ Hd
  imod (durOpen γ rc i (E := ⊤) (fun _ _ => CoPset.mem_full)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  ihave ⟨Hc, Hv, %Hag⟩ := durCore_srvVP_agree γ rc i X s none none $$ [Hc Hv]
  · iframe Hc; unfold srvV srvVP; iexact Hv
  ihave Hv : srvV rc s $$ [Hv]
  · unfold srvV srvVP; iexact Hv
  obtain ⟨hs, htp, -⟩ := Hag
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hll0, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%im, Hq, %him⟩
  imod (gprot.imgQ_peek γ _ crash_gprot_not_dur i X.s im) $$ [HI Ho Hq] with ⟨Ho, Hq, %hpk⟩
  · iframe HI Ho Hq
  have hfr : respFresh m ok rt X.A X.D := by
    obtain ⟨hlo, -, hvm, htd, -⟩ := Hp
    rw [hs] at hlo hvm
    rw [hs, htp] at htd
    exact respFresh_of m ok rt s rc.fx X.A X.D X.lo hf hlo hvm htd
  have hfi : respFreshImg m ok rt im := by
    obtain ⟨-, -, -, htd, -⟩ := Hp
    rw [htp] at htd
    rw [← hs] at hf
    exact respFreshImg_of m ok rt X.s X.A X.D im hf hfr hpk.1 hpk.2.1 him.1 him.2 htd
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  -- (#68 H2b, helper hx: X3) the law's mask leaves out the `state` cell too, which this answer does not open
  ihave Hlw := (hlaw m ok rt X.A X.D im γc st b hfr hfi) $$ [Hfl Hch HL HS Hq Hpw Hro Htn]
  · iframe; iexact Htie
  imod (fupd_mask_mono (E1 := (⊤ \ ↑durN) \ ↑stateN) (E2 := ⊤ \ ↑durN) Iris.Std.LawfulSet.diff_subset_left)
    $$ Hlw with ⟨Hdone, HL, HS, Hq, Htn, Hw⟩
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hll0 Hbp Hq] [HL HS HSS Hlat] with -
  · iunfold durCore; iframe; isplitr; · ipureintro; exact Hp
    iunfold imgDur; iexists im; iframe Hq; ipureintro; exact him
  · iunfold durStores; inext; iframe
  imodintro
  iframe

/-- (#68 H2b, helper fm: C3'') `respFire` with the main goroutine's whole pending-write record at `none`: half
of it is lent to the client, the other half kept until the answer is sent (`respSent_pw`). (#68 H2b, helper hk: X2)
And its half of the role: a quarter lent to the client (`roleW`), the other kept, until the send. Not at a
TimeoutNow (`tnArg`: nothing to lend). -/
theorem respFire_pw (m : NetMsg) (ok : Bool) (rt : Nat) (s : SState) (γc : SpscNames) (hlaw : respLaw γ rc i)
    (hf : respFreshS m ok rt s) {st : w32} (hm : ∀ c, m ≠ .tn c := by intro c h; cases h) :
    srvDurInv γ rc i ∗ gprot.Inv γ ∗ srvV rc s ∗ rc.hk.net.flight i m ∗ rc.hk.net.chan i m γc ∗
      ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half st ⊢
    |NC={⊤}=> srvV rc s ∗ rc.hk.net.done i m γc ok rt ∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
      roleW rc st ∗
      (∀ r : RPCResponse, spscProducer γc [r] ={⊤}=∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
        roleW rc st) := by
  iintro ⟨#Hd, #HI, Hv, Hfl, Hch, Hpw, Hro⟩
  ihave ⟨Hpw1, Hpw2⟩ := (ghostVar_split_half rc.dur.pw 1 (none : Option Pend)).1 $$ Hpw
  ihave ⟨Hro1, Hro2⟩ := (ghostVar_split_half rc.dur.role (1 : Qp).half st).1 $$ Hro
  ihave Htn := tnArg_other rc.hk i m false hm
  iintro Hnc
  imod (respFire γ rc i m ok rt s γc hlaw hf) $$ [Hd HI Hv Hfl Hch Hpw2 Hro2 Htn] Hnc with ⟨Hnc, Hv, Hdone, -, Hw⟩
  · iframe Hd HI Hv Hfl Hch Hpw2 Hro2 Htn
  iframe Hnc
  imodintro
  unfold roleW
  iframe
  iintro %r Hp
  imod Hw $$ %r Hp with ⟨Hpw, Hro, -⟩
  imodintro
  iframe

omit hRB in
/-- (#68 H2b, R5; helper fm: C3''; helper hk: X1, X2; helper hx: X3) **A TimeoutNow's answer** (`timeoutNow`, after its
`setState(Candidate)`): the main goroutine opens `srvDurInv` (with a crash token) and the `state` cell, which is settled
at `Candidate` (`durCore_cellObs`: main's half of the role, the cell's quarter and the crash state's), and fires the
client's law (`respLaw`) on the request's flight token and its channel's token (a TimeoutNow's freshness holds of any
stores and image), half of its pending-write record and a quarter of its role, the TimeoutNow token, and the cell's
mirror of the role and `ready` (`tnArg`), all given back but the record's half and the role's quarter, which the wand
returns once the answer is sent; (#68 H2b, helper hz: §12.8.f G1) the token is given back at `true` by the wand too. -/
theorem respFire_tn_pw (r : Loc) (c : SID) (γc : SpscNames) (hlaw : respLaw γ rc i) {b : Bool} :
    srvDurInv γ rc i ∗ stateCell r rc i ∗ rc.hk.net.flight i (.tn c) ∗ rc.hk.net.chan i (.tn c) γc ∗
      ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half stCandidate ∗
      rc.hk.elect.tnSt i b ⊢
    |NC={⊤}=> rc.hk.net.done i (.tn c) γc true 0 ∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
      roleW rc stCandidate ∗
      (∀ r : RPCResponse, spscProducer γc [r] ={⊤}=∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
        roleW rc stCandidate ∗ rc.hk.elect.tnSt i true) := by
  iintro ⟨#Hd, #Hsc, Hfl, Hch, Hpw, Hro, Htn⟩ Hnc
  ihave #Htie := srvDurInv_tie γ rc i $$ Hd
  ihave ⟨Hpw1, Hpw2⟩ := (ghostVar_split_half rc.dur.pw 1 (none : Option Pend)).1 $$ Hpw
  imod (durOpen γ rc i (E := ⊤) (fun _ _ => CoPset.mem_full)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold stateCell at Hsc
  imod (inv_acc (E := ⊤ \ ↑durN) (N := stateN) (by unfold stateN durN; solve_ndisj)) $$ Hsc with ⟨Hi, Hclose⟩
  imod later_exists_except0 $$ Hi with ⟨%y, Hi⟩
  icases Hi with ⟨Hpt, >Hg, Hmr, >%hy, Hob⟩
  imod (durCore_cellObs γ rc i X stCandidate y) $$ [Hc Hro Hg Hob] with ⟨Hc, Hro, Hg, %hyc, Hrdy, Hob⟩
  · iframe
  subst hyc
  ihave ⟨Hro1, Hro2⟩ := (ghostVar_split_half rc.dur.role (1 : Qp).half stCandidate).1 $$ Hro
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hll0, Hbp, Him⟩
  iunfold imgDur at Him
  icases Him with ⟨%im, Hq, %him⟩
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  ihave Htn := (tnArg_tn rc.hk i c b).2 $$ [$Htn $Hmr $Hrdy]
  imod (hlaw (.tn c) true 0 X.A X.D im γc stCandidate b True.intro True.intro)
    $$ [Hfl Hch HL HS Hq Hpw2 Hro2 Htn] with ⟨Hdone, HL, HS, Hq, Htn, Hw⟩
  · iframe; iexact Htie
  ihave ⟨Hmr, Hrdy⟩ := (tnArgR_tn rc.hk i c).1 $$ Htn
  imod Hclose $$ [Hpt Hg Hmr Hrdy Hob] with -
  · inext; iexists stCandidate; iframe; isplitr; · ipureintro; exact hy
    unfold cellObs; ileft; iframe
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hll0 Hbp Hq] [HL HS HSS Hlat] with -
  · iunfold durCore; iframe; isplitr; · ipureintro; exact Hp
    iunfold imgDur; iexists im; iframe Hq; ipureintro; exact him
  · iunfold durStores; inext; iframe
  imodintro
  unfold roleW
  iframe Hnc Hdone Hpw1 Hro1
  -- (#68 H2b, helper hz: §12.8.f G1) the token comes back with the send
  iintro %r Hp
  imod Hw $$ %r Hp with ⟨Hpw, Hro, Htn⟩
  imodintro
  iframe Hpw Hro
  iapply (tnRet_tn rc.hk i c).1 $$ Htn

omit hRB in
/-- (#68 H2b, helper fm: C3'') **After the answer is sent**: the client's wand gives the lent half of the
pending-write record back for the channel's producer token at the value sent (`respSent`), (helper hk: X2) with the
lent quarter of the role. -/
theorem respSent_pwX (γc : SpscNames) (ch : Loc) (P : RPCResponse → IProp GF) (r : RPCResponse) {st : w32}
    (X : IProp GF) :
    ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗ roleW rc st ∗
      (∀ r : RPCResponse, spscProducer γc [r] ={⊤}=∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
        roleW rc st ∗ X) ∗
      respSent γc ch P r ⊢
    |={⊤}=> ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half st ∗ X := by
  iintro ⟨Hpw1, Hro1, Hw, Hs⟩
  unfold respSent
  icases Hs with ⟨-, Hp⟩
  imod Hw $$ %r Hp with ⟨Hpw2, Hro2, HX⟩
  imodintro
  unfold roleW
  iframe HX
  isplitl [Hpw1 Hpw2]
  · iapply (ghostVar_split_half rc.dur.pw 1 (none : Option Pend)).2
    iframe
  · iapply (ghostVar_split_half rc.dur.role (1 : Qp).half st).2
    iframe

omit hRB in
theorem respSent_pw (γc : SpscNames) (ch : Loc) (P : RPCResponse → IProp GF) (r : RPCResponse) {st : w32} :
    ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗ roleW rc st ∗
      (∀ r : RPCResponse, spscProducer γc [r] ={⊤}=∗ ghostVar rc.dur.pw (1 : Qp).half (none : Option Pend) ∗
        roleW rc st) ∗
      respSent γc ch P r ⊢ |={⊤}=> ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half st := by
  iintro ⟨Hpw1, Hro1, Hw, Hs⟩
  imod (respSent_pwX rc γc ch P r iprop(True)) $$ [Hpw1 Hro1 Hw Hs] with ⟨Hpw, Hro, -⟩
  · iframe Hpw1 Hro1 Hs
    iintro %r' Hp
    imod Hw $$ %r' Hp with ⟨Ha, Hb⟩
    imodintro
    iframe
  imodintro
  iframe

omit hRB in
/-- (#68 H2b, helper fm) **A snapshot exists, so the hook `noSnap` is off**: a lower bound `x ≥ 1` of the latest
snapshot's index (`latLb`) against the crash state's (`latLoAuth`) and the snapshot store's `snapNone` (its latest
is `none` under `noSnap`). The compaction's window states it (`logWin`). -/
theorem latLb_noSnap (x : Nat) (hx : 1 ≤ x) :
    srvDurInv γ rc i ∗ snapNone rc.ownSS rc.hk.noSnap ∗ latLb rc x ⊢ |NC={⊤}=> ⌜rc.hk.noSnap = false⌝ := by
  iintro ⟨#Hd, #Hsn, #Hl⟩ Hnc
  imod (durOpen γ rc i (E := ⊤) (fun _ _ => CoPset.mem_full)) $$ Hd Hnc with ⟨Hnc, %X, Hc, Hs, Hcl⟩
  iunfold durCore at Hc
  icases Hc with ⟨Ho, Hdv, Hlc, Htc, Hcc, Hsv, Hst0, Htv, Hcv, %Hp, Hcomp, Hpend, Htp, Hdp, Hll0, Hbp, Him⟩
  iunfold latLoAuth at Hll0
  icases Hll0 with ⟨Hla, Hlo⟩
  ihave %Hv := monoNatLbOwn_valid _ _ _ _ $$ Hla [Hl]
  · unfold latLb; iexact Hl
  iunfold durStores at Hs
  icases Hs with ⟨HL, HS, HSS, Hlat⟩
  ihave HSS : ▷ (rc.ownSS X.lat ∗ ⌜rc.hk.noSnap = true → X.lat = none⌝) $$ [HSS]
  · inext; unfold snapNone; iapply Hsn $$ HSS
  icases HSS with ⟨HSS, >%hlat⟩
  imod Hcl $$ %X [Ho Hdv Hlc Htc Hcc Hsv Hst0 Htv Hcv Hcomp Hpend Htp Hdp Hla Hlo Hbp Him] [HL HS HSS Hlat] with -
  · iunfold durCore; iunfold latLoAuth; iframe; ipureintro; exact Hp
  · iunfold durStores; inext; iframe
  iframe Hnc
  imodintro
  ipureintro
  cases h : rc.hk.noSnap
  · rfl
  · have h0 := hlat h
    have h1 := Hv.2
    rw [h0] at h1
    simp only [latIdxD] at h1
    omega

end crashLaws

end github_com.hashicorp.raft

end Perennial

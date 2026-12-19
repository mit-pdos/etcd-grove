/-
**`store.Restore`'s ghost moves** (the restore plan's R5e, `notes/restore-plan.md`): the takeover
of the store's logical state under `s.mu` and `s.revMu` (the writer's state out of its invariant,
`s.revMu`'s body, the committed log and the index's history moved from `L` to the restored log
`L'`), and the switch, at `restore`'s last unlock of `s.revMu`, of the store's current objects and
physical names to the new backend, index and scheduler (`cur`'s eight parts gathered, the readers'
pool refilled, `s.revMu`'s body at the new names). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ReaderLate
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.IdxPriv
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreVocab

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace mvcc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

/-! ### The history of a longer log -/

theorem histOfFrom_append_log (i : Nat) : ∀ (A B : Log),
    histOfFrom i (A ++ B) = histOfFrom i A ++ histOfFrom (i + A.length) B
  | [], B => by simp [histOfFrom]
  | cs :: A, B => by
    rw [List.cons_append, histOfFrom, histOfFrom, histOfFrom_append_log (i + 1) A B]
    simp only [List.length_cons, List.append_assoc]
    rw [show i + 1 + A.length = i + (A.length + 1) by omega]

/-- **The history is prefix-monotone in the log.** -/
theorem histOf_mono {L L' : Log} (h : L <+: L') : histOf L <+: histOf L' := by
  obtain ⟨B, rfl⟩ := h
  unfold histOf
  rw [histOfFrom_append_log]
  exact List.prefix_append _ _

/-- **A restored log has a change in every revision past the first two** (`restoreLogOk`'s
non-empty revisions): what the writer's state records (`wrState`). -/
theorem restoreLog_ch (R : Log) (h : ∀ cs ∈ R, cs ≠ []) :
    ([[], []] ++ R).length ≤ logCh ([[], []] ++ R) + 2 := by
  have hR : R.length ≤ logCh R := by
    induction R with
    | nil => simp [logCh]
    | cons cs R ih =>
      have h1 : 0 < cs.length := List.length_pos_iff.2 (h cs (by simp))
      have h2 := ih (fun c hc => h c (by simp [hc]))
      simp only [logCh, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
      omega
  simp only [logCh, List.map_append, List.sum_append, List.length_append] at hR ⊢
  simp
  omega

theorem histShape_nil (L : Log) : histShape L [] = histOf L := by
  simp [histShape, evsOfRev]

section moves
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The committed log's authority, gathered: the writer's half, `s.revMu`'s part (`revQ`) and, for a
watchable store's, the outer quarter (`logQ`). -/
theorem logAuth_gather (γ : StoreNames) (l : Log) :
    idxLogAuth (GF := GF) γ.idx (1 : Qp).half l ∗ idxLogAuth γ.idx (revQ γ 1) l ∗
      (if γ.watchQ then logQ γ l else iprop(True)) ⊢ idxLogAuth γ.idx 1 l := by
  have h1 := (monoListAuthOwn_fractional (GF := GF) γ.idx.log l).fractional (1 : Qp).half
    (1 : Qp).half
  have h2 := (monoListAuthOwn_fractional (GF := GF) γ.idx.log l).fractional (1 : Qp).half.half
    (1 : Qp).half.half
  rw [Qp.half_add_half] at h1 h2
  unfold revQ logQ
  cases γ.watchQ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨H1, H2, -⟩
    iapply h1.2; iframe H1 H2
  · simp only [↓reduceIte]
    iintro ⟨H1, H2, H3⟩
    ihave H23 : idxLogAuth (GF := GF) γ.idx (1 : Qp).half l $$ [H2 H3]
    · iapply h2.2; iframe H2 H3
    iapply h1.2; iframe H1 H23

/-- The committed log's authority, split back (`logAuth_gather`). -/
theorem logAuth_split (γ : StoreNames) (l : Log) :
    idxLogAuth (GF := GF) γ.idx 1 l ⊢ idxLogAuth γ.idx (1 : Qp).half l ∗
      idxLogAuth γ.idx (revQ γ 1) l ∗ (if γ.watchQ then logQ γ l else iprop(True)) := by
  have h1 := (monoListAuthOwn_fractional (GF := GF) γ.idx.log l).fractional (1 : Qp).half
    (1 : Qp).half
  have h2 := (monoListAuthOwn_fractional (GF := GF) γ.idx.log l).fractional (1 : Qp).half.half
    (1 : Qp).half.half
  rw [Qp.half_add_half] at h1 h2
  unfold revQ logQ
  cases γ.watchQ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H
    icases h1.1 $$ H with ⟨H1, H2⟩
    iframe H1 H2
  · simp only [↓reduceIte]
    iintro H
    icases h1.1 $$ H with ⟨H1, H2⟩
    icases h2.1 $$ H2 with ⟨H2, H3⟩
    iframe H1 H2 H3

/-- **What `store.Restore` holds of the store's logical state** from its takeover of the writer's
state and `s.revMu`'s body to `restore`'s last unlock of `s.revMu` (the restore plan's R5e), at the
restored log `L'`: the committed log's ghost variable and its authority, whole; the revision
budget's authority, no token out (the tokens of the old log deleted: the restored log's are made at
the unlock, when its length is known to be small); `s.revMu`'s quarter of the compaction
revision's authority, at the compaction revision `c` (M2's item 15: `-1` off); the writer's reader
slot of the lessor; the lower bounds of the history and the committed log at `L'`. -/
def restoreHeld (γ : StoreNames) (L' : Log) (c : Int) : IProp GF :=
  iprop("Hclog" ∷ ghostVar γ.clog 1 L' ∗
    "Hlog" ∷ idxLogAuth γ.idx 1 L' ∗
    "Htoks" ∷ ownTokAuth γ.revs 0 ∗
    "Hcrev" ∷ crevUB γ.idx (1 : Qp).half.half c ∗
    "Hlrd" ∷ lease.lessorRdOf γ.leases ∗
    "Hhist" ∷ monoListAuthOwn γ.idx.hist (1 : Qp).half (histOf L') ∗
    "#Hhlb" ∷ monoListLbOwn γ.idx.hist (histOf L') ∗
    "#Hllb" ∷ monoListLbOwn γ.idx.log L')

/-- **The takeover** (one later credit; `store.Restore` holds `s.mu` exclusively, `s.revMu` locked):
`s.revMu`'s body (not restoring: `s.mu`'s share of the fields holds the flag down) and the writer's
state (in its invariant: `s.mu`'s deposit ghost, whole, excludes a writer's deposit and the
restoring state) taken out; the committed log is the caller's certified `L` (the revision tokens of
`L` it holds are all the budget leaves); the committed log, its authority and the index's history
moved to `L'`; the writer's invariant left in its restoring state, with the deposit ghost and the
history's authority. Returned: `currentRev` and `compactMainRev` whole (the latter at `-1`, the
store never compacted; M2's item 15: at the compaction revision `c`), the restoring flag whole and
down, `s.revMu`'s and the writer's eighths of the current objects and names, and `restoreHeld`. -/
theorem restore_takeover (s : Loc) (γ : StoreNames) (o : StoreObjs) (L L' : Log) (c c' : Int)
    (Rr : IProp GF) (hc : -1 ≤ c) :
    ⊢ £ 1 -∗ writerInv (GF := GF) s γ -∗ revMuInv s γ 1 -∗
      dghostVar γ.rst (DFrac.own (1 : Qp).half) false -∗ curAt γ (DFrac.own (1 : Qp).half) o -∗
      ghostVar γ.wr 1 () -∗
      (if γ.watchQ then logQ γ L else iprop(True)) -∗
      crevUB γ.idx (1 : Qp).half.half c -∗
      (s.[store, go!"compactMainRev"] ↦{DFrac.own (1 : Qp).half} (W64 c : w64) : IProp GF) -∗
      slotFr γ -∗ mvcc.restoreCb γ L' c' Rr ={⊤}=∗
      (∃ v : w64, (s.[store, go!"currentRev"] ↦{DFrac.own 1} v : IProp GF)) ∗
      (s.[store, go!"compactMainRev"] ↦{DFrac.own 1} (W64 c : w64) : IProp GF) ∗
      dghostVar γ.rst (DFrac.own 1) false ∗ curAt γ (DFrac.own (1 : Qp).half) o ∗
      curAt γ (DFrac.own (1 : Qp).half.half.half) o ∗ curAt γ (DFrac.own (1 : Qp).half.half.half) o ∗
      crevUB γ.idx (1 : Qp).half.half c ∗ restoreHeld γ L' c ∗
      monoListLbOwn γ.idx.hist (histShape L' []) ∗
      slotFl γ (1 : Qp).half false ∗ (∃ cw : Int, api.wcrPart γ.api (1 : Qp).half cw) ∗
      ⌜(γ.watchQ = true → L <+: L') ∧ c ≤ c'⌝ ∗ slotX γ 1 L' c' ∗ api.absPart γ.api (1 : Qp).half.half L' c' ∗
      api.pndPart γ.api (pndW γ) none ∗ api.nlLb γ.api L' ∗ Rr := by
  iintro Hlc #Hwi HR Hrst Hcur Hwr HlogQ Hcrev Hcmp Hfr Hcb
  -- `s.revMu`'s body, at the current names
  icases revMuInv_open_cur s γ 1 _ _ o $$ [HR Hrst Hcur] with ⟨HB, HT, Hrst, Hcur⟩
  · iframe HR Hrst Hcur
  icases revMuBodyL_mu s γ γ 1 _ _ c hc $$ [$HB $Hcmp $Hcrev] with ⟨HB, Hcmp, Hcrev⟩
  iunfold revMuTok at HT
  icases HT with ⟨Hrst2, ⟨%o2, Hcur2⟩, -⟩
  ihave %Ho2 := curAt_agree_o γ _ _ o o2 $$ [Hcur Hcur2]
  · iframe Hcur Hcur2
  subst Ho2
  iunfold revMuBody at HB
  icases HB with ⟨%log, %ntb, %cb, HB⟩
  iNamedSuffix HB "B"
  obtain ⟨HcB1, HcB2⟩ := HcB
  -- the writer's state
  iunfold writerInv at Hwi
  imod inv_acc (E := ⊤) (N := writerN) (P := writerInvBody (GF := GF) s γ)
    (by exact CoPset.subseteq_top) $$ Hwi with ⟨HP, Hclose⟩
  imod (lc_fupd_elim_later (P := writerInvBody (GF := GF) s γ)) $$ Hlc HP with HP
  iunfold writerInvBody at HP
  icases HP with (⟨%p, %o', Hc, HP⟩ | ⟨Hwr2, -⟩)
  rotate_left 1
  · ihave %Hv := ghostVar_valid_2 γ.wr () 1 () 1 $$ Hwr Hwr2
    exact absurd Hv.1 (Qp_one_add_not_le 1)
  ihave %Hv := curAt_pin γ p _ _ o o' $$ [Hcur Hc]
  · iframe Hcur Hc
  obtain ⟨rfl, rfl⟩ := Hv
  rw [StoreNames.withPhys_self]
  icases HP with (⟨Hfz, (⟨HL, -⟩ | ⟨-, Hd, -⟩)⟩ | ⟨-, HF⟩)
  rotate_left 1
  · iunfold wDep at Hd
    ihave %Hv := ghostVar_valid_2 γ.wr () 1 () _ $$ Hwr Hd
    exact absurd Hv.1 (Qp_one_add_not_le _)
  · -- the frozen state: its deposit is the whole share token, which the restorer holds
    iunfold slotFr at Hfr
    iunfold slotF at HF
    iexfalso
    iapply (api.shareTok_excl (GF := GF) γ.api 1) $$ [HF Hfr]
    iframe HF Hfr
  iunfold writerL at HL
  icases HL with ⟨%ilog, %ntw, HL⟩
  iNamed HL
  iunfold idxWriter at Hw
  icases Hw with ⟨Hhist, -, %Hwf, Hlw, -⟩
  -- (track A) the writer's half of its compaction revision's ghost, for the restorer
  iunfold slotY at HY
  icases HY with ⟨%cw, HYa, HYp, -, Hwc⟩
  -- the committed log is the writer's, and the caller's (the lock's quarter of its authority, at
  -- `L`; 2026-11-06: the tokens are the writer's state's, no longer the caller's)
  icases ghostVar_join_halves γ.clog log ilog $$ [HclogB Hclog] with ⟨Hclog, %Hlog⟩
  · iframe HclogB Hclog
  subst Hlog
  -- at a watchable store, the committed log is the caller's `L` (the outer quarter's)
  ihave ⟨%hLw, HlogQ, Hlw⟩ : ⌜γ.watchQ = true → log = L⌝ ∗
      (if γ.watchQ then logQ (GF := GF) γ log else iprop(True)) ∗ idxLogAuth γ.idx (1 : Qp).half log
      $$ [HlogQ Hlw]
  · by_cases hw : γ.watchQ = true
    · rw [hw]; simp only [↓reduceIte]
      iunfold logQ at HlogQ
      ihave %Hag := monoListAuthOwn_agree γ.idx.log _ _ _ _ $$ Hlw HlogQ
      obtain ⟨-, hLeq⟩ := Hag
      subst hLeq
      iframe Hlw
      iunfold logQ; iframe HlogQ
      ipureintro; intro _; rfl
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      iframe Hlw
      ipureintro; intro h; exact h.elim
  iunfold wrState at Hrtk
  icases Hrtk with ⟨Hrv, -, -⟩
  icombine HtoksB Htoks gives %Hn
  obtain ⟨-, Hn⟩ := Hn
  subst Hn
  ihave Htoks : ownTokAuth γ.revs ntb $$ [HtoksB Htoks]
  · iapply (ownTokAuth_halves γ.revs ntb).2; iframe HtoksB Htoks
  icombine Htoks Hrv gives %Hge
  -- the committed log's authority, whole, at `L'`
  -- the client's step (`restoreCb`): `s.revMu`'s slot and the writer's view at `L'`, which extends
  -- the committed log
  iunfold mvcc.restoreCb at Hcb
  ihave Hcb := Hcb $$ %log %cb %cw [HXB HYa HYp]
  · iframe HXB HYa HYp
  imod fupd_mask_subseteq (mask_diff_ndot (nroot .@ "mvcc") "writer") with Hmask
  imod Hcb with ⟨%Hlc, HXn, HYa, HYp, #HnlLb, HRr⟩
  obtain ⟨hLL, hcc⟩ := Hlc
  imod Hmask with -
  ihave Hla := logAuth_gather γ log $$ [Hlw HlogB HlogQ]
  · iframe Hlw HlogB HlogQ
  imod monoListAuthOwn_update L' hLL $$ Hla with ⟨Hla, #Hllb⟩
  imod ghostVar_update L' γ.clog log $$ Hclog with Hclog
  -- the index's history at `L'`
  rw [histShape_nil]
  imod monoListAuthOwn_update (histOf L') (histOf_mono hLL) $$ Hhist with ⟨Hhist, #Hhlb⟩
  -- the revision budget: the writer's state's tokens are all of it
  imod ownTokAuth_sub (2 ^ 63 - 3 - log.length) γ.revs ntb $$ Htoks Hrv with Htoks
  rw [show ntb - (2 ^ 63 - 3 - log.length) = 0 by omega]
  -- the compaction revision: `c`
  ihave %Hcb := crevUB_agree γ.idx _ _ cb c HcB1 hc $$ HcrevB Hcrev
  subst Hcb
  -- `currentRev` and `compactMainRev`, whole
  ihave Hcm : (s.[store, go!"compactMainRev"] ↦{DFrac.own 1} (W64 cb : w64) : IProp GF)
      $$ [HcmpB Hcmp]
  · iapply (typedPointsto_parts (GF := GF) _ _ (1 : Qp).half (1 : Qp).half (Qp.half_add_half 1)).2
    iframe HcmpB Hcmp
  ihave Hcr : (s.[store, go!"currentRev"] ↦{DFrac.own 1} (W64 ((log.length : Int) - 1) : w64) :
      IProp GF) $$ [HrevB Hcur]
  · iapply (typedPointsto_parts (GF := GF) _ _ (1 : Qp).half (1 : Qp).half (Qp.half_add_half 1)).2
    iframe HrevB Hcur
  -- the restoring flag, whole
  ihave Hrst : dghostVar (GF := GF) γ.rst (DFrac.own 1) false $$ [Hrst Hrst2]
  · have h := (dghostVar_fractional (GF := GF) γ.rst false).fractional (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    iapply h.2
    iframe Hrst Hrst2
  -- the writer's invariant, restoring, with half the history's authority
  have hh := (monoListAuthOwn_fractional (GF := GF) γ.idx.hist (histOf L')).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hh
  icases hh.1 $$ Hhist with ⟨Hhist, HhistI⟩
  -- (track A, the coordinator's (b)) the frozen flag split: half into the restoring state, half kept
  iunfold slotFl at Hfz
  icases ghostVar_halves γ.api.frz _ $$ Hfz with ⟨Hfz, HfzK⟩
  ihave Hfz : slotFl (GF := GF) γ (1 : Qp).half false $$ [Hfz]
  · iunfold slotFl; iexact Hfz
  ihave HfzK : slotFl (GF := GF) γ (1 : Qp).half false $$ [HfzK]
  · iunfold slotFl; iexact HfzK
  imod Hclose $$ [Hwr HhistI Hfz Hfr] with -
  · inext; iunfold writerInvBody; iright; iframe Hwr Hfz Hfr
    iexists _; iexact HhistI
  imodintro
  iframe Hcm Hrst Hcur Hcur2 Hc HcrevB HfzK
  isplitl [Hcr]
  · iexists _; iexact Hcr
  isplitl [Hclog Hla Htoks Hcrev Hlrd Hhist]
  · iunfold restoreHeld
    simp only [named]
    iframe Hclog Hla Htoks Hcrev Hlrd Hhist
    iframe #
  isplitr [Hwc HXn HYa HYp HRr]
  · rw [histShape_nil]
    iexact Hhlb
  isplitl [Hwc]
  · iexists cw; iexact Hwc
  iframe HXn HYa HYp HnlLb HRr
  ipureintro; exact ⟨fun hw => hLw hw ▸ hLL, hcc⟩

/-- `a + b` copies of `P`, in two parts. -/
theorem rep_split (P : IProp GF) (a b : Nat) :
    ([∗list] _x ∈ List.replicate (a + b) (), P) ⊣⊢
      ([∗list] _x ∈ List.replicate a (), P) ∗ ([∗list] _x ∈ List.replicate b (), P) := by
  rw [← List.replicate_append_replicate]
  exact BigSepL.bigSepL_append

/-- The readers' pool's slots, apart: the index's reader slots and the backend's tokens. -/
theorem idxSlots_out (γ : StoreNames) (o : StoreObjs) : ∀ (n : Nat),
    ([∗list] _x ∈ List.replicate n (), idxSlot (GF := GF) γ o) ⊢
      ([∗list] _x ∈ List.replicate n (), idxReader o.ti γ.idx) ∗
        ([∗list] _x ∈ List.replicate n (), storeRT γ)
  | 0 => by
    rw [List.replicate_zero]; iintro _
    isplitl [] <;> (iapply BigSepL.bigSepL_nil_intro; iempintro)
  | n + 1 => by
    rw [List.replicate_succ]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, Hs⟩
    iunfold idxSlot at H1
    icases H1 with ⟨Hi1, Ht1⟩
    icases idxSlots_out γ o n $$ Hs with ⟨Hi, Ht⟩
    isplitl [Hi1 Hi]
    · iapply BigSepL.bigSepL_cons.2; iframe Hi1 Hi
    · iapply BigSepL.bigSepL_cons.2; iframe Ht1 Ht

/-- **The writer's state at the restored log `L'`, but its index handle** (what `store.Restore` keeps
from `restore`'s last unlock of `s.revMu` to its return, which gives the receipts and `currentRev`'s
other half): half the committed log's ghost variable and of its authority, half the revision
budget's authority with its bound, the lessor's reader slot, the certificate of `L'`. -/
def restoreWriter (γ : StoreNames) (L' : Log) : IProp GF :=
  iprop(∃ ntok : Nat,
    "Hclog" ∷ ghostVar γ.clog (1 : Qp).half L' ∗
    "Hlw" ∷ idxLogAuth γ.idx (1 : Qp).half L' ∗
    "Htoks" ∷ ownTokAuthDfrac γ.revs (DFrac.own (1 : Qp).half) ntok ∗
    "%Hbudget" ∷ ⌜L'.length + ntok + 3 ≤ 2 ^ 63⌝ ∗
    "Hlrd" ∷ lease.lessorRdOf γ.leases ∗
    "Hhist" ∷ monoListAuthOwn γ.idx.hist (1 : Qp).half (histOf L') ∗
    "#Hcert" ∷ idxCert γ.idx L')

/-- The restored log's view, as `s.revMu`'s body holds it. -/
theorem restoreViewOut_bucketView (γ : StoreNames) (q : Qp) (R : Log) :
    restoreViewOut (GF := GF) γ q R ⊢ bucketView γ q (bucketMap ([[], []] ++ R)) := by
  unfold restoreViewOut
  by_cases hR : R = []
  · subst hR
    simp only [↓reduceIte, List.append_nil, bucketMap_init]
    iintro H
    iexact H
  · simp only [hR, ↓reduceIte]
    iintro H
    iapply bucketViewC_bucketView $$ H

/-- **The switch** (one later credit; inside `restore`'s last unlock of `s.revMu`, `store.Restore`
holding `s.mu` exclusively): `cur`'s eight parts gathered (the shares' half, the writer's fragment,
`s.revMu`'s and the writer's invariant's eighths from the takeover, the readers' pool's) and moved to
the new objects `o'` and names `p'`; the readers' pool refilled with `k` slots of the new index and
backend (the old ones' backend tokens returned; D22 receiver epochs, S8d, W7, 2026-10-25: exactly
`nReaders - rt`, the pool's retired count being `rt`, `retiredAt`: `2 + nJobRd`, the writer's and
the compaction job's, and no slot out: none under the
watchable store's lock, whose deposit the caller holds, none under `s.mu`, whose deposit ghost the
writer's invariant holds whole in its restoring state, a second later credit); the restoring flag
down; `s.revMu`'s resource at the new names, with the restored log's
bucket view (`restoreViewOut`), its certificate (its changes below the receipts' bound, which the
rebuild's receipts give) and the revision budget's tokens of `L'` made. -/
theorem restore_switch (s : Loc) (γ : StoreNames) (o o' : StoreObjs) (p' : PhysNames) (R : Log)
    (c cp : Int) (qw : Qp) (rt : Nat) (hR : restoreLogOk R) (hcp : -1 ≤ cp ∧ cp ≤ c)
    (hcl : c < ([[], []] ++ R).length) (hrt : 2 ≤ rt) :
    ⊢ £ 1 -∗ £ 1 -∗ writerInv (GF := GF) s γ -∗ ghostVar γ.wsd qw () -∗ readerPool (GF := GF) γ -∗
      curAt γ (DFrac.own (1 : Qp).half) o -∗ writerFrag γ -∗
      curAt γ (DFrac.own (1 : Qp).half.half.half) o -∗ curAt γ (DFrac.own (1 : Qp).half.half.half) o -∗
      retiredAt γ rt -∗
      dghostVar γ.rst (DFrac.own (1 : Qp).half) true -∗ dghostVar γ.rst (DFrac.own (1 : Qp).half) true -∗
      restoreHeld γ ([[], []] ++ R) c -∗
      (s.[store, go!"currentRev"] ↦{DFrac.own (1 : Qp).half}
        (W64 ((([[], []] ++ R).length : Int) - 1) : w64) : IProp GF) -∗
      (s.[store, go!"compactMainRev"] ↦{DFrac.own (1 : Qp).half} (W64 cp : w64) : IProp GF) -∗
      lagTok γ c cp -∗ crevPermAt γ c -∗
      monoNatLbOwn p'.nev (evsOf (([[], []] ++ R) ++ [[]])).length -∗ certOk γ ([[], []] ++ R) -∗
      (idxCert γ.idx ([[], []] ++ R) -∗ bucketViewL (γ.withPhys p') (1 : Qp).half ([[], []] ++ R)) -∗
      ([∗list] _x ∈ List.replicate nReaders (), idxReader o'.ti (γ.withPhys p').idx) -∗
      ⧖ (logCh ([[], []] ++ R)) -∗ ⌜receiptBound GF ≤ 2 ^ 48⌝ -∗
      ([∗list] _x ∈ List.replicate (nReaders - rt) (), storeRT (γ.withPhys p')) -∗
      slotX γ 1 ([[], []] ++ R) c ={⊤}=∗
      revMuInv s γ 1 ∗ dghostVar γ.rst (DFrac.own (1 : Qp).half) false ∗
      curAt (γ.withPhys p') (DFrac.own (1 : Qp).half) o' ∗ writerFrag (γ.withPhys p') ∗
      curAt (γ.withPhys p') (DFrac.own (1 : Qp).half.half.half) o' ∗ retiredAt γ rt ∗
      ghostVar γ.wsd qw () ∗
      restoreWriter γ ([[], []] ++ R) ∗ ownToks γ.revs (2 ^ 63 - 3 - ([[], []] ++ R).length) ∗
      (if γ.watchQ then logQ γ ([[], []] ++ R) else iprop(True)) ∗
      ([∗list] _x ∈ List.replicate (nReaders - rt) (), storeOpen γ) ∗ idxCert γ.idx ([[], []] ++ R) := by
  iintro Hlc Hlc' #Hwi Hwsd #Hpool Hc1 Hfrag Hc2 Hc3 Htkr Hr1 Hr2 Hheld Hrev Hcmp Hlt #Hperm #Hnv #Hok Hview
    Hrds #Hrc %Hrb Hrts HXn
  ihave %Hrclt := preceipt_lt _ $$ Hrc
  have hlen := restoreLogOk_len hR
  obtain ⟨-, hwf⟩ := hR
  have hwfL : LogWf' ([[], []] ++ R) := hwf.1.prefix
  iunfold restoreHeld at Hheld
  iNamed Hheld
  -- the readers' pool, at the current names
  iunfold readerPool at Hpool
  imod inv_acc (E := ⊤) (N := poolN) (P := iprop(∃ (p : PhysNames) (o : StoreObjs),
      curAt (GF := GF) (γ.withPhys p) (DFrac.own (1 : Qp).half.half.half) o ∗
        poolBody (γ.withPhys p) o))
    (by exact CoPset.subseteq_top) $$ Hpool with ⟨HP, Hclose⟩
  imod (lc_fupd_elim_later (P := iprop(∃ (p : PhysNames) (o : StoreObjs),
      curAt (GF := GF) (γ.withPhys p) (DFrac.own (1 : Qp).half.half.half) o ∗
        poolBody (γ.withPhys p) o))) $$ Hlc HP with HP
  icases HP with ⟨%pp, %op, Hc4, HP⟩
  ihave %Hv := curAt_pin γ pp _ _ o op $$ [Hc1 Hc4]
  · iframe Hc1 Hc4
  obtain ⟨Hop, rfl⟩ := Hv
  subst op
  rw [StoreNames.withPhys_self]
  iunfold writerFrag at Hfrag
  icases Hfrag with ⟨%of, Hc5⟩
  ihave %Hof := curAt_agree_o γ _ _ o of $$ [Hc1 Hc5]
  · iframe Hc1 Hc5
  subst Hof
  -- `cur` whole, moved to the new objects and names
  ihave Hcur : curAt (GF := GF) γ (DFrac.own 1) o $$ [Hc1 Hc2 Hc3 Hc4 Hc5]
  · iapply (curAt_halves γ 1 o).2
    iframe Hc1
    iapply (curAt_halves γ _ o).2
    isplitl [Hc2 Hc3]
    · iapply (curAt_halves γ _ o).2; iframe Hc2 Hc3
    · iapply (curAt_halves γ _ o).2; iframe Hc4 Hc5
  -- (W7) the writer's invariant: restoring (all of `cur` is here), with `s.mu`'s deposit ghost
  ihave #Hwi' := Hwi
  iunfold writerInv at Hwi'
  imod inv_acc (E := ⊤ \ ↑poolN) (N := writerN) (P := writerInvBody (GF := GF) s γ)
    (by solve_ndisj) $$ Hwi' with ⟨HW, Hclose2⟩
  imod (lc_fupd_elim_later (P := writerInvBody (GF := GF) s γ)) $$ Hlc' HW with HW
  iunfold writerInvBody at HW
  icases HW with (⟨%pw, %ow, Hcw, -⟩ | ⟨Hwr, Hwh⟩)
  · iunfold curAt at Hcur Hcw
    simp only [StoreNames.withPhys_cur]
    ihave %Hv := dghostVar_valid_2 (GF := GF) γ.cur _ _ _ _ $$ Hcur Hcw
    exfalso
    have := DFrac.valid_own_op Hv.1
    have h1 : (1 : Qp).val = 1 := rfl
    have h2 : 0 < (1 : Qp).half.half.half.val := Subtype.property _
    grind
  iunfold curAt at Hcur
  imod dghostVar_update ((o', p') : StoreObjs × PhysNames) γ.cur _ $$ Hcur with Hcur
  ihave Hcur : curAt (GF := GF) (γ.withPhys p') (DFrac.own 1) o' $$ [Hcur]
  · iunfold curAt; simp only [StoreNames.withPhys_cur, StoreNames.withPhys_phys]; iexact Hcur
  icases (curAt_halves _ 1 o').1 $$ Hcur with ⟨Hn1, Hcur⟩
  icases (curAt_halves _ _ o').1 $$ Hcur with ⟨Hq1, Hq2⟩
  icases (curAt_halves _ _ o').1 $$ Hq1 with ⟨Hn2, Hn3⟩
  icases (curAt_halves _ _ o').1 $$ Hq2 with ⟨Hn4, Hn5⟩
  -- the readers' pool refilled: `k` slots of the new index and backend
  iunfold poolBody at HP
  icases HP with ⟨%k, %j, %w, %r, %l, Ha, Hao, Haw, Har, Hs, Hds, Hws, Hlt, %Hk⟩
  -- (W7) the retired count is the caller's `rt`
  iunfold retiredAt at Htkr
  ihave %Hr := ghostVar_agree (GF := GF) γ.tkr r _ rt _ $$ Har Htkr
  subst Hr
  -- no slot out under the watchable store's lock: its deposit is the caller's
  obtain ⟨w', rfl⟩ | rfl : (∃ w', w = w' + 1) ∨ w = 0 := by cases w <;> simp
  · rw [List.replicate_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hws with ⟨Hw1, -⟩
    iunfold wsDep at Hw1
    ihave %Hv := ghostVar_valid_2 (GF := GF) γ.wsd () 1 () qw $$ Hw1 Hwsd
    exact absurd Hv.1 (Qp_one_add_not_le qw)
  -- none under `s.mu`: its deposit ghost is whole in the writer's invariant
  obtain ⟨j', rfl⟩ | rfl : (∃ j', j = j' + 1) ∨ j = 0 := by cases j <;> simp
  · rw [List.replicate_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hds with ⟨Hd1, -⟩
    iunfold wDep at Hd1
    ihave %Hv := ghostVar_valid_2 (GF := GF) γ.wr () 1 () _ $$ Hwr Hd1
    exact absurd Hv.1 (Qp_one_add_not_le _)
  imod Hclose2 $$ [Hwr Hwh] with -
  · inext; iunfold writerInvBody; iright; iframe Hwr Hwh
  -- the old slots' open shares out (their backend slots dropped), the late readers' too: the
  -- current epoch ends (`lateBody_switch`), its late readers' slots refilled as idle ones
  icases idxSlots_out γ o k $$ Hs with ⟨-, Hold⟩
  ihave Hold := rep_map (storeRT γ) (storeOpen γ) ?_ k $$ Hold
  · iintro H
    icases (kbRT_split γ.kb).1 $$ H with ⟨-, H⟩
    iexact H
  imod lateBody_switch γ o o' p' k l $$ Ha Hlt with ⟨Ha, Hlt, Hlo⟩
  ihave Hold : [∗list] _x ∈ List.replicate (k + l) (), storeOpen (GF := GF) γ $$ [Hold Hlo]
  · iapply (rep_split _ k l).2; iframe Hold Hlo
  have hm : nReaders = k + l + r := by omega
  rw [hm, show k + l + r - r = k + l by omega]
  icases (rep_split _ (k + l) r).1 $$ Hrds with ⟨Hrk, -⟩
  ihave Hnew := idxSlots_of (γ.withPhys p') o' (k + l) $$ [Hrk Hrts]
  · iframe Hrk Hrts
  imod Hclose $$ [Hn5 Ha Hao Haw Har Hnew Hds Hws Hlt] with -
  · inext
    iexists p', o'
    iframe Hn5
    iunfold poolBody
    iexists k + l, 0, 0, r, 0
    withPhys_simp
    iframe Ha Hao Haw Har Hnew Hds Hws Hlt
    ipureintro; omega
  -- the restoring flag down
  imod dghostVar_update_halves false γ.rst true true $$ Hr1 Hr2 with ⟨Hr1, Hr2⟩
  -- the revision budget's tokens of `L'`
  imod ownTokAuth_add (2 ^ 63 - 3 - ([[], []] ++ R).length) γ.revs 0 $$ Htoks with ⟨Htoks, Hrv⟩
  rw [Nat.zero_add]
  icases (ownTokAuth_halves γ.revs _).1 $$ Htoks with ⟨HtoksW, HtoksB⟩
  -- the committed log's ghost variable and authority, split
  icases ghostVar_halves γ.clog _ $$ Hclog with ⟨HclogW, HclogB⟩
  icases logAuth_split γ _ $$ Hlog with ⟨Hlw, HlogB, HlogQ⟩
  have hsmall : ([[], []] ++ R).length + 3 ≤ 2 ^ 63 := by omega
  ihave #Hcert : idxCert (GF := GF) γ.idx ([[], []] ++ R) $$ []
  · iunfold idxCert
    iframe Hhlb Hllb Hrc
    ipureintro
    exact ⟨hwfL, by omega, fun cs hcs => hwf.2.2.2 cs hcs⟩
  have hevs : (evsOf (([[], []] ++ R) ++ [[]])).length = (evsOf ([[], []] ++ R)).length := by
    rw [evsOf_append ([[], []] ++ R) []]; simp [evsOfRev]
  rw [hevs]
  ihave Hbv := Hview $$ Hcert
  imod revBucket_init (γ.withPhys p') _ $$ [$Hbv] with Hbv
  · rw [idxCert_withPhys]; iexact Hcert
  imodintro
  isplitl [Hr1 Hn2 Hrev HclogB Hbv HtoksB HlogB Hcmp Hcrev Hlt HXn]
  · iapply revMuInv_closeL s γ (γ.withPhys p') 1
    isplitl [Hrev HclogB Hbv HtoksB HlogB Hcmp Hcrev Hlt HXn]
    · iunfold revMuBodyL
      iexists ([[], []] ++ R), (2 ^ 63 - 3 - ([[], []] ++ R).length), c, cp
      simp only [named]
      iframe Hrev HclogB Hbv HtoksB HlogB Hcmp Hcrev
      iframe #
      isplitl []
      · iunfold idxNevLb; simp only [StoreNames.withPhys_idx_nev]; iexact Hnv
      isplitl []
      · ipureintro; simp
      isplitl []
      · ipureintro; omega
      isplitl [Hlt]
      · iunfold revLag; iunfold lagTok at Hlt; iframe Hlt; ipureintro; exact hcp
      isplitl []
      · ipureintro
        exact ⟨by omega, hcl⟩
      iexact HXn
    · iunfold revMuTok
      iframe Hr1
      isplitl [Hn2]
      · iexists o'; iexact Hn2
      ipureintro; rfl
  ihave Htkr : retiredAt (GF := GF) γ r $$ [Htkr]
  · iunfold retiredAt; iexact Htkr
  iframe Hr2 Hn1 Hn4 Hrv HlogQ Hwsd Htkr
  isplitl [Hn3]
  · iunfold writerFrag; iexists o'; iexact Hn3
  isplitl [HclogW Hlw HtoksW Hlrd Hhist]
  · iunfold restoreWriter
    iexists (2 ^ 63 - 3 - ([[], []] ++ R).length)
    simp only [named]
    iframe HclogW Hlw HtoksW Hlrd Hhist Hcert
    ipureintro; omega
  iframe Hold Hcert

/-- **The writer's state checked in at the restored log** (one later credit; after `restore`, which
gives `currentRev`'s other half, with the restored log's persistent receipt: off, the rebuild's,
snapshotted; on, the image's, `restoreRcptM`): the writer's invariant is in its
restoring state (a writer's state at the new names would have half the new view log's ghost, a
writer's deposit the new batch lock's key: `store.Restore` holds both whole), whose half of the
history's authority is at `L'`; the writer's state at `L'` and the new names goes in, with the new
backend's registration pending (`writerReg`: the right to register, the batch lock's resource:
the new key, half the new view log, half the new bucket's view, the certificate, the compaction's
fresh record). `s.mu`'s deposit ghost back. -/
theorem restore_finishE (E : CoPset) (hE : ↑writerN ⊆ E)
    (s : Loc) (γ : StoreNames) (o' : StoreObjs) (p' : PhysNames) (L' : Log)
    (hwf : IdxWf L' []) (hne : L' ≠ []) (hch : L'.length ≤ logCh L' + 2)
    (hsh : LogShape L') :
    ⊢ £ 1 -∗ writerInv (GF := GF) s γ -∗
      curAt (γ.withPhys p') (DFrac.own (1 : Qp).half.half.half) o' -∗ restoreWriter γ L' -∗
      (s.[store, go!"currentRev"] ↦{DFrac.own (1 : Qp).half} (W64 ((L'.length : Int) - 1) : w64) :
        IProp GF) -∗ ⧖ (logCh L') -∗ monoNatLbOwn p'.nev (evsOf (L' ++ [[]])).length -∗
      ghostVar p'.wk 1 () -∗ ghostVar p'.wv 1 L' -∗
      bucketViewL (γ.withPhys p') (1 : Qp).half.half.half L' -∗ compactRes (γ.withPhys p') L' -∗
      kbRegRight p'.kb -∗ slotFl γ (1 : Qp).half false -∗
      ownToks γ.revs (2 ^ 63 - 3 - L'.length) -∗ writerLoan (γ.withPhys p') -∗
      bucketViewL (γ.withPhys p') (1 : Qp).half.half L' -∗ slotY (γ.withPhys p') L' -∗
      pendCost L' [] ={E}=∗
      ghostVar γ.wr 1 () ∗ idxCert γ.idx L' ∗ writerReg s (γ.withPhys p') ∗ slotFr γ := by
  iintro Hlc #Hwi Hc Hw Hcur #Hrc #Hnv Hwk Hwv Hbv Hcres Hrr HfzK HtoksN Hloan HbvP HY #Hpc
  iunfold restoreWriter at Hw
  icases Hw with ⟨%ntok, Hw⟩
  iNamed Hw
  iunfold writerInv at Hwi
  imod inv_acc (E := E) (N := writerN) (P := writerInvBody (GF := GF) s γ)
    hE $$ Hwi with ⟨HP, Hclose⟩
  imod (lc_fupd_elim_later (P := writerInvBody (GF := GF) s γ)) $$ Hlc HP with HP
  iunfold writerInvBody at HP
  icases HP with (⟨%p, %o, Hc2, HP⟩ | ⟨Hwr, ⟨%h, Hh⟩, Hfr, Hfl⟩)
  · -- a writer's state, or a writer's deposit, at the new names: excluded
    ihave %Hv := curAt_withPhys_agree γ p p' _ _ o o' $$ [Hc2 Hc]
    · iframe Hc2 Hc
    obtain ⟨rfl, rfl⟩ := Hv
    icases HP with (⟨-, (⟨HL, -⟩ | ⟨Hk, -, -⟩)⟩ | ⟨Hfz, -⟩)
    rotate_left 2
    · -- (track A, the coordinator's (b)) the restorer's half of the flag is down
      iunfold slotFl at Hfz HfzK
      ihave %Hv := ghostVar_agree γ.api.frz true _ false _ $$ Hfz HfzK
      cases Hv
    · iunfold writerL at HL
      icases HL with ⟨%l, %n, HL⟩
      iNamedSuffix HL "2"
      simp only [StoreNames.withPhys_wv]
      ihave %Hv := ghostVar_valid_2 p.wv L' 1 l (1 : Qp).half $$ Hwv Hwv2
      exact absurd Hv.1 (Qp_one_add_not_le _)
    · iunfold writerKey at Hk
      simp only [StoreNames.withPhys_wk]
      ihave %Hv := ghostVar_valid_2 p.wk () 1 () 1 $$ Hwk Hk
      exact absurd Hv.1 (Qp_one_add_not_le _)
  -- the restoring state: the frozen flag whole again (its half and the restorer's), the history's
  -- authority at `L'`
  iunfold slotFl at Hfl HfzK
  icases ghostVar_join_halves γ.api.frz false false $$ [Hfl HfzK] with ⟨Hfl, -⟩
  · iframe Hfl HfzK
  ihave Hfl : slotFl (GF := GF) γ 1 false $$ [Hfl]
  · iunfold slotFl; iexact Hfl
  ihave %Hh := monoListAuthOwn_agree γ.idx.hist _ _ _ _ $$ Hh Hhist
  obtain ⟨-, rfl⟩ := Hh
  have hh := (monoListAuthOwn_fractional (GF := GF) γ.idx.hist (histOf L')).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hh
  ihave Hhist := hh.2 $$ [Hh Hhist]
  · iframe Hh Hhist
  icases ghostVar_halves p'.wv L' $$ Hwv with ⟨Hwv, HwvR⟩
  -- (track A, request 3; 2026-11-06) the writer's tokens, loan and pin's view, in the store
  ihave HwPin : wrPin (GF := GF) (γ.withPhys p') L' $$ [HbvP]
  · iunfold wrPin; iexact HbvP
  ihave HwSt : wrState (GF := GF) (γ.withPhys p') (2 ^ 63 - 3 - L'.length) L' $$ [HtoksN Hloan]
  · iunfold wrState
    isplitl [HtoksN]
    · rw [show (γ.withPhys p').revs = γ.revs from rfl]; iexact HtoksN
    isplitl [Hloan]
    · iexact Hloan
    ipureintro; exact hch
  -- the registration, pending (M2's item 15: an invariant, `storeW_open`)
  imod writerReg_allocP s (γ.withPhys p') _ $$ [Hwk HwvR Hbv Hcres Hrr HwPin] with #Hrg
  · isplitl [Hrr]
    · simp only [StoreNames.withPhys_kb]; iexact Hrr
    iunfold writerRes
    iexists L'
    simp only [named, idxCert_withPhys]
    iframe Hbv Hcres HwPin
    iframe #
    isplitl [Hwk]
    · iunfold writerKey; simp only [StoreNames.withPhys_wk]; iexact Hwk
    isplitl [HwvR]
    · simp only [StoreNames.withPhys_wv]; iexact HwvR
    ipureintro; exact ⟨hne, hsh⟩
  imod Hclose $$ [Hc Htoks Hhist Hlw Hclog Hwv Hcur Hlrd Hfl HY HwSt] with -
  · inext
    iunfold writerInvBody
    ileft
    iexists p', o'
    iframe Hc
    ileft
    iframe Hfl
    ileft
    isplitl [Htoks Hhist Hlw Hclog Hwv Hcur Hlrd HY HwSt]
    · iunfold writerL
      iexists L', ntok
      simp only [named]
      withPhys_simp
      simp only [StoreNames.withPhys_wv]
      iframe Htoks Hclog Hwv Hcur Hlrd HY HwSt
      iframe #
      isplitr
      · ipureintro; exact Hbudget
      isplitl [Hhist Hlw]
      · iunfold idxWriter
        simp only [StoreNames.withPhys_idx_hist, StoreNames.withPhys_idx_nev,
          StoreNames.withPhys_idx_log, idxLogAuth_withPhys, histShape_nil, List.length_nil,
          Nat.add_zero]
        iframe Hhist Hlw Hrc Hnv
        ipureintro; exact hwf
      ipureintro; exact ⟨hne, hsh⟩
    · iexact Hrg
  imodintro
  iframe Hwr Hcert Hrg Hfr

/-- Finish without a caller invariant open. -/
theorem restore_finish (s : Loc) (γ : StoreNames) (o' : StoreObjs) (p' : PhysNames) (L' : Log)
    (hwf : IdxWf L' []) (hne : L' ≠ []) (hch : L'.length ≤ logCh L' + 2)
    (hsh : LogShape L') :
    ⊢ £ 1 -∗ writerInv (GF := GF) s γ -∗
      curAt (γ.withPhys p') (DFrac.own (1 : Qp).half.half.half) o' -∗ restoreWriter γ L' -∗
      (s.[store, go!"currentRev"] ↦{DFrac.own (1 : Qp).half} (W64 ((L'.length : Int) - 1) : w64) :
        IProp GF) -∗ ⧖ (logCh L') -∗ monoNatLbOwn p'.nev (evsOf (L' ++ [[]])).length -∗
      ghostVar p'.wk 1 () -∗ ghostVar p'.wv 1 L' -∗
      bucketViewL (γ.withPhys p') (1 : Qp).half.half.half L' -∗ compactRes (γ.withPhys p') L' -∗
      kbRegRight p'.kb -∗ slotFl γ (1 : Qp).half false -∗
      ownToks γ.revs (2 ^ 63 - 3 - L'.length) -∗ writerLoan (γ.withPhys p') -∗
      bucketViewL (γ.withPhys p') (1 : Qp).half.half L' -∗ slotY (γ.withPhys p') L' -∗
      pendCost L' [] ={⊤}=∗
      ghostVar γ.wr 1 () ∗ idxCert γ.idx L' ∗ writerReg s (γ.withPhys p') ∗ slotFr γ :=
  restore_finishE ⊤ CoPset.subseteq_top s γ o' p' L' hwf hne hch hsh

/-- The clean view of a bucket, in two halves (`restore`'s and the new batch lock's). -/
theorem kbViewC_halves (kb : Option KBReal) (γb : GName) (m : Bucket) :
    kbViewC (GF := GF) kb γb 1 m ⊢ kbViewC kb γb (1 : Qp).half m ∗ kbViewC kb γb (1 : Qp).half m := by
  cases kb with
  | none =>
    unfold kbViewC
    have h := (ghostMapAuth_fractional (GF := GF) γb m).fractional (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    exact h.1
  | some d =>
    unfold kbViewC bkViewC backend.bViewC
    have hv := fun vd : backend.VData =>
      (ghostVar_fractional (GF := GF) d.γB.view vd).fractional (1 : Qp).half.half (1 : Qp).half.half
    have hc := (ghostVar_fractional (GF := GF) d.γB.cvw ()).fractional (1 : Qp).half.half
      (1 : Qp).half.half
    have hl := fun c : Bool =>
      (ghostVar_fractional (GF := GF) d.γB.cln c).fractional (1 : Qp).half.half (1 : Qp).half.half
    simp only [Qp.half_add_half] at hv hc hl
    iintro ⟨%vd, ⟨Hv, Hc, Hl⟩, %Hk⟩
    icases (hv vd).1 $$ Hv with ⟨Hv1, Hv2⟩
    icases hc.1 $$ Hc with ⟨Hc1, Hc2⟩
    icases (hl true).1 $$ Hl with ⟨Hl1, Hl2⟩
    isplitl [Hv1 Hc1 Hl1]
    · iexists vd; iframe Hv1 Hc1 Hl1; ipureintro; exact Hk
    · iexists vd; iframe Hv2 Hc2 Hl2; ipureintro; exact Hk

/-- **The view `restore` reads**, from a clean view of the restored log's bucket and the backend's
clean-view `ReadTx` (the empty bucket's, for `NewStore`'s log). -/
theorem restoreView_of (b : GoInterface) (γ : StoreNames) (RT : IProp GF) (q : Qp) (R : Log) :
    bucketViewC (GF := GF) γ q (bucketMap ([[], []] ++ R)) ∗
      keyCleanRead b (bucketViewC γ) RT (kbNoCmpF γ.kb γ.bucket) ⊢
      restoreView b γ RT q R := by
  unfold restoreView restoreViewOut
  by_cases hR : R = []
  · subst hR
    simp only [↓reduceIte, List.append_nil, bucketMap_init]
    iintro ⟨H, -⟩
    isplitl [H]
    · iapply bucketViewC_bucketView $$ H
    · itrivial
  · simp only [hR, ↓reduceIte]
    iintro ⟨H, #Hc⟩
    iframe H Hc

/-- One of `nReaders` copies, and the rest. -/
theorem rep_take1 (P : IProp GF) :
    ([∗list] _x ∈ List.replicate nReaders (), P) ⊢
      P ∗ ([∗list] _x ∈ List.replicate (nReaders - 1) (), P) := by
  have hpos : 0 < nReaders := by rw [nReaders_val]; decide
  rw [show nReaders = (nReaders - 1) + 1 by omega, List.replicate_succ, Nat.add_sub_cancel]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, Hs⟩
  iframe H1 Hs

/-- The one copy of `2 - 1`. -/
theorem rep_one (P : IProp GF) : ([∗list] _x ∈ List.replicate (2 - 1) (), P) ⊢ P := by
  rw [show (2 : Nat) - 1 = 0 + 1 from rfl, List.replicate_succ]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, -⟩
  iexact H1

/-- A points-to, in two halves. -/
theorem typedPointsto_halves {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) (q : Qp) :
    typedPointsto (GF := GF) l v (DFrac.own q) ⊣⊢
      (l ↦{DFrac.own q.half} v ∗ l ↦{DFrac.own q.half} v) := by
  have h : (DFrac.own q : DFrac) = DFrac.own q.half • DFrac.own q.half := by
    rw [DFrac.op_own, Qp.half_add_half]
  rw [h]
  exact (typedPointsto_dfractional (GF := GF) l v).dfractional _ _

end moves

end mvcc

end EtcdGrove
end Perennial

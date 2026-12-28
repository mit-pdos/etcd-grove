/-
The backend's invariants allocated by its constructor (`backend_init`), once `newBatchTxBuffered`
has begun bbolt's two transactions: the ghost names, the batch lock's resource in its first
state (`st0`: committed and written data `D`, empty buffers), `readTx.mu`'s resource in its first
state (`rv0`, the first interval's read transaction, its `WaitGroup`), `txMu`, the cache, the
stop protocol, and the clients' and the `run` goroutine's shares. Lean-first (no Rocq
counterpart); 2026-10-17, branch `construct`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BmStock
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.HooksLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.HooksLoeb
public import Perennial.ProgramLogic.Bounds
import all Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

/-! ## The first states -/

/-- The read buffer of a new backend. -/
def rb0 : RBuf := ⟨∅, W64 0⟩

/-- The readers' first state: bbolt's data `D`, an empty read buffer. -/
def rv0 (D : Data) : RView := (D, rb0)

/-- The batch transaction's first state: bbolt's data `D` committed and in the write transaction
`tx`, empty buffers, nothing pending. -/
def st0 (D : Data) (tx : Loc) (nm : DBNames) : BSess :=
  { C := D, S := D, R := rb0, W := ⟨∅, ∅⟩, pend := W64 0, ndel := W64 0, tx := tx,
    cnt := ⟨0, 0, 0, 0, false⟩, nm := nm }

theorem bkOf_empty (i : w64) : bkOf (∅ : GMap w64 (List Ent)) i = [] := rfl

theorem rv0_safe (P : BParams) (D : Data) : safeRv P (rv0 D) := by
  intro n i _ _ kc vc e _ he
  simp [rv0, rb0, bkOf_empty] at he

theorem st0_freeOk (P : BParams) (D : Data) (tx : Loc) (nm : DBNames) (hP : P.Wf) : freeOk P (st0 D tx nm) := by
  have hview : viewOf P (st0 D tx nm) = dget D := ovB_empty _ _ _ (fun i => bkOf_empty i)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_, fun _ _ _ _ _ => rfl,
    fun n k _ _ => by show vOf P (D, rb0) n k = dget D n k; unfold vOf; exact congrFun (congrFun (ovB_empty _ _ _ (fun i => bkOf_empty i)) n) k⟩, ?_, rfl, ?_,
    rfl, fun _ _ => rfl⟩
  · intro id es h; simp [st0] at h
  · intro id es h; simp [st0, rb0] at h
  · intro i es h; simp [st0] at h
  · intro i es h; simp [st0, rb0] at h
  · simp [st0]
  · simp [st0]
  · simp [st0]
  · simp [st0]
  · intro _ i; rfl
  · intro _ n _ k
    show dget D n k = ovB P.BT ∅ (viewOf P (st0 D tx nm)) n k
    rw [ovB_empty _ _ _ (fun i => bkOf_empty i), hview]
  · refine ⟨rv0_safe P D, ?_, ?_⟩
    · intro n i _ _
      intro kc vc e _ he; simp [st0, bkOf_empty] at he
    · -- (#92 landing 2a) the writer's contents are the committed data
      intro n _
      exact ⟨fun k v hv => Or.inl hv, fun k v hv hn => (by
        change (bktOf D n).lookup k = none at hn; change (bktOf D n).lookup k = some v at hv
        rw [hv] at hn; cases hn), id⟩
  · intro n k _ i _ v hv
    rw [show bkOf (st0 D tx nm).W.bks i = [] from bkOf_empty i] at hv
    simp [lastVal] at hv
  · simp only [st0]; exact hP.2.1
  · intro n i _ _; rfl

/-- (A1 of `auth-schema-srv`) The first state agrees with the readers on the tracked buckets. -/
theorem st0_trkOk (P : BParams) (D : Data) (tx : Loc) (nm : DBNames) : trkOk P (st0 D tx nm) tkIdle := by
  have hview : viewOf P (st0 D tx nm) = dget D := ovB_empty _ _ _ (fun i => bkOf_empty i)
  refine ⟨fun n _ => ⟨fun i _ => bkOf_empty i, fun k => by rw [hview]; rfl⟩,
    fun _ n _ => ⟨fun i _ => bkOf_empty i, rfl⟩, fun _ _ _ => Or.inl rfl⟩

theorem st0_bgOk (P : BParams) (D : Data) (tx : Loc) (nm : DBNames) : bgOk P (st0 D tx nm) true wbInit 0 0 := by
  refine ⟨?_, Nat.le_refl 0, ?_, ?_, ⟨Or.inl rfl, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_, st0_trkOk P D tx nm,
    fun _ _ _ => rfl⟩
  · simp only [st0, rb0, wbInit]; word
  · simp [st0]
  · simp [st0]
  · simp [st0]
  · intro i; simp [st0, rb0, bkOf_empty]
  · intro nm i _ _; simp [st0, bkOf_empty]
  · intro _; simp only [st0]; refine ⟨by word, fun h => absurd rfl h⟩
  · simp only [st0, rb0]; word

/-! ## The invariants -/

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

instance tmTok_fractional (γ : BNames) : Fractional (fun q => tmTok (GF := GF) γ q) where
  fractional q1 q2 := by
    unfold tmTok
    constructor
    · iintro Ha
      icases ghostVar_split γ.txa () q1 q2 $$ Ha with ⟨Ha1, Ha2⟩
      iframe
    · iintro ⟨Ha1, Ha2⟩
      icombine Ha1 Ha2 as Ha
      iframe

instance ptOwn_fractional {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) :
    Fractional (fun q => typedPointsto (GF := GF) l v (DFrac.own q)) where
  fractional q1 q2 := typedPointsto_frac_add l v q1 q2

/-- A broadcast channel's owner also has its persistent `Unknown` view. -/
theorem bchan_dup_unknown (ch : GoChan) (γ : ChanNames) (Q : IProp GF) (st : Broadcast) :
    ownBroadcastChan (GF := GF) ch γ Q st ⊢
      ownBroadcastChan ch γ Q st ∗ ownBroadcastChan ch γ Q .Unknown := by
  iintro H
  icases ownBroadcastChan_open _ _ _ _ $$ H with ⟨%γch, #Hi, Ht⟩
  isplitl [Ht]
  · iapply ownBroadcastChan_close _ _ _ st γch
    iframe Hi Ht
  · iapply ownBroadcastChan_close _ _ _ .Unknown γch
    iframe Hi

/-- Zipping three lists of reader resources into reader tokens. -/
theorem rep_zip (n : Nat) (A B : IProp GF) (γ : GName) :
    ([∗list] _x ∈ List.replicate n (), A) ∗ ([∗list] _x ∈ List.replicate n (), B) ∗
      ownToks γ n ⊢ [∗list] _x ∈ List.replicate n (), iprop(A ∗ B ∗ ownToks γ 1) := by
  induction n with
  | zero =>
    simp only [List.replicate]
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | succ n ih =>
    simp only [List.replicate]
    iintro ⟨Ha, Hb, Ht⟩
    icases BigSepL.bigSepL_cons.1 $$ Ha with ⟨Ha1, Ha⟩
    icases BigSepL.bigSepL_cons.1 $$ Hb with ⟨Hb1, Hb⟩
    icases (ownToks_add 1 n γ).1 $$ Ht with ⟨Ht, Ht1⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha1 Hb1 Ht1]
    · iframe
    · iapply ih $$ [$Ha $Hb $Ht]

/-- **The tracked buckets' names a fresh backend's ghost map has** (`γ.rbD`, decision 3): those of
`rbData P D` and the table's tracked buckets (every bucket a session can write). -/
def rbDomOf (P : BParams) (D : Data) : GMap GoString Unit :=
  GMap.domSet (rbData P D) ∪ GMap.domSet (P.BT.filter (fun n _ => P.RB n))

/-- A name outside `rbDomOf` is absent from the tracked buckets of `D`. -/
theorem rbDomOf_absent (P : BParams) (D : Data) :
    ∀ n, (fun _ => True) n → (rbDomOf P D).lookup n = none → (rbData P D).lookup n = none := by
  intro n _ h
  have h' : (((rbData P D).lookup n).map (fun _ => ())).or
      (((P.BT.filter (fun n _ => P.RB n)).lookup n).map (fun _ => ())) = none := h
  cases hr : (rbData P D).lookup n with
  | none => rfl
  | some x => rw [hr] at h'; cases h'

/-- `rbDomOf`'s names are tracked buckets. -/
theorem rbDomOf_rb (P : BParams) (D : Data) :
    ∀ n, (rbDomOf P D).lookup n ≠ none → P.RB n = true := by
  intro n h
  have h' : (((rbData P D).lookup n).map (fun _ => ())).or
      (((P.BT.filter (fun n _ => P.RB n)).lookup n).map (fun _ => ())) ≠ none := h
  cases hrb : P.RB n
  · exfalso; apply h'
    have h1 : (rbData P D).lookup n = none := by simp [rbData_lookup, hrb]
    have h2 : (P.BT.filter (fun n _ => P.RB n)).lookup n = none := by
      show (P.BT.lookup n).filter (fun _ => P.RB n) = none
      cases P.BT.lookup n <;> simp [hrb]
    rw [h1, h2]; rfl
  · rfl

/-- The table's tracked buckets are among `rbDomOf`'s names. -/
theorem rbDomOf_bt (P : BParams) (D : Data) :
    ∀ n i, P.BT.lookup n = some i → P.RB n = true → (rbDomOf P D).lookup n ≠ none := by
  intro n i hi hrb h
  have h' : (((rbData P D).lookup n).map (fun _ => ())).or
      (((P.BT.filter (fun n _ => P.RB n)).lookup n).map (fun _ => ())) = none := h
  have hf : (P.BT.filter (fun n _ => P.RB n)).lookup n = some i := by
    show (P.BT.lookup n).filter (fun _ => P.RB n) = some i
    rw [hi]; simp [hrb]
  rw [hf] at h'
  cases hr : (rbData P D).lookup n <;> rw [hr] at h' <;> cases h'

theorem gv_halves {A : Type} [Pos.Countable A] (γ : GName) (a : A) :
    ghostVar (GF := GF) γ 1 a ⊢ ghostVar γ (1 : Qp).half a ∗ ghostVar γ (1 : Qp).half a := by
  iintro H
  iapply ghostVar_split γ a (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half]
  iexact H

theorem gv_quarters {A : Type} [Pos.Countable A] (γ : GName) (a : A) :
    ghostVar (GF := GF) γ (1 : Qp).half a ⊢
      ghostVar γ (1 : Qp).half.half a ∗ ghostVar γ (1 : Qp).half.half a := by
  iintro H
  iapply ghostVar_split γ a (1 : Qp).half.half (1 : Qp).half.half
  rw [Qp.half_add_half]
  iexact H

theorem dgv_halves {A : Type} [Pos.Countable A] (γ : GName) (a : A) :
    dghostVar (GF := GF) γ (DFrac.own 1) a ⊢
      dghostVar γ (DFrac.own (1 : Qp).half) a ∗ dghostVar γ (DFrac.own (1 : Qp).half) a := by
  iintro H
  iapply dghostVar_split γ a (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact H

theorem dgv_quarters {A : Type} [Pos.Countable A] (γ : GName) (a : A) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half) a ⊢
      dghostVar γ (DFrac.own (1 : Qp).half.half) a ∗ dghostVar γ (DFrac.own (1 : Qp).half.half) a := by
  iintro H
  iapply dghostVar_split γ a (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)
  rw [DFrac.op_own, Qp.half_add_half]
  iexact H

theorem rdMax_split : rdMax = (rdMax - rdSlotsN) + rdSlotsN := by
  unfold rdSlotsN; rw [sync.rwmutex.actualMaxReaders_unseal]; decide

/-- (D67 step 1c) One more than `m` copies give `m` and one. -/
theorem rep_le1 (n m : Nat) (h : m + 1 ≤ n) (A : IProp GF) :
    ([∗list] _x ∈ List.replicate n (), A) ⊢ ([∗list] _x ∈ List.replicate m (), A) ∗ A := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rw [← List.replicate_append_replicate]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H, H2⟩
  iframe H
  simp only [List.replicate]
  icases BigSepL.bigSepL_cons.1 $$ H2 with ⟨H1, -⟩
  iexact H1

/-- The first `m` of `n ≥ m` copies. -/
theorem rep_le (n m : Nat) (h : m ≤ n) (A : IProp GF) :
    ([∗list] _x ∈ List.replicate n (), A) ⊢ [∗list] _x ∈ List.replicate m (), A := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [← List.replicate_append_replicate]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H, -⟩
  iexact H

/-- Once the batch transaction has a slot, the remaining 2^30 − 2
slots cover two independent pools of 2^29 − 1, one for each way the
backend reads the database pointer. -/
theorem bmSlot_init [ThreadBoundLe GF (2 ^ 29)] (γ : BNames) (b : Loc) :
    bmStock (GF := GF) b γ.db ⊢ |={⊤}=> bmSlot γ b := by
  have ht := ThreadBoundLe.le (GF := GF) (2 ^ 29)
  obtain ⟨n, hn, he⟩ : ∃ n : Nat, threadBound GF ≤ n + 1 ∧ rdSlotsN = n + n := by
    refine ⟨2 ^ 29 - 1, by omega, ?_⟩
    unfold rdSlotsN
    rw [sync.rwmutex.actualMaxReaders_unseal]
    decide
  unfold bmStock
  rw [he, ← List.replicate_append_replicate]
  iintro H
  icases BigSepL.bigSepL_append.1 $$ H with ⟨H0, H1⟩
  let R : IProp GF := sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b)
  imod threadPool.initL bmNs 0 R ⊤ n hn $$ H0 with ⟨%g0, #Hp0⟩
  imod threadPool.initL bmNs 1 R ⊤ n hn $$ H1 with ⟨%g1, #Hp1⟩
  imodintro
  unfold bmSlot bmPool
  isplitr
  · iexists g0; iexact Hp0
  iexists g1; iexact Hp1

theorem cacheInv_alloc (γ : BNames) :
    ghostMapAuth (GF := GF) γ.cached 1 (∅ : GMap (w64 × Nat) Bool) ∗
      ghostVar γ.cur (1 : Qp).half (((W64 0, 0) : w64 × Nat), false) ∗
      ghostVar γ.cvw (1 : Qp).half () ⊢ |={⊤}=> cacheInv γ := by
  iintro ⟨Hc, Hcur, Hcvw⟩
  unfold cacheInv
  iapply inv_alloc
  inext
  iexists ∅, ((W64 0, 0) : w64 × Nat), false
  iframe
  isplitr
  · imodintro
    iapply BigSepM.bigSepM_empty.2
    itrivial
  isplitr
  · ipureintro
    refine ⟨fun k' b h => by simp at h, fun _ h => by simp at h⟩
  ileft
  ipureintro; rfl

theorem intvInv_alloc (γ : BNames) (P : BParams) (rtx : Loc) {nm : DBNames} (cm : GoMap) (D : Data) :
    ownMap (GF := GF) cm (DFrac.own 1) (∅ : GMap w64 Loc) ⊢
      |={⊤}=> intvInv γ P rtx nm cm D := by
  iintro Hcm
  unfold intvInv
  imod inv_alloc (bN.@"intv") ⊤ iprop(∃ (M : GMap w64 Loc) (qm : Rat), □ cmFacts γ P rtx nm D M ∗
      ⌜0 ≤ qm ∧ qm ≤ 1⌝ ∗ mapPart cm qm M ∗ tokPart γ (1 - qm)) $$ [Hcm] with #H1
  · inext
    iexists ∅, 1
    isplitr
    · imodintro
      unfold cmFacts
      iapply BigSepM.bigSepM_empty.2
      itrivial
    isplitr
    · ipureintro; exact ⟨by decide, by decide⟩
    unfold mapPart tokPart
    rw [dif_pos (by decide), dif_neg (by grind)]
    iframe
  imodintro
  iframe #

theorem wgInv_alloc (γ : BNames) (rtx : Loc) {nm : DBNames} (D : Data) (db wg : Loc) (γw γo γt : GName) :
    ownTokAuthDfrac (GF := GF) γ.rdt DFrac.discard rdMax ∗ wg ↦ (zero_val sync.WaitGroup) ∗
      ghostMapAuth γo 1 (∅ : GMap Nat Qp) ∗ txLive rtx nm (1 : Qp).half.half (bbolt.TxView.ro D) ∗
      ownToks γ.rdt 0 ∗ rdRest nm ∗ isDB db nm ⊢
      |={⊤}=> wgInv γ rtx nm D wg γw γo γt := by
  iintro ⟨#Ha, Hwg, Ho, Hl, Ht, Hrr, #Hdb⟩
  imod sync.init_WaitGroup (bN.@"wg") wg $$ Hwg with ⟨%γwg, #Hiwg, Hc, Hws⟩
  imod inv_alloc (bN.@"wgi") ⊤ (wgBody γ rtx nm D γwg γw γo γt) $$ [Hc Hws Ho Hl Ht Hrr] with #Hinv
  · inext
    unfold wgBody
    ileft
    iexists (W32 0), ∅, (1 : Qp).half.half
    rw [show sint.nat (W32 0) = 0 from rfl]
    iframe Hc Ho Hl Ht Hrr
    isplitr
    · ipureintro
      refine ⟨by rw [GMap.map_size_empty]; decide, ?_⟩
      rw [qsum_empty]; show (1 : Qp).val / 2 / 2 + 0 = 1 / 4; rw [Qp.val_one]; grind
    ileft
    iexact Hws
  imodintro
  unfold wgInv
  iexists γwg, db
  iframe #

/-- The history of a new backend: its first state. -/
def H0 (D : Data) : GMap (w64 × Nat) RView := (∅ : GMap (w64 × Nat) RView).insert (W64 0, 0) (rv0 D)

theorem H0_facts (D : Data) : (H0 D).lookup (W64 0, 0) = some (rv0 D) ∧
    ∀ k rv', (H0 D).lookup k = some rv' → keyLe k (W64 0, 0) := by
  refine ⟨by simp [H0], ?_⟩
  intro k rv' hk
  unfold H0 at hk
  by_cases he : k = (W64 0, 0)
  · subst he; right; exact ⟨rfl, Nat.le_refl 0⟩
  · simp at hk; exact absurd hk.1.symm he

/-- `readTx.mu`'s resource in a new backend: the first interval, its read transaction `rtx`. -/
theorem rtRes_init (γ : BNames) (P : BParams) (rt rtx wg : Loc) {nm : DBNames} (m cm : GoMap) (D : Data)
    (γw γo γt : GName) :
    structFieldRef txReadBuffer go!"txBuffer" (rbufOf (baseOf rt)) ↦
      ({ buckets' := m } : txBuffer) ∗
    structFieldRef txReadBuffer go!"bufVersion" (rbufOf (baseOf rt)) ↦ (W64 0) ∗
    ownMap m (DFrac.own 1) (∅ : GMap w64 Loc) ∗ rbktOf (baseOf rt) ↦ cm ∗
    ghostVar γ.view (1 : Qp).half.half (vData P (rv0 D)) ∗
    ghostVar γ.rd 1 (⟨rtx, wg, γw, γo, γt, 0, false, true, true, nm⟩ : RdSt) ∗
    ghostVar γ.rvs (1 : Qp).half (rv0 D, false, nm) ∗ ghostVar γ.cln (1 : Qp).half true ∗
    ghostVar γ.cur (1 : Qp).half ((((W64 0), 0) : w64 × Nat), false) ∗
    ghostMapAuth γ.hist 1 (H0 D) ∗ histAt γ (W64 0) 0 (rv0 D) ∗
    rtxOf (baseOf rt) ↦ rtx ∗ rwgOf (baseOf rt) ↦ wg ∗
    ownTokAuthDfrac γ.rdt DFrac.discard rdMax ∗ txLive rtx nm (1 : Qp).half (bbolt.TxView.ro D) ∗
    intvInv γ P rtx nm cm D ∗ wgInv γ rtx nm D wg γw γo γt ∗ ghostVar γw 1 () ∗ ghostVar γt 1 () ∗
    fkRd γ P (rv0 D) ∗ rbrHalves γ P 1 (rv0 D) ∗ ghostVar γ.hkc (1 : Qp).half (hkData P D) ∗
    txLive rtx nm (1 : Qp).half.half (bbolt.TxView.ro D) ⊢
    rtRes (GF := GF) γ P rt 1 ∗ rtPhB γ P rt rtx nm (rv0 D) := by
  iintro ⟨Hrb1, Hrb2, Hm, Hcm, Hv, Hrd, Hrvs, Hcln, Hcur, Hh, #Hh0, Hrtx, Hwg, #Hrdt, Hl, #Hi,
    #Hw, Hgw, Hgt, #Hfk, Hrbr, Hhkc, HlB⟩
  -- a new backend's view is exact
  ihave Hv := viewQ_exact γ _ _ $$ Hv
  -- (I-B; D67 step 1c) the physical points-tos in halves: `readTx.mu`'s and the batch lock's
  ihave Hrbw : rbAt (rbufOf (baseOf rt)) (DFrac.own 1) m ∅ (rv0 D).2 $$ [Hrb1 Hrb2 Hm]
  · unfold rbAt bksAt
    simp only [rv0, rb0]
    rw [GMap.fmap_empty]
    iframe
    iapply bbs_empty
  icases (rbAt_half_split _ m ∅ (rv0 D).2).1 $$ Hrbw with ⟨Hrb, HrbB⟩
  icases (typedPointsto_half_split _ cm 1).1 $$ Hcm with ⟨Hcm, HcmB⟩
  icases (typedPointsto_half_split _ rtx 1).1 $$ Hrtx with ⟨Hrtx, HrtxB⟩
  icases gv_quarters γ.hkc _ $$ Hhkc with ⟨Hhkc, HhkcB⟩
  ihave %Hhk := fkRd_hkRdV γ P (rv0 D) $$ Hfk
  isplitr [HrbB HcmB HrtxB HlB HhkcB]
  rotate_left
  · unfold rtPhB
    iexists m, ∅, cm
    iframe HrbB HcmB HrtxB
    simp only [rv0]
    iframe; iframe #
    ipureintro
    exact ⟨fun id x es h => by simp [rv0, rb0] at h, fun id es h => by simp [rv0, rb0] at h,
      fun i es h => by simp [rv0, rb0] at h, Hhk⟩
  unfold rtRes rtResAt rtRest rtCore rtIntv wgOpen clnPart
  iexists ⟨rtx, wg, γw, γo, γt, 0, false, true, true, nm⟩, rv0 D, H0 D, vData P (rv0 D), m, ∅, cm
  iframe Hrb
  simp only [↓reduceIte, Bool.false_eq_true, rv0, rb0]
  iframe
  iframe #
  isplitr
  · ipureintro; intro id x es h; simp at h
  isplitr
  · ipureintro; intro _ n i _ _; rfl
  isplitr
  · ipureintro
    exact ⟨fun id es h => by simp at h, fun i es h => by simp at h,
      (H0_facts D).1, (H0_facts D).2, fun h => absurd h (by decide), rv0_safe P D⟩
  unfold cacheValid histAt
  iintro !> %i %rv' %hi #Hh' -
  have hi0 : i = 0 := by omega
  subst hi0
  ihave %he := ghostMapElem_agree _ _ _ _ _ _ $$ Hh0 Hh'
  subst he
  iapply thinV_refl

/-- The batch lock's resource in a new backend: free, in its first state. -/
theorem batchFree_initG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t db wtx : Loc) {nm : DBNames} (D : Data)
    (hP : P.Wf) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    txFOf t ↦ wtx ∗ pendOf t ↦ (W64 0) ∗ delOf t ↦ (W64 0) ∗ ownWB (wbOf t) ⟨∅, ∅⟩ ∗
    bF go!"txPostLockInsideApplyHook" b ↦ func.nil ∗
    dghostVar γ.hook (DFrac.own (1 : Qp).half) func.nil ∗
    ownDBN db γ.db nm D ∗ ownWTx wtx nm D D ∗ txDB wtx nm db ∗
    sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗
    ghostVar γ.view (1 : Qp).half.half (vData P (rv0 D)) ∗
    ghostVar γ.rvs (1 : Qp).half (rv0 D, false, nm) ∗ ownTokAuth γ.wb wbInit ∗
    monoNatAuthOwn γ.wbc 1 0 ∗ ghostVar γ.used (1 : Qp).half 0 ∗
    dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
    trkSide γ P (st0 D wtx nm) ∗ fkHalf γ P (st0 D wtx nm) ∗ W ∗ Pk ∗ bDB γ db ∗ bufRc (st0 D wtx nm) ∗
    rtBL γ P b (st0 D wtx nm).nm ((st0 D wtx nm).C, (st0 D wtx nm).R) ∗
    -- (backend-il item (i); I-B, I-L) the lock's view-indexed resource at the first state's view
    Pr (rbData P (st0 D wtx nm).S) ∗ G (st0 D wtx nm).S ⊢
    batchFreeG (GF := GF) G γ P W Pk b t Pr := by
  iintro ⟨Htxf, Hpend, Hdel, Hwb, Hphk, Hhook, Hown, Hwtx, #Hwdb, Hmus, Hv, Hrvs, Hwba, Hwbc, Hused,
    Hopn, Hhkd, Hfkh, HW, HPk, #Hbdb, #Hbr0, HrB, HPr, HG⟩
  unfold batchFreeG
  ileft
  iexists st0 D wtx nm, db
  unfold batchPhys batchGhostAt
  isplitl [Htxf Hpend Hdel Hwb Hphk Hhook Hown Hwtx Hmus HrB]
  · iexists func.nil
    iframe HrB
    simp only [st0]
    iframe
    iframe #
  isplitl [Hv Hrvs Hwba Hwbc Hused Hopn Hhkd Hfkh]
  · ihave Hv := batchViewQ_of_exact γ P (st0 D wtx nm) (dlsW_exact (st := st0 D wtx nm) rfl rfl) $$ [Hv]
    · simp only [st0, rv0, rb0] at *; iexact Hv
    iframe Hv
    simp only [st0, rv0]
    iexists wbInit, 0, 0
    iframe
    iframe Hbr0
    ipureintro
    exact st0_bgOk P D wtx nm
  iframe
  ipureintro
  exact st0_freeOk P D wtx nm hP

/-- The stop protocol of a new backend (G1 (β): at its mode tag `t`). -/
theorem stop_init (γ : BNames) (P : BParams) (W Pk : IProp GF) (sc dc : GoChan) (γsc γdc : ChanNames)
    (b : Loc) (t : Option Fs.Ino) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗
    isChan sc γsc Unit ∗ ownChan γsc Unit .Idle ∗ isChan dc γdc Unit ∗ ownChan γdc Unit .Idle ∗
    dghostVar γ.sdn (DFrac.own 1) false ∗ savedPropOwn γ.rq (DFrac.own 1) iprop(True) ∗ bModeTag γ t ⊢
    |={⊤}=> isStopChansAtM (GF := GF) γ P W Pk b sc dc γsc γdc t Pr ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P W Pk t) .Pending := by
  iintro ⟨#Hsc, #Hdc, #Hscc, Hsco, #Hdcc, Hdco, Hsdn, Hrq, #Htag⟩
  ihave ⟨Hrq1, Hrq2⟩ : iprop(savedPropOwn (GF := GF) γ.rq (DFrac.own (1 : Qp).half) iprop(True) ∗
      savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True)) $$ [Hrq]
  · iapply ((saved_prop_fractional γ.rq iprop(True)).fractional (1 : Qp).half (1 : Qp).half).1
    rw [Qp.half_add_half]; iexact Hrq
  imod alloc_broadcast_chan (E := ⊤) (stopQ γ) γsc sc $$ Hscc Hsco with Hsb
  icases bchan_dup_unknown _ _ _ _ $$ Hsb with ⟨Hsb, #Hsbu⟩
  imod alloc_broadcast_chan (E := ⊤) (bDoneEscM γ P W Pk t) γdc dc $$ Hdcc Hdco with Hdb
  icases bchan_dup_unknown _ _ _ _ $$ Hdb with ⟨Hdb, #Hdbu⟩
  imod inv_alloc (bN.@"stop") ⊤
    iprop((ownBroadcastChan sc γsc (stopQ γ) .Pending ∗ dghostVar γ.sdn (DFrac.own 1) false ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True) ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True)) ∨
     (ghostVar γ.cls (1 : Qp).half () ∗
       ((dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗ stopReq γ P W Pk b Pr) ∨ runTok γ)))
    $$ [Hsb Hsdn Hrq1 Hrq2] with #Hinv
  · inext; ileft; iframe
  imodintro
  iframe Hdb
  unfold isStopChansAtM stopInv
  iframe #

/-- Guarded twin of `stop_init` allocating `stopInvG G`. -/
theorem stop_initG (G : Data → IProp GF) (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (sc dc : GoChan) (γsc γdc : ChanNames) (b : Loc) (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗
    isChan sc γsc Unit ∗ ownChan γsc Unit .Idle ∗ isChan dc γdc Unit ∗ ownChan γdc Unit .Idle ∗
    dghostVar γ.sdn (DFrac.own 1) false ∗ savedPropOwn γ.rq (DFrac.own 1) iprop(True) ∗ bModeTag γ t ⊢
    |={⊤}=> isStopChansAtMG (GF := GF) G γ P W Pk b sc dc γsc γdc t Pr ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P W Pk t) .Pending := by
  iintro ⟨#Hsc, #Hdc, #Hscc, Hsco, #Hdcc, Hdco, Hsdn, Hrq, #Htag⟩
  ihave ⟨Hrq1, Hrq2⟩ : iprop(savedPropOwn (GF := GF) γ.rq (DFrac.own (1 : Qp).half) iprop(True) ∗
      savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True)) $$ [Hrq]
  · iapply ((saved_prop_fractional γ.rq iprop(True)).fractional (1 : Qp).half (1 : Qp).half).1
    rw [Qp.half_add_half]; iexact Hrq
  imod alloc_broadcast_chan (E := ⊤) (stopQ γ) γsc sc $$ Hscc Hsco with Hsb
  icases bchan_dup_unknown _ _ _ _ $$ Hsb with ⟨Hsb, #Hsbu⟩
  imod alloc_broadcast_chan (E := ⊤) (bDoneEscM γ P W Pk t) γdc dc $$ Hdcc Hdco with Hdb
  icases bchan_dup_unknown _ _ _ _ $$ Hdb with ⟨Hdb, #Hdbu⟩
  imod inv_alloc (bN.@"stop") ⊤
    iprop((ownBroadcastChan sc γsc (stopQ γ) .Pending ∗ dghostVar γ.sdn (DFrac.own 1) false ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True) ∗
        savedPropOwn γ.rq (DFrac.own (1 : Qp).half) iprop(True)) ∨
     (ghostVar γ.cls (1 : Qp).half () ∗
       ((dghostVar γ.opn (DFrac.own (1 : Qp).half) false ∗ stopReqG G γ P W Pk b Pr) ∨ runTok γ)))
    $$ [Hsb Hsdn Hrq1 Hrq2] with #Hinv
  · inext; ileft; iframe
  imodintro
  iframe Hdb
  unfold isStopChansAtMG stopInvG
  iframe #

/-- A guard from a list of reader slots. -/
theorem rep_guard (n : Nat) (hn : 0 < n) (rw : Loc) (Q : Qp → IProp GF) :
    ([∗list] _x ∈ List.replicate n (), sync.ownRWMutex rw Q) ⊢
      ([∗list] _x ∈ List.replicate n (), sync.ownRWMutex rw Q) ∗ sync.isRWMutexGuard rw Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [List.replicate]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
  icases sync.ownRWMutex_guard rw Q $$ H1 with ⟨H1, #Hg⟩
  iframe Hg
  iapply BigSepL.bigSepL_cons.2
  iframe

/-- One element of a nonempty list of copies. -/
theorem rep_one (n : Nat) (hn : 0 < n) (A : IProp GF) :
    ([∗list] _x ∈ List.replicate n (), A) ⊢ A := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [List.replicate]
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, -⟩
  iexact H1

theorem actualMaxReaders_pos' : 0 < Int.toNat sync.rwmutex.actualMaxReaders := by
  rw [sync.rwmutex.actualMaxReaders_unseal]; omega

/-- I-B. The allocator bundles one backend reader token per slot. Both guarded
constructors return this stock at `rdSlotsN`, independently of bucket ownership. -/
abbrev backendReaderTokens (n : Nat) (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate n (), rdTok γ P b)

/-- Reader tokens from the slots and the readers' budget tokens. -/
theorem rep_rdTok (n : Nat) (γ : BNames) (P : BParams) (b rt tm : Loc) :
    bmSlot γ b ∗ bF go!"readTx" b ↦□ rt ∗ rtmuOf (baseOf rt) ↦□ tm ∗
      ([∗list] _x ∈ List.replicate n (),
        iprop(sync.ownRWMutex (rmuOf (baseOf rt)) (rtRes γ P rt) ∗
          sync.ownRWMutex tm (fun q => tmTok γ q) ∗ ownToks γ.rdt 1)) ⊢
      backendReaderTokens (GF := GF) n γ P b := by
  unfold backendReaderTokens
  induction n with
  | zero =>
    simp only [List.replicate]
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | succ n ih =>
    simp only [List.replicate]
    iintro ⟨#Hbm, #Hrt, #Htm, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨⟨Hr, Ht, Hk⟩, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hr Ht Hk]
    · unfold rdTok crTok
      iexists rt
      isplitr
      · iexact Hrt
      isplitl [Hr]
      · iexact Hr
      isplitl [Ht Hk]
      · iexists rt, tm
        isplitr
        · iexact Hrt
        isplitr
        · iexact Htm
        iframe Ht Hk
      iexact Hbm
    · iapply ih $$ [$Hbm $Hrt $Htm $H]

end alloc
section alloc2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (#92 landing 2a; 2a-bis B2) **The commit invariant's halves of the mark and the delete variable**, fresh: the
mark unset, the delete variable at no deleted entry. (#92 landing 2b-3 stage 2) In both modes (`cmtFresh`). -/
def dmarkFresh (γ : BNames) : IProp GF :=
  iprop(ghostVar γ.dmark (1 : Qp).half (none : Option Data) ∗
    ∃ X : GMap (GoString × GoString) GoString, ghostVar γ.dpd (1 : Qp).half (some X) ∗ ⌜∀ nk, X.lookup nk = none⌝)

/-- The fresh halves are the mark at any committed data (unset, nothing deleted). -/
theorem dmarkFresh_ok (γ : BNames) (P : BParams) (D : Data) : dmarkFresh (GF := GF) γ ⊢ dmarkOk γ P D := by
  unfold dmarkFresh dmarkOk
  iintro ⟨Hdm, %X, Hdp, %hX⟩
  iexists none, some X
  iframe Hdm Hdp
  ipureintro
  refine ⟨fun h => absurd rfl h, fun X' hX' n k hnk => ?_, fun D0 h => by cases h⟩
  cases hX'
  exact absurd (hX (n, k)) hnk

/-- (G1 (β), the crash-mode `New`) **A fresh commit invariant's parts**, which the constructor allocates and
its mode's commit invariant takes: the registry's names (`cmtNames`) with an empty registry and a zero commit
counter, the readers' lower bound of the compaction keys' flag at `D`, and the crash record's whole token (`recTokF`;
the plain mode drops it); (#92 landing 2b-3 stage 2) the mark's fresh halves (`dmarkFresh`, both modes). -/
def cmtFresh (γ : BNames) (P : BParams) (D : Data) : IProp GF :=
  iprop(∃ gm gc : GName, cmtNames γ gm gc ∗ ghostMapAuth gm 1 (∅ : GMap Nat (GName × GName × Nat)) ∗
    monoNatAuthOwn gc 1 0 ∗ fkRd γ P (rv0 D) ∗ recTokF γ ∗ dmarkFresh γ)

/-- An allocation with a frame given back (the crash modes' allocations, with the lent batch lock's database). -/
theorem fupd_alloc_frame {A B C : IProp GF} (h : A ⊢ |={⊤}=> B) : A ∗ C ⊢ |={⊤}=> (B ∗ C) := by
  iintro ⟨HA, HC⟩
  imod h $$ HA with HB
  imodintro
  iframe HB HC

/-- (#92 landing 2a) **What the constructor lends the commit invariant's allocation**: the batch lock's share of the
current generation `gd` (which pins the invariant's half at `gd`, `dbHalfAt`), given back. (#92 landing 2b-3 stage 2:
the mark's halves moved into `cmtFresh`, for both modes; the mode is unused since.) -/
def dmFresh (γ : BNames) (_md : BMode HasLC.hasLC GF) (gd : Gen) : IProp GF :=
  iprop(genCur γ.db (1 : Qp).half.half (some gd))

/-- (G1 (β)) **The plain commit invariant** from the committed data's other half and the fresh parts; (#92 landing 2a)
with the batch lock's share of the current generation `gd` (pinning the half at it, given back) and the mark's fresh
halves. (#92 landing 2b-1) And the plain mode's quarter of the current file, in its invariant (`inoInvP`). -/
theorem cmt_alloc_plain (γ : BNames) (P : BParams) (W Pk : IProp GF) (D : Data) (gd : Gen) (i : Fs.Ino)
    (Hk : Data → IProp GF := fun _ => iprop(True)) (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    dbHalf γ.db D ∗ cmtFresh γ P D ∗ genCur γ.db (1 : Qp).half.half (some gd) ∗
      inoCur γ.db (1 : Qp).half.half i ⊢
      |={⊤}=> (cmtInvM γ P W Pk (BMode.plain : BMode HasLC.hasLC GF) Hk Pr ∗ genCur γ.db (1 : Qp).half.half (some gd)) := by
  iintro ⟨Hhalf, Hf, Hgc, Hq⟩
  imod (inv_alloc inoN ⊤ iprop(∃ i : Fs.Ino, inoCur γ.db (1 : Qp).half.half i)) $$ [Hq] with #HinoI
  · inext; iexists i; iexact Hq
  iunfold cmtFresh at Hf
  icases Hf with ⟨%gm, %gc, #Hn, Hregm, Hregc, #Hfkr, -, Hdmf⟩
  icases dbHalf_dbHalfAt γ.db gd _ D $$ [$Hgc $Hhalf] with ⟨Hgc, Hhalf⟩
  imod (inv_alloc cmtN ⊤ (cmtBody γ P W Pk)) $$ [Hhalf Hregm Hregc Hdmf] with #Hinv
  · inext
    unfold cmtBody cmtRegs
    ileft
    iexists D, gd
    isplitl [Hhalf]
    · ileft; iexact Hhalf
    isplitr
    · rw [show ((D, (⟨∅, W64 0⟩ : RBuf)) : RView) = rv0 D from rfl]
      iexact Hfkr
    isplitl [Hregm Hregc]
    · iexists gm, gc, 0, ∅
      iframe Hregc Hregm
      isplitr
      · iexact Hn
      iapply BigSepM.bigSepM_empty.2
      iempintro
    iapply dmarkFresh_ok γ P D $$ Hdmf
  imodintro
  iframe Hgc
  simp only [cmtInvM, cmtInv, inoInvP]; iframe Hinv HinoI

-- `recInv`, `bkRecAt` and `bkRecAt_crash`: in `InvNew.lean` (B4-R route R, 2026-12-05: `newFileM`'s update names them).

/-- Keep the identity of the last-commit predicate for a bulk
reader. The backend still receives its usual existential handle. -/
theorem cmtInvLastR_allocNamed (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) (D : Data)
    (Last : Data → IProp GF) (Ht : ∀ D, Timeless (Last D)) :
    (Last D ∗ cmtLastLawRLC γ P W Pkh Pr KB Hk Last) ∗
    cmtFresh γ P D ∗ (▷ (inoCur γ.db (1 : Qp).half.half i0 ∗ dbCrashKeep γ.db i0 D D ∗ KB D D) ∨
      ▷ (crashed ∗ token γt)) ⊢
      |={⊤ \ ↑(bN.@"rec")}=> cmtInvLastR γ P W Pk Pkh Pr KB γt Hk ∗
        inv cmtN iprop(cmtBodyLast γ P W Pk KB γt Last ∨ (crashed ∗ token γt)) := by
  iintro ⟨⟨HL, #Hlaw⟩, Hf, Hb⟩
  iunfold cmtFresh at Hf
  icases Hf with ⟨%gm, %gc, #Hn, Hregm, Hregc, #Hfkr, Hrt, Hdmf⟩
  imod inv_alloc cmtN (⊤ \ ↑(bN.@"rec")) iprop(cmtBodyLast γ P W Pk KB γt Last ∨ (crashed ∗ token γt))
    $$ [Hb Hregm Hregc Hrt HL Hdmf] with #Hinv
  rotate_left
  · imodintro
    isplitl
    rotate_left
    · iexact Hinv
    unfold cmtInvLastR
    iexists Last
    iframe Hlaw Hinv
    ipureintro; exact Ht
  icases Hb with (Hb | Hcr)
  rotate_left
  · inext; iright; iexact Hcr
  inext
  icases Hb with ⟨Hq, Hrec, HK⟩
  ileft
  unfold cmtBodyLast
  ileft
  iexists D, D, i0
  iframe Hq Hrec HK HL
  isplitr
  · rw [show ((D, (⟨∅, W64 0⟩ : RBuf)) : RView) = rv0 D from rfl]
    iexact Hfkr
  isplitl [Hregm Hregc]
  · unfold cmtRegs
    iexists gm, gc, 0, ∅
    iframe Hregc Hregm
    isplitr
    · iexact Hn
    iapply BigSepM.bigSepM_empty.2
    iempintro
  iframe Hrt
  iapply dmarkFresh_ok γ P D $$ Hdmf


/-- Allocate at the constructor's mask from the actual NewAlloc resources.
The handoff may already have crashed. In that case neither the payload
nor the file is requested again. -/
theorem cmtInvLastR_alloc (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (γt : GName) (Hk : Data → IProp GF) (D : Data) :
    (∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗ Last D ∗ cmtLastLawRLC γ P W Pkh Pr KB Hk Last) ∗
    cmtFresh γ P D ∗ (▷ (inoCur γ.db (1 : Qp).half.half i0 ∗ dbCrashKeep γ.db i0 D D ∗ KB D D) ∨
      ▷ (crashed ∗ token γt)) ⊢
      |={⊤ \ ↑(bN.@"rec")}=> cmtInvLastR γ P W Pk Pkh Pr KB γt Hk := by
  iintro ⟨⟨%Last, %Ht, HL, #Hlaw⟩, Hf, Hb⟩
  imod cmtInvLastR_allocNamed γ P W Pk Pkh Pr i0 KB γt Hk D Last Ht $$ [$HL $Hlaw $Hf $Hb] with ⟨Hinv, -⟩
  imodintro
  iexact Hinv

/-- I-L, I-B. Seed the commit invariant with the law at the hook's held
resource. The record remembers that resource in both races with recovery. -/
theorem cmt_alloc_crash_lastNamed (γ : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (D : Data) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (gh : GName) (nm : DBNames) (gd : Gen) (hgd : gd.names = nm)
    (hns : nm.ns = γ.db.ns)
    (Pr : Data → IProp GF) (Hk Last : Data → IProp GF) (ht : ∀ S, Timeless (Last S)) :
    (recInv nm i0 D KB gh P W Pk IC Out gic gout γt gq ∗ ghostVar gh 1 ()) ∗ genCur γ.db (1 : Qp).half (some gd) ∗
      onFs (GF := GF) iprop(bbolt.boltIno nm i0) ∗ inoCur γ.db (1 : Qp).half.half i0 ∗ inoPark γ.db i0 gq ∗
      (kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out) ∗
      (Last D ∗
        cmtLastLawRLC γ P (W γ) (Pkh γ) Pr KB Hk Last) ∗ bModeGic γ gic ∗ bModeGout γ gout ∗ cmtFresh γ P D ⊢
      |={⊤}=> cmtInvMH γ P (W γ) (Pk γ) (Pkh γ) Pr
        (BMode.crash i0 KB IC Out gic gout γt gq rfl hKBt : BMode HasLC.hasLC GF) Hk ∗
        inv cmtN iprop(cmtBodyLast γ P (W γ) (Pk γ) KB γt Last ∨ (crashed ∗ token γt)) := by
  iintro ⟨⟨#Hri, Htok⟩, Hgc, Hino, Hq, #Htag, ⟨#Hks, #Hsy, #Hsp, #Hso⟩, Hl, #Hg, #Hgo, Hf⟩
  iunfold recInv at Hri
  iinv Hri with Hb Hclose
  icases Hb with (Hb | ⟨>Htok', -⟩ | ⟨Hcr, Htk⟩)
  rotate_left
  · ihave %Hv := ghostVar_valid_2 gh () 1 () 1 $$ Htok Htok'
    exfalso
    have : ((1 : Qp) : Rat) + 1 ≤ 1 := Hv.1
    have : (0 : Rat) < (1 : Qp) := (1 : Qp).2
    grind
  · imod cmtInvLastR_allocNamed γ P (W γ) (Pk γ) (Pkh γ) Pr i0 KB γt Hk D Last ht
      $$ [Hl Hf Hcr Htk] with ⟨#Hinv, #Hnamed⟩
    · iframe Hl Hf
      iright; inext; iframe Hcr Htk
    imod Hclose $$ [Htok] with -
    · inext; iright; ileft; iframe Htok; iexists γ, Hk, Pr, Pkh γ
      unfold cmtInvKcH
      iframe Hks Hsy Hg Hsp Hgo Hso Hinv Htag
      ipureintro; exact hns.symm
    unfold cmtInvMH cmtInvKcH
    dsimp only
    imodintro
    iframe Hks Hsy Hg Hsp Hgo Hso Hinv Hnamed
  imod cmtInvLastR_allocNamed γ P (W γ) (Pk γ) (Pkh γ) Pr i0 KB γt Hk D Last ht
    $$ [Hl Hf Hb Hgc Hino Hq] with ⟨#Hinv, #Hnamed⟩
  · iframe Hl Hf
    ileft
    inext
    icases Hb with ⟨Hr, HK⟩
    iframe HK Hq
    subst hgd
    iapply dbCrashKeep_of_R γ.db gd i0 D D
    iframe Hgc Hr Hino
    ipureintro; exact hns
  imod Hclose $$ [Htok] with -
  · inext; iright; ileft; iframe Htok; iexists γ, Hk, Pr, Pkh γ
    unfold cmtInvKcH
    iframe Hks Hsy Hg Hsp Hgo Hso Hinv Htag
    ipureintro; exact hns.symm
  unfold cmtInvMH cmtInvKcH
  dsimp only
  imodintro
  iframe Hks Hsy Hg Hsp Hgo Hso Hinv Hnamed

/-- Forget the identity of Last when the caller needs only the commit law. -/
theorem cmt_alloc_crash_lastH (γ : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF) (D : Data) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (gh : GName) (nm : DBNames) (gd : Gen) (hgd : gd.names = nm)
    (hns : nm.ns = γ.db.ns)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) (Hk : Data → IProp GF := fun _ => iprop(True)) :
    (recInv nm i0 D KB gh P W Pk IC Out gic gout γt gq ∗ ghostVar gh 1 ()) ∗ genCur γ.db (1 : Qp).half (some gd) ∗
      onFs (GF := GF) iprop(bbolt.boltIno nm i0) ∗ inoCur γ.db (1 : Qp).half.half i0 ∗ inoPark γ.db i0 gq ∗
      (kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out) ∗
      (∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗ Last D ∗
        cmtLastLawRLC γ P (W γ) (Pkh γ) Pr KB Hk Last) ∗ bModeGic γ gic ∗ bModeGout γ gout ∗ cmtFresh γ P D ⊢
      |={⊤}=> cmtInvMH γ P (W γ) (Pk γ) (Pkh γ) Pr
        (BMode.crash i0 KB IC Out gic gout γt gq rfl hKBt : BMode HasLC.hasLC GF) Hk := by
  iintro ⟨Hri, Hgc, Hino, Hq, Htag, Hstep, ⟨%Last, %ht, HL, #Hlaw⟩, Hg, Hgo, Hf⟩
  imod cmt_alloc_crash_lastNamed γ P W Pk Pkh D i0 KB IC Out gic gout γt gq hKBt gh nm gd hgd hns
    Pr Hk Last ht $$ [Hri Hgc Hino Hq Htag Hstep HL Hg Hgo Hf] with ⟨Hinv, -⟩
  · iframe Hri Hgc Hino Hq Htag Hstep HL Hlaw Hg Hgo Hf
  imodintro
  iexact Hinv

/-- I-L, I-B. Seed the live row once the backend names have been chosen.
The record keeps its forward link even if a crash won the race. (backend-il item (i), ledger 2026-12-12 "the backend
opener at a caller's `Pr` and `Hk`") At the lock's view-indexed resource `Pr` and the hook's certificate `Hk`. -/
theorem cmt_alloc_crash_last (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (D : Data) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (gh : GName) (nm : DBNames) (gd : Gen) (hgd : gd.names = nm)
    (hns : nm.ns = γ.db.ns)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) (Hk : Data → IProp GF := fun _ => iprop(True)) :
    (recInv nm i0 D KB gh P W Pk IC Out gic gout γt gq ∗ ghostVar gh 1 ()) ∗ genCur γ.db (1 : Qp).half (some gd) ∗
      onFs (GF := GF) iprop(bbolt.boltIno nm i0) ∗ inoCur γ.db (1 : Qp).half.half i0 ∗ inoPark γ.db i0 gq ∗
      (kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out) ∗
      (∃ Last : Data → IProp GF, ⌜∀ D, Timeless (Last D)⌝ ∗ Last D ∗
        cmtLastLawRLC γ P (W γ) (Pk γ) Pr KB Hk Last) ∗ bModeGic γ gic ∗ bModeGout γ gout ∗ cmtFresh γ P D ⊢
      |={⊤}=> cmtInvM γ P (W γ) (Pk γ)
        (BMode.crash i0 KB IC Out gic gout γt gq rfl hKBt : BMode HasLC.hasLC GF) Hk Pr := by
  exact cmt_alloc_crash_lastH γ P W Pk Pk D i0 KB IC Out gic gout γt gq hKBt gh nm gd hgd hns Pr Hk

/-- (G1 (β)) **The crash-mode commit invariant** from the record's handoff (with its token) and the fresh
parts, in one ghost step: the record and the payload move from `recInv` (the token and the forward link to the new
invariant in their place) into `cmtInvKc`'s running branch, at the committed data `D` with the fallback `D`; if a
crash handler already took the record (the handoff's crashed side), the commit invariant starts on its crashed side
with the token found there. -/
theorem cmt_alloc_crash (γ : BNames) (P : BParams) (W Pk : BNames → IProp GF) (D : Data) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (gh : GName) (nm : DBNames) (gd : Gen) (hgd : gd.names = nm)
    (hns : nm.ns = γ.db.ns) :
    (recInv nm i0 D KB gh P W Pk IC Out gic gout γt gq ∗ ghostVar gh 1 ()) ∗ genCur γ.db (1 : Qp).half (some gd) ∗
      onFs (GF := GF) iprop(bbolt.boltIno nm i0) ∗ inoCur γ.db (1 : Qp).half.half i0 ∗ inoPark γ.db i0 gq ∗
      (kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out) ∗
      kbCmtLaw γ P (W γ) (Pk γ) KB ∗ bModeGic γ gic ∗ bModeGout γ gout ∗ cmtFresh γ P D ⊢
      |={⊤}=> cmtInvM γ P (W γ) (Pk γ)
        (BMode.crash i0 KB IC Out gic gout γt gq rfl hKBt : BMode HasLC.hasLC GF) := by
  iintro ⟨Hr, Hgc, Hino, Hq, #Htag, Hs, #Hl, #Hg, #Hgo, Hf⟩
  iapply cmt_alloc_crash_last γ P W Pk D i0 KB IC Out gic gout γt gq hKBt gh nm gd hgd hns
  iframe Hr Hgc Hino Hq Htag Hs
  isplitr [Hf]
  rotate_left
  · iframe Hg Hgo Hf
  iexists (fun _ : Data => (iprop(True) : IProp GF))
  isplitr
  · ipureintro; intro D; infer_instance
  isplitr
  · itrivial
  iapply cmtLastLawRLC_of_cmtLastLawR
  iapply cmtLastLawR_of_kbCmtLawR
  iapply kbCmtLawR_of
  iexact Hl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The guarded hook takes the ordinary lock resource and returns its
held form, which the commit law can inspect before unlock. -/
def hooksOkGH (G : BNames → Data → IProp GF) (P : BParams) (W Pk Pkh : BNames → IProp GF)
    (h : GoInterface) (Pr Hk : BNames → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (γ : BNames) (b t : Loc),
    ▷ isBackendSG (G γ) γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) -∗
    bF go!"batchTx" b ↦□ t -∗
    hooksSpecHG (G γ) γ P (Pk γ) (Pkh γ) iprop(True) b t h (Pr γ) (Hk γ))

instance hooksOkGH_persistent (G : BNames → Data → IProp GF) (P : BParams) (W Pk Pkh : BNames → IProp GF)
    (h : GoInterface) (Pr Hk : BNames → Data → IProp GF) :
    Persistent (hooksOkGH G P W Pk Pkh h Pr Hk) := by
  unfold hooksOkGH; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- I-B, I-F. The constructor closes the hook recursion at the guarded lock.
After release this has the ordinary named held resources. -/
def hooksOkG (G : BNames → Data → IProp GF) (P : BParams) (W Pk : BNames → IProp GF)
    (h : GoInterface) (Pr Hk : BNames → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (γ : BNames) (b t : Loc),
    ▷ isBackendSG (G γ) γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) -∗
    bF go!"batchTx" b ↦□ t -∗
    hooksSpecHG (G γ) γ P (Pk γ) (Pk γ) iprop(True) b t h (Pr γ) (Hk γ))

instance hooksOkG_persistent (G : BNames → Data → IProp GF) (P : BParams) (W Pk : BNames → IProp GF)
    (h : GoInterface) (Pr Hk : BNames → Data → IProp GF) :
    Persistent (hooksOkG G P W Pk h Pr Hk) := by
  unfold hooksOkG; infer_instance

theorem hooksOkG_true (P : BParams) (W Pk : BNames → IProp GF)
    (h : GoInterface) (Pr Hk : BNames → Data → IProp GF) :
    hooksOk P W Pk h Pr Hk ⊢ hooksOkG (fun _ _ => iprop(True)) P W Pk h Pr Hk := by
  unfold hooksOkG hooksOk
  iintro #Hok !> %γ %b %t #Hb #Ht
  ihave #Hb' : ▷ isBackend γ P (W γ) (Pk γ) b (Pr γ) $$ []
  · inext
    iapply isBackendS_isBackend γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk := Hk γ)
    iapply isBackendSG_release (fun _ => iprop(True)) γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) $$ Hb
    iintro !> %_; itrivial
  ihave #Hs := Hok $$ %γ %b %t Hb' Ht
  ihave #Hspec := hooksSpecH_of_hooksSpec γ P (Pk γ) b t h (Pr γ) (Hk γ) $$ Hs
  unfold hooksSpecH hooksSpecHG
  icases Hspec with (Hnil | ⟨%ho, %he, #Hrun⟩)
  · ileft; iexact Hnil
  iright; iexists ho
  isplitr; · ipureintro; exact he
  iintro !> %st %stop %m %u %Φ !> ⟨-, Hpre⟩ HΦ
  iapply Hrun $$ %st %stop %m %u Hpre
  iintro !> ⟨%st', Hpost⟩
  iapply HΦ; iexists st'; iframe Hpost

/-- I-B, I-F. The clients' shares and file identity stay the same while the batch
guard protects the opening transaction. -/
def newPostKMG (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the lock's `Pr` and the hook's certificate `Hk`
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendSG (G γ) γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) ∗ isStopChansMG (G γ) γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗
    rbOwn γ (rbData P D) ∗ backendReaderTokens rdSlotsN γ P b ∗
    dlInit γ ∗ fkCl γ P D ∗ srSlot γ b ∗ rbClaimToks γ P (fun _ => True) ∗
    -- (claim tie step 4, G1(a) part 2, ledger 2026-12-08) the client's half of the open-value keys' flag, at `0`,
    -- with the open's record
    okCl γ P D)

theorem newPostKMG_release (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams)
    (W Pk K : BNames → IProp GF) (b : Loc) (D : Data) (t : Option Fs.Ino)
    (Pr Hk : BNames → Data → IProp GF) :
    newPostKMG G γ P W Pk K b D t Pr Hk -∗ □ (∀ S, G γ S) -∗
      newPostKM γ P W Pk K b D t Pr Hk := by
  unfold newPostKM newPostKMG
  iintro ⟨#Hb, #Hsc, Hpost⟩ #Hall
  iframe Hpost
  isplitr
  · iapply isBackendSG_release (G γ) γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) $$ Hb Hall
  · iapply isStopChansMG_release (G γ) γ P (W γ) (Pk γ) b t (Pr γ) $$ Hsc Hall

/-- Guarded allocation preserves idle ownership and names the resource
returned by the hook. The stop protocol continues to use the free lock. -/
def newPostKMGInH (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams) (W Pk Pkh K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendSG (G γ) γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) ∗ isStopChansMG (G γ) γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗
    rbOwnIn γ (fun _ => True) (rbData P D) ∗ backendReaderTokens rdSlotsN γ P b ∗
    dlInit γ ∗ fkCl γ P D ∗ srSlot γ b ∗ rbClaimToks γ P (fun _ => True) ∗
    okCl γ P D)

/-- (I-B, W06) `newPostKMG` preserving idle tracked-bucket ownership (`rbOwnIn`). -/
def newPostKMGIn (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams) (W Pk K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendSG (G γ) γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) ∗ isStopChansMG (G γ) γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ plHook γ func.nil ∗
    rbOwnIn γ (fun _ => True) (rbData P D) ∗ backendReaderTokens rdSlotsN γ P b ∗
    dlInit γ ∗ fkCl γ P D ∗ srSlot γ b ∗ rbClaimToks γ P (fun _ => True) ∗
    okCl γ P D)

theorem newPostKMGIn_to_KMG (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams)
    (W Pk K : BNames → IProp GF) (b : Loc) (D : Data) (t : Option Fs.Ino)
    (Pr Hk : BNames → Data → IProp GF) :
    newPostKMGIn (GF := GF) G γ P W Pk K b D t Pr Hk ⊢ newPostKMG G γ P W Pk K b D t Pr Hk := by
  unfold newPostKMGIn newPostKMG
  iintro ⟨H1, H2, H3, H4, H5, H6, H7⟩
  iframe H1 H2 H3 H4 H5 H7
  unfold rbOwn
  iapply rbOwnIn_part
  iexact H6

theorem newPostKMGIn_release (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams)
    (W Pk K : BNames → IProp GF) (b : Loc) (D : Data) (t : Option Fs.Ino)
    (Pr Hk : BNames → Data → IProp GF) :
    newPostKMGIn G γ P W Pk K b D t Pr Hk -∗ □ (∀ S, G γ S) -∗
      newPostKMIn γ P W Pk K b D t Pr Hk := by
  unfold newPostKMIn newPostKMGIn
  iintro ⟨#Hb, #Hsc, Hpost⟩ #Hall
  iframe Hpost
  isplitr
  · iapply isBackendSG_release (G γ) γ P (W γ) (Pk γ) (Pk γ) iprop(True) b (Pr γ) (Hk γ) $$ Hb Hall
  · iapply isStopChansMG_release (G γ) γ P (W γ) (Pk γ) b t (Pr γ) $$ Hsc Hall

/-- I-B, I-F. Allocate the mutex at `Pk`. Its hook produces `Pkh` while
the mutex is held. The commit law uses that evidence and `hrel` restores
the mutex resource. -/
theorem backend_initGuardedInH [ThreadBoundLe GF (2 ^ 29)] (G : BNames → Data → IProp GF) (P : BParams) (W Pk Pkh K : BNames → IProp GF) (h : GoInterface)
    (b t rt tm wg db lg wtx rtx : Loc) (m cm : GoMap) (γv : VDB) (γd : DBNames) (path : GoString)
    (γrw : sync.rwmutex.RWMutexNames) (D : Data) (sc dc : GoChan) (γsc γdc : ChanNames)
    (hP : P.WfAt D) (hrb : receiptBound GF ≤ 2 ^ 60)
    -- (G1 (β)) the backend's mode, and its commit invariant from `Cs` and the fresh parts
    (md : BMode HasLC.hasLC GF) (Cs : IProp GF)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the lock's view-indexed resource and the hook's certificate
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hrel : ∀ γ, Pkh γ ⊢ Pk γ)
    -- The opener can defer forming K until it receives the named commit invariant.
    (K0 Seed : BNames → IProp GF)
    (hmk : ∀ (γ : BNames) (g : GName) (gd : Gen), γ.db = γv →
      (Cs ∗ cmtFresh γ P D ∗ Seed γ ∗ bModeGic γ (md.gicOr g) ∗ bModeGout γ (md.goutOr g) ∗ dmFresh γ md gd) ∗ K0 γ ⊢
        |={⊤}=> ((cmtInvMH γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) md (Hk γ) ∗ genCur γ.db (1 : Qp).half.half (some gd)) ∗ K γ)) :
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ hooksOkGH G P W Pk Pkh h Pr Hk ∗ (∀ γ : BNames, hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K0 γ ∗
      Seed γ ∗ Pr γ (rbData P D) ∗ G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γv b) ∗
    sync.ownRWMutex (bF go!"mu" b) (bmGuard γv b) ∗
    -- Read slots of `b.mu` for both pools.
    bmStock b γv ∗ isDB db γd ∗
    dbFile db γv path ∗
    muOf t ↦ (zero_val sync.Mutex) ∗ txFOf t ↦ wtx ∗ pendOf t ↦ (W64 0) ∗ delOf t ↦ (W64 0) ∗
    ownWB (wbOf t) ⟨∅, ∅⟩ ∗ bF go!"txPostLockInsideApplyHook" b ↦ func.nil ∗
    ownDBN db γv γd D ∗ Cs ∗ ownWTx wtx γd D D ∗ txDB wtx γd db ∗
    sync.rwmutex.isRWMutex (rmuOf (baseOf rt)) γrw (nroot.@"rw") ∗
    sync.rwmutex.ownRWMutex γrw (rwmutex.RLocked 0) ∗
    initialReaderTokens γrw ∗
    rtxOf (baseOf rt) ↦ rtx ∗ txLive rtx γd 1 (bbolt.TxView.ro D) ∗ rdRest γd ∗
    rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
    structFieldRef txReadBuffer go!"txBuffer" (rbufOf (baseOf rt)) ↦
      ({ buckets' := m } : txBuffer) ∗
    structFieldRef txReadBuffer go!"bufVersion" (rbufOf (baseOf rt)) ↦ (W64 0) ∗
    ownMap m (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    rbktOf (baseOf rt) ↦ cm ∗ ownMap cm (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    tm ↦ (zero_val sync.RWMutex) ∗
    cmuOf b ↦ (zero_val sync.Mutex) ∗ cbufOf b ↦ Loc.null ∗ cverOf b ↦ (W64 0) ∗
    isChan sc γsc Unit ∗ ownChan γsc Unit .Idle ∗ isChan dc γdc Unit ∗ ownChan γdc Unit .Idle ∗
    bF go!"safeRangeDeleteMu" b ↦ (zero_val sync.RWMutex) ∗ bF go!"defragMu" b ↦ (zero_val sync.Mutex) ∗
    defragFldPre b md.tagOf.isSome ∗
    bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} db ∗ genCurAt γv (1 : Qp).half.half.half db ∗
    onFs (bbolt.boltCloserQ γd (1 : Qp).half) ⊢
    |={⊤}=> ∃ γ : BNames, ⌜γ.db = γv⌝ ∗ bFile γ path ∗ newPostKMGInH G γ P W Pk Pkh K b D md.tagOf Pr Hk ∗
      isStopChansAtMG (G γ) γ P (W γ) (Pk γ) b sc dc γsc γdc md.tagOf (Pr γ) ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P (W γ) (Pk γ) md.tagOf) .Pending ∗ runTok γ ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half 0 ∗
      bModeTag γ md.tagOf ∗ cmtInvMH γ P (W γ) (Pk γ) (Pkh γ) (Pr γ) md (Hk γ) := by
  iintro ⟨#Hvoff, #Hhk, Hmk, #Ht, #Hrt, #Hlim, #Hlg, #Hzl, #Hh, #Hbe, #Htm, #Hsc, #Hdc, #Hmi, #Hmug, Hmus, Hbmus,
    #Hdb, #Hdbfile, Hmx, Htxf, Hpend, Hdel, Hwb, Hphk, Hown, Hcs, Hwtx, #Hwdb, #Hrw, Hst, Hrtoks, Hrtx, Hlive, Hrdr,
    Hrwg, Hwg, Hrb1, Hrb2, Hm, Hcm, Hcmm, Htmz, Hcmu, Hcbuf, Hcver, #Hscc, Hsco,
    #Hdcc, Hdco, Hsrz, Hdfz, #Hdfp, Hsrdb, Hdfg, Hclh⟩
  icases rdRest_lvl γd $$ Hrdr with ⟨Hrdr, %hl0⟩
  -- (gap 6) `defragRes`'s eighth of the current generation: a sixteenth for it, a sixteenth with the closer's other
  -- half for `dfInv`'s open case (`dfAt`, at the batch lock's generation)
  ihave Hdfg2 : genCurAt γv ((1 : Qp).half.half.half.half + (1 : Qp).half.half.half.half) db $$ [Hdfg]
  · rw [Qp.half_add_half]; iexact Hdfg
  icases (genCurAt_split γv _ _ db).1 $$ Hdfg2 with ⟨Hdfg, Hdfa⟩
  icases dfAt_mk γv db db γd D $$ [$Hdfa $Hown $Hclh] with ⟨Hdfa, Hown⟩
  -- the ghost names
  imod ghostVar_alloc () with ⟨%gw, Hgw⟩
  imod ghost_map_alloc_empty (K := Nat) (V := Qp) with ⟨%go, Hgo⟩
  imod ghostVar_alloc () with ⟨%gt, Hgt⟩
  imod ghostVar_alloc (vData P (rv0 D)) with ⟨%gview, Hview⟩
  imod ghostVar_alloc (⟨rtx, wg, gw, go, gt, 0, false, true, true, γd⟩ : RdSt) with ⟨%grd, Hrd⟩
  imod ghost_map_alloc_empty (K := w64 × Nat) (V := RView) with ⟨%ghist, Hhist⟩
  imod ghost_map_insert_persist ((W64 0, 0) : w64 × Nat) (rv0 D) (by rfl) $$ Hhist
    with ⟨Hhist, #Hh0⟩
  imod ghost_map_alloc_empty (K := w64 × Nat) (V := Bool) with ⟨%gcached, Hcached⟩
  imod ghostVar_alloc ((((W64 0), 0), false) : (w64 × Nat) × Bool) with ⟨%gcur, Hcur⟩
  imod dghostVar_alloc (func.nil : GoFunc) with ⟨%ghook, Hhook⟩
  imod dghostVar_alloc false with ⟨%gopn, Hopn⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%gwb, Hwba⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%grdt, Hrdta⟩
  imod ghostVar_alloc () with ⟨%gtxa, Htxa⟩
  -- (backend-snapshot B2) the registry's map and commit counter, their names on `γ.txb`
  imod ghost_map_alloc_empty (K := Nat) (V := GName × GName × Nat) with ⟨%gregm, Hregm⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%gregc, Hregc, -⟩
  -- (G1 (β)) the mode tag, with the crash record's token's name
  imod dghostVar_alloc (GF := GF) (none : Option Data) with ⟨%gkt, Hgkt⟩
  imod dghostVar_alloc ((md.tagOf, gkt, md.gicOr gkt, md.goutOr gkt) : Option Fs.Ino × GName × GName × GName) with ⟨%gtag, Hgtag⟩
  imod dghostVar_persist gtag 1 ((md.tagOf, gkt, md.gicOr gkt, md.goutOr gkt) : Option Fs.Ino × GName × GName × GName) $$ Hgtag
    with #Hgtag
  imod dghostVar_alloc ((gregm, gregc, gtag) : GName × GName × GName) with ⟨%gtxb, Hgtxb⟩
  imod dghostVar_persist gtxb 1 ((gregm, gregc, gtag) : GName × GName × GName) $$ Hgtxb with #Hgtxb
  imod ghostVar_alloc ((rv0 D, false, γd) : RView × Bool × DBNames) with ⟨%grvs, Hrvs⟩
  imod ghostVar_alloc () with ⟨%gcvw, Hcvw⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%gwbc, Hwbc, -⟩
  imod ghostVar_alloc (0 : Nat) with ⟨%gused, Hused⟩
  imod ghostVar_alloc () with ⟨%gcls, Hcls⟩
  imod dghostVar_alloc false with ⟨%gsdn, Hsdn⟩
  imod ghostVar_alloc () with ⟨%gstk, Hstk⟩
  imod ghostVar_alloc (hkData P D) with ⟨%ghkd, Hhkd⟩
  imod rbEls_alloc (GF := GF) (rbDomOf P D) (fun n => ((rbData P D).lookup n, false)) with
    ⟨%grbk, Hrbka, Hrbk⟩
  imod ghostVar_alloc true with ⟨%gcln, Hcln⟩
  -- (I-B; D67 step 1b) the committed data's hook keys: half `readTx.mu`'s, half the client's
  imod ghostVar_alloc (hkData P D) with ⟨%ghkc, Hhkc⟩
  -- (A1 of `auth-schema-srv`, 2026-11-17) the tracked buckets' readers' contents, every bucket unclaimed
  imod rbr_alloc (GF := GF) P (rbDomOf P D) (rv0 D) with ⟨%grbr, Hrbra, Hrbrr, Hrbrb, Hrbri⟩
  -- (A6.2) the claim elements: every bucket unclaimed, half the claim invariant's, half the tokens
  imod rbc_alloc (GF := GF) (rbDomOf P D) with ⟨%grbc, Hrbca, Hrbci, Hrbct⟩
  -- (the backend-compaction stage, O1) the deletable keys' registration, nothing yet
  imod saved_pred_alloc (A := GoString × GoString) (fun _ => iprop(False)) (DFrac.own 1)
    DFrac.valid_own_one with ⟨%gdlg, Hdlg⟩
  -- (O1's fallback) the flag: no key deletable yet
  imod dghostVar_alloc false with ⟨%gdlb, Hdlb⟩
  -- (the compaction keys' tracked absence) their flag, `0` if `D` has none; (question 4) the bit,
  -- `true` if `D`'s are well formed, discarded at once
  imod mono_nat_own_alloc (GF := GF) (fkInit D) with ⟨%gfk, Hfk, #Hfklb⟩
  -- (items 27/29 of the M2 storage plan) with the flag's value and `D`'s compaction-key values
  imod dghostVar_alloc (((fkWInit P D, hvWInit P D), fkInit D, fkVals D) : FkG) with ⟨%gfkv, Hfkv⟩
  imod dghostVar_persist gfkv 1 (((fkWInit P D, hvWInit P D), fkInit D, fkVals D) : FkG) $$ Hfkv with #Hfkv
  -- (claim tie step 4, G1(a), 2026-12-08) the open-value keys' flag at `0`, with `D`'s values there
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%gokf, Hokf, #Hoklb⟩
  imod dghostVar_alloc ((0, okData P D) : Nat × OkVals) with ⟨%gokv, Hokv⟩
  imod dghostVar_persist gokv 1 ((0, okData P D) : Nat × OkVals) $$ Hokv with #Hokv
  -- (2026-11-04, round 16's F1) the compaction keys' values in the writer's contents, `D`'s
  imod ghostVar_alloc (fkVals D) with ⟨%gfkd, Hfkd⟩
  -- (2026-11-04, probe M2) the safe-range buckets' deleted entries: none
  imod ghostVar_alloc (dlR P (∅ : GMap (GoString × GoString) GoString)) with ⟨%gdls, Hdls⟩
  -- (2026-11-04, R2b-3c) the database and its file
  imod dghostVar_alloc (path : GoString) with ⟨%gdbf, Hdbf⟩
  imod dghostVar_persist gdbf 1 (path : GoString) $$ Hdbf with #Hdbf
  icases ownDBN_names db γv γd D $$ Hown with ⟨Hown, %hnl⟩
  icases ownDBN_genAt db γv γd D $$ Hown with ⟨Hown, %k0, %gd0, #Hga0, %hgd0⟩
  -- (#92 landing 2a) the batch lock's database taken apart: its generation `gdc`, the mark's
  iunfold ownDBN at Hown
  icases Hown with ⟨%gdc, Hgcb, #Hgac, %hgdc, Hrestb⟩
  ihave %hns0 : ⌜γv.ns = dbNs path⌝ $$ []
  · iunfold dbFile at Hdbfile; iexact Hdbfile
  -- (2026-11-04, R2b-3d stage 3) the stop's request's result, `True` until `Close`
  imod saved_prop_alloc (GF := GF) iprop(True) (DFrac.own 1) DFrac.valid_own_one with ⟨%grq, Hrq⟩
  -- (the `sync.Mutex` port, 2026-12-15) the batch lock's names, its mutex initialized at them below
  imod sync.mutexFresh_alloc (GF := GF) with ⟨%gmu, Hmuf⟩
  -- (#92 landing 1) the interval's names (`γ.inm`): half the batch lock's view of the shared read transaction's,
  -- half beside it (`rtBL`)
  imod ghostVar_alloc (γd : DBNames) with ⟨%ginm, Hinm⟩
  icases gv_halves ginm _ $$ Hinm with ⟨Hinm1, Hinm2⟩
  -- (#92 landing 2a) the defragmentation mark, unset, at the database; the delete variable, nothing deleted
  imod ghostVar_alloc (none : Option Data) with ⟨%gdmark, Hdmark⟩
  -- (#92 row 6a) the defragmentation key, for `defragMu`'s resource
  imod token_alloc (GF := GF) with ⟨%gdfk, Hdfk⟩
  imod ghostVar_alloc (some (dlR P (∅ : GMap (GoString × GoString) GoString)) :
    Option (GMap (GoString × GoString) GoString)) with ⟨%gdpd, Hdpd⟩
  let γ : BNames := ⟨γv, gview, grd, ghist, gcached, gcur, ghook, gopn, gwb, grdt, gtxa, gtxb,
    grvs, gcvw, gwbc, gused, gcls, gsdn, gstk, ghkd, grbk, gcln, gdlg, gdlb, gfk, gfkv,
    gdbf, grq, rbDomOf P D, gfkd, gdls, grbr, grbc, gokf, gokv, ghkc, gmu, ginm, gdmark, gdpd, gdfk⟩
  icases gv_halves gfkd _ $$ Hfkd with ⟨Hfkdb, Hfkdc⟩
  icases gv_halves gdls _ $$ Hdls with ⟨Hdlsb, Hdlsc⟩
  -- (#92 landing 2a, ledger 2026-12-18; 2a-bis B1) `b.safeRangeDeleteMu`, its resource the safe-range delete right:
  -- the mark's half; a reader's slot of it (`srSlot`, Q5-2). The mark's other half is the commit invariant's
  -- (`dmarkOk`, through `cmtFresh`; #92 landing 2b-3 stage 2: in both modes).
  icases gv_halves gdmark _ $$ Hdmark with ⟨Hdmark1, Hdmark2⟩
  icases gv_halves gdpd _ $$ Hdpd with ⟨Hdpd1, Hdpd2⟩
  imod sync.init_RWMutex (srdRight γ b) (E := ⊤) (bF go!"safeRangeDeleteMu" b)
    (HPfrac := srdRight_fractional γ b) $$ [Hdmark1] Hsrz with Hsrs
  · inext; unfold srdRight; iexact Hdmark1
  -- (#92 landing 2a-bis, B4 (b)) its guard, for `isBackend`'s `defragFldOk`
  icases rep_guard _ actualMaxReaders_pos' _ _ $$ Hsrs with ⟨Hsrs, #Hsrg⟩
  ihave Hsr : srSlot γ b $$ [Hsrs]
  · unfold srSlot; iapply rep_one _ actualMaxReaders_pos' _ $$ Hsrs
  ihave #HbT : bModeTag γ md.tagOf $$ []
  · unfold bModeTag
    iexists gregm, gregc, gtag, gkt, md.gicOr gkt, md.goutOr gkt
    iframe Hgtxb Hgtag
  -- (#92 landing 2a) the delete variable: the batch lock's half; the other half, with the mark's, for the commit
  -- invariant (`cmtFresh`; #92 landing 2b-3 stage 2: in both modes)
  ihave Hdpdb : dpdHalf γ P (st0 D wtx γd) $$ [Hdpd1]
  · unfold dpdHalf
    iexists _
    iframe Hdpd1
    ipureintro; intro X hX; cases hX; rfl
  ihave Hdmf : dmarkFresh γ $$ [Hdpd2 Hdmark2]
  · unfold dmarkFresh
    iframe Hdmark2
    iexists _
    iframe Hdpd2
    ipureintro; intro nk; rw [dlR_lookup]; split <;> rfl
  ihave #HbG : bModeGic γ (md.gicOr gkt) $$ []
  · unfold bModeGic
    iexists gregm, gregc, gtag, md.tagOf, gkt, md.goutOr gkt
    iframe Hgtxb Hgtag
  ihave #HbGo : bModeGout γ (md.goutOr gkt) $$ []
  · unfold bModeGout
    iexists gregm, gregc, gtag, md.tagOf, gkt, md.gicOr gkt
    iframe Hgtxb Hgtag
  ihave #Hbfile0 : bFile γ path $$ []
  · unfold bFile; iframe Hdbf; ipureintro; exact ⟨hns0, by rw [← hnl.2]; exact hl0⟩
  ihave #Hbdb : bDB γ db $$ []
  · unfold bDB; iexists k0, gd0; iframe Hga0; ipureintro; exact hgd0.1
  ihave #Hdbat : bDBAt γ db path $$ []
  · unfold bDBAt; iframe Hbdb Hbfile0
  -- (#92 landing 2a-bis, B1) `b.defragMu`, its resource `b.db`'s fourth quarter and an eighth of the current
  -- generation (`defragRes`), in `isBackend`'s file conjunct (`defragMuOk`)
  -- (gap 6) the closer's lend token and `dfInv`, open
  imod ghostVar_alloc (GF := GF) (none : Option Qp) with ⟨%γL, HL⟩
  icases (ghostVar_split_half (GF := GF) γL 1 (none : Option Qp)).1 $$ HL with ⟨HL1, HL2⟩
  imod inv_alloc dfN ⊤ (dfBody γ γL) $$ [Hdfa HL2] with #Hdfi
  · inext; iunfold dfBody; ileft; iframe Hdfa HL2
  ihave #Hdfi' : dfInv γ γL $$ []
  · unfold dfInv; iexact Hdfi
  imod sync.init_Mutex iprop(defragRes γ P b ∗ dfKey γ) ⊤ (bF go!"defragMu" b) $$ [Hdfz]
      [Hsrdb Hdfg HL1 Hdfk] with #Hdfmx
  · iexact Hdfz
  · inext; isplitr [Hdfk]
    · unfold defragRes; iexists db; iframe Hsrdb; unfold dfGen; iframe Hdfg; unfold dfTok
      iexists γL; iframe Hdfi' HL1
    · unfold dfKey; iexact Hdfk
  ihave #Hpathc : (∃ path' : GoString, bFile γ path' ∗ dbFile db γ.db path' ∗ defragMuOk γ P b ∗
      defragFldOk γ b) $$ []
  · iexists path
    iframe Hbfile0 Hdbfile
    isplitr
    · unfold defragMuOk; icases Hdfmx with ⟨%γm, #Hmx⟩; iexists γm; iframe Hmx; iexists γL; iexact Hdfi'
    iapply defragFldOk_intro γ b md.tagOf $$ [Hdfp Hsrg HbT]
    iframe Hdfp Hsrg HbT
  icases (fk_halves γ (fkInit D)).1 $$ Hfk with ⟨Hfkb, Hfkc⟩
  have Hok0 : fkOkG P (fkInit D) ((fkWInit P D, hvWInit P D), fkInit D, fkVals D) (st0 D wtx γd) :=
    fkOkG_init rfl rfl rfl rfl hP.2
  icases (ok_halves γ 0).1 $$ Hokf with ⟨Hokb, Hokc⟩
  have Hokg0 : okOkG P 0 (0, okData P D) (st0 D wtx γd) := okOkG_init rfl rfl rfl rfl
  ihave #Hfkr : fkRd γ P (rv0 D) $$ []
  · unfold fkRd fkRdF fkVR okRd okOpen
    isplitl
    · iexists fkInit D, ((fkWInit P D, hvWInit P D), fkInit D, fkVals D)
      iframe Hfklb Hfkv
      ipureintro
      exact fkOkRvG_of Hok0
    · isplitl
      · iexists 0, ((0, okData P D) : Nat × OkVals)
        iframe Hoklb Hokv
        ipureintro
        exact okOkRvG_of Hokg0
      · ipureintro; exact hkRdV_empty P D
  ihave Hfkb : fkHalf γ P (st0 D wtx γd) $$ [Hfkb Hfkdb Hdlsb Hokb Hdpdb]
  · unfold fkHalf fkHalfF fkVR fkdOwn dlsOwn okHalf okOpen
    isplitl [Hfkb Hfkdb Hdlsb]
    · isplitl [Hfkb]
      · iexists fkInit D, ((fkWInit P D, hvWInit P D), fkInit D, fkVals D)
        iframe Hfkb Hfkv
        ipureintro
        exact Hok0
      · have hS0 : fkVals (st0 D wtx γd).S = fkVals D := rfl
        rw [hS0]
        iframe Hfkdb
        have hD0 : (st0 D wtx γd).dl = ∅ := rfl
        rw [hD0]
        iexact Hdlsb
    · isplitl [Hokb]
      · iexists 0, ((0, okData P D) : Nat × OkVals)
        iframe Hokb Hokv
        ipureintro
        exact Hokg0
      · iexact Hdpdb
  let rd0 : RdSt := ⟨rtx, wg, gw, go, gt, 0, false, true, true, γd⟩
  -- the shares
  icases gv_halves gview _ $$ Hview with ⟨Hviewc, Hview⟩
  icases gv_quarters gview _ $$ Hview with ⟨Hviewb, Hviewr⟩
  icases gv_halves gcur _ $$ Hcur with ⟨Hcurc, Hcurr⟩
  icases dgv_halves ghook _ $$ Hhook with ⟨Hhookc, Hhookb⟩
  icases dgv_halves gopn _ $$ Hopn with ⟨Hopnc, Hopn⟩
  icases dgv_quarters gopn _ $$ Hopn with ⟨Hopnr, Hopnb⟩
  icases gv_halves grvs _ $$ Hrvs with ⟨Hrvsb, Hrvsr⟩
  icases gv_halves gcvw _ $$ Hcvw with ⟨Hcvwc, Hcvwi⟩
  icases gv_halves gused _ $$ Hused with ⟨Husedb, Husedr⟩
  icases gv_halves ghkd _ $$ Hhkd with ⟨Hhkdb, Hhkdc⟩
  -- (A6.2) each tracked bucket's element: half the claim invariant's, a quarter the batch lock's, a
  -- quarter the client's
  ihave Hrbk := BigSepM.bigSepM_mono (Φ := fun n (_ : Unit) =>
      ghostMapElem (GF := GF) γ.rbk n (DFrac.own 1) ((rbData P D).lookup n, false))
    (Ψ := fun n (_ : Unit) => iprop(
      ghostMapElem (GF := GF) γ.rbk n (DFrac.own (1 : Qp).half) ((rbData P D).lookup n, false) ∗
      ghostMapElem γ.rbk n (DFrac.own (1 : Qp).half.half) ((rbData P D).lookup n, false) ∗
      ghostMapElem γ.rbk n (DFrac.own (1 : Qp).half.half) ((rbData P D).lookup n, false)))
    (fun {k} {_} _ => by
      iintro H
      icases (ghostMapElem_halves γ.rbk k _).1 $$ H with ⟨H1, H2⟩
      ihave H2 := gme_frac γ.rbk k _ _ _ q4_add.symm $$ H2
      icases gme_split γ.rbk k _ _ _ $$ H2 with ⟨H2, H3⟩
      iframe) $$ Hrbk
  icases (map_zip3 γ.rbD _ _ _).2 $$ Hrbk with ⟨Hrbki, Hrbkb, Hrbkc⟩
  ihave Hrbkb := rbEls_top_of γ _ (fun n => ((rbData P D).lookup n, false)) $$ Hrbkb
  ihave Hrbkc := rbEls_top_of γ _ (fun n => ((rbData P D).lookup n, false)) $$ Hrbkc
  -- (A6.2) the claim invariant: every bucket unclaimed, the readers seeing the writer's contents
  imod inv_alloc rbClaimN ⊤ (rbClaimInv γ P) $$ [Hrbca Hrbki Hrbri Hrbci] with #Hcinv
  · inext
    iapply rbClaimInv_init γ P (fun n => ((rbData P D).lookup n, false)) (fun n => rvBkt P (rv0 D) n)
      (rbDomOf_bt P D) (fun n hn _ => by
        have hRB := rbDomOf_rb P D n hn
        have h := rvBkt_idle (st0_bgOk P D wtx γd).2.2.2.2.2.2.2.2.2.2.1 hRB rfl
        show rvBkt P (rv0 D) n = ((rbData P D).lookup n).getD ∅
        rw [rbData_lookup, if_pos hRB]
        exact h)
    iframe
  ihave Htoks := rbClaimToks_init γ P $$ [Hrbct]
  · iframe Hcinv Hrbct
  ihave Hrbkc : rbOwnIn γ (fun _ => True) (rbData P D) $$ [Hrbkc]
  · unfold rbOwnIn rbPartF
    isplitr
    · ipureintro; exact rbDomOf_absent P D
    · iexact Hrbkc
  ihave Hrbkb : rbSide γ P (rbData P D) $$ [Hrbka Hrbkb]
  · unfold rbSide
    isplitl [Hrbka]
    · iexact Hrbka
    isplitl [Hrbkb]
    · iexists (fun _ => false)
      isplitl [Hrbkb]
      · unfold rbPartF
        isplitr
        · ipureintro; exact rbDomOf_absent P D
        · iexact Hrbkb
      · ipureintro; intro _ _ _; trivial
    isplitr
    · ipureintro; exact rbDomOf_bt P D
    · iexact Hcinv
  icases gv_halves gcln _ $$ Hcln with ⟨Hclnc, Hclnr⟩
  icases gv_halves ghkc _ $$ Hhkc with ⟨Hhkcc, Hhkcr⟩
  -- the tokens
  imod ownTokAuth_add wbInit gwb 0 $$ Hwba with ⟨Hwba, Hwbt⟩
  imod ownTokAuth_add rdMax grdt 0 $$ Hrdta with ⟨Hrdta, Hrdtt⟩
  simp only [Nat.zero_add]
  imod (update_into_persistently (P := ownTokAuthDfrac (GF := GF) grdt (DFrac.own 1) rdMax))
    $$ Hrdta with #Hrdta
  rw [rdMax_split]
  icases (ownToks_add _ _ grdt).1 $$ Hrdtt with ⟨-, Hrdtt⟩
  rw [← rdMax_split]
  imod ownToks_0 (GF := GF) grdt with Hrdt0
  -- the cache's invariant
  imod cacheInv_alloc γ $$ [Hcached Hcurc Hcvwi] with #Hcinv
  · iframe
  -- the first interval and `readTx.mu`
  icases ((txLive_fractional rtx γd (bbolt.TxView.ro D)).fractional (1 : Qp).half (1 : Qp).half).1 $$ [Hlive]
    with ⟨Hlive1, Hlive2⟩
  · rw [Qp.half_add_half]; iexact Hlive
  imod intvInv_alloc γ P rtx cm D $$ [Hcmm] with #Hintv
  · iframe
  -- (I-B; D67 step 1c) a quarter to the `WaitGroup`'s pool, a quarter to the batch lock
  icases ((txLive_fractional rtx γd (bbolt.TxView.ro D)).fractional (1 : Qp).half.half (1 : Qp).half.half).1 $$ [Hlive2]
    with ⟨Hlive2, HliveB⟩
  · rw [Qp.half_add_half]; iexact Hlive2
  imod wgInv_alloc γ rtx D db wg gw go gt $$ [Hwg Hgo Hlive2 Hrdt0 Hrdr] with #Hwgi
  · iframe
    iframe #
  icases rtRes_init γ P rt rtx wg m cm D gw go gt $$
    [Hrb1 Hrb2 Hm Hcm Hviewr Hrd Hrvsr Hclnr Hcurr Hhist Hrtx Hrwg Hlive1 Hgw Hgt Hrbrr Hhkcr HliveB]
    with ⟨Hrt1, HphB⟩
  · unfold histAt rbrHalves
    iframe
    iframe #
  imod init_RWMutex_guard (rtRes γ P rt) (E := ⊤) (rmuOf (baseOf rt)) γrw $$
    [Hst Hrtoks Hrt1] with Hrmus
  · iframe
    iframe #
    iapply rtRes_frac
  -- `txMu`
  imod sync.init_RWMutex (fun q => tmTok γ q) (E := ⊤) tm (HPfrac := tmTok_fractional γ) $$
    [Htxa] Htmz with Htms
  · inext; unfold tmTok; iframe
  -- (I-B; D67 step 1c) the batch lock's slot of `txMu`: the one the readers' tokens leave
  icases rep_le1 _ rdSlotsN (by have := rdSlotsN_add_one; omega) _ $$ Htms with ⟨Htms, Htm1⟩
  ihave Hinm1 : ghostVar γ.inm (1 : Qp).half (st0 D wtx γd).nm $$ [Hinm1]
  · rw [show (st0 D wtx γd).nm = γd from rfl]; iexact Hinm1
  ihave Hinm2 : ghostVar γ.inm (1 : Qp).half (st0 D wtx γd).nm $$ [Hinm2]
  · rw [show (st0 D wtx γd).nm = γd from rfl]; iexact Hinm2
  ihave HrB : rtBL γ P b (st0 D wtx γd).nm ((st0 D wtx γd).C, (st0 D wtx γd).R) $$ [HphB Htm1 Hinm1 Hinm2]
  · unfold rtBL rtHeldBLN
    iexists rtx
    isplitr [Hinm2]
    · iexists rt, tm
      rw [show (((st0 D wtx γd).C, (st0 D wtx γd).R) : RView) = rv0 D from rfl]
      iframe; iframe #
    · iexact Hinm2
  -- the cache's mutex
  imod sync.init_Mutex (cacheRes γ P b) ⊤ (cmuOf b) $$ [Hcmu] [Hcbuf Hcver] with #Hcmx
  · iexact Hcmu
  · inext; unfold cacheRes; iexists Loc.null, W64 0; iframe; ileft; ipureintro; rfl
  -- the batch lock (its buffers' receipt, `⧖ 0`: both buffers empty; 2026-11-22, step 2)
  imod preceipt_zero (GF := GF) with #Hrc0
  ihave #Hbr0 : bufRc (st0 D wtx γd) $$ [Hrc0]
  · unfold bufRc
    iexists 0
    iframe Hrc0
    ipureintro
    exact ⟨fun i => by simp [st0, rb0, bkOf_empty], hrb⟩
  ihave Hko : hkOwn γ (hkData P D) $$ [Hhkdc]
  · unfold hkOwn; iexact Hhkdc
  ihave Hfr : bFresh γ $$ [Hwbt Hopnc Hcls]
  · unfold bFresh bOpen; iframe Hwbt Hopnc Hcls
  ihave Hkc : hkcOwn γ (hkData P D) $$ [Hhkcc]
  · unfold hkcOwn; iexact Hhkcc
  ispecialize Hmk $$ %γ [$Hko $Hkc $Hfr]
  imod Hmk with ⟨HW, HPk, HK0, HIc, HPr0, HG, #Hhkcl⟩
  -- (backend-snapshot B1; G1 (β)) the commit invariant in the mode `md`, from `Cs` and the fresh parts; (#92 landing
  -- 2a) the batch lock's database lent (it pins the plain invariant's half at `db`), with the mark's halves
  imod (hmk γ gkt gdc rfl) $$ [Hcs Hregm Hregc Hgkt HIc Hgcb Hdmf HK0] with ⟨⟨#Hcmt, Hgcb⟩, HK⟩
  · iframe HK0 Hcs HIc HbG HbGo
    isplitl [Hregm Hregc Hgkt Hdmf]
    · unfold cmtFresh
      iexists gregm, gregc
      iframe Hregm Hregc
      isplitr
      · unfold cmtNames; iexists gtag; iexact Hgtxb
      isplitr
      · iexact Hfkr
      iframe Hdmf
      unfold recTokF recTokD
      iexists gregm, gregc, gtag, md.tagOf, gkt, md.gicOr gkt, md.goutOr gkt
      iframe Hgtxb Hgtag Hgkt
    unfold dmFresh
    iframe Hgcb
  ihave Hown : ownDBN db γv γd D $$ [Hgcb Hrestb]
  · unfold ownDBN
    iexists gdc
    iframe Hgcb Hgac Hrestb
    ipureintro; exact hgdc
  imod sync.init_Mutex_at γ.mu (batchFreeG (G γ) γ P (W γ) (Pk γ) b t (Pr γ)) ⊤ (muOf t) $$ [Hmx] Hmuf
    [Htxf Hpend Hdel Hwb Hphk Hhookb Hown Hwtx Hmus Hviewb Hrvsb Hwba Hwbc Husedb Hopnb Hhkdb Hrbkb
      Hrbra Hrbrb Hfkb HW HPk HrB HPr0 HG]
    with #Hbl
  · iexact Hmx
  · inext
    ihave Hrbs : rbrSide γ P (st0 D wtx γd) $$ [Hrbra Hrbrb]
    · iapply rbrSide_init γ P (st0 D wtx γd) (rbDomOf_rb P D) (fun _ => rfl)
      iframe
    iapply batchFree_initG (G γ) γ P (W γ) (Pk γ) b t db wtx D hP.1 (Pr γ)
    ihave Hrbkb := rbSide_mono γ P _ _ (tkI P (st0 D wtx γd)) (fun _ _ _ => Or.inl rfl) $$ Hrbkb
    unfold trkSide trkHalf
    have hS0 : (st0 D wtx γd).S = D := rfl
    rw [hS0]
    iframe
    iframe #
  -- the guards of `readTx.mu` and `txMu`
  have hn : 0 < Int.toNat sync.rwmutex.actualMaxReaders := by
    rw [sync.rwmutex.actualMaxReaders_unseal]; omega
  icases rep_guard _ hn (rmuOf (baseOf rt)) (rtRes γ P rt) $$ Hrmus with ⟨Hrmus, #Hrg⟩
  icases rep_guard _ rdSlotsN_pos tm (fun q => tmTok γ q) $$ Htms with ⟨Htms, #Htg⟩
  -- the backend
  ihave #Hb : isBackendSG (G γ) γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) $$ []
  · iloeb as IH
    iunfold hooksOkGH at Hhk
    ihave #Hhooks := Hhk $$ %γ %b %t IH Ht
    iunfold isBackendSG
    iintro !>
    iexists t, rt, tm, db, lg, h
    iframe #
    isplitr
    · iintro !> - HPkh
      iapply hrel γ $$ HPkh
    ipureintro; exact hP.1
  -- the stop protocol
  imod stop_initG (G γ) γ P (W γ) (Pk γ) sc dc γsc γdc b md.tagOf (Pr γ) $$ [Hsco Hdco Hsdn Hrq] with ⟨#Hstop, Hdcp⟩
  · iframe
    iframe #
  -- Each reader keeps its ordinary slots and both database mutex pool handles.
  have hle : rdSlotsN ≤ Int.toNat sync.rwmutex.actualMaxReaders := by have := rdSlotsN_add_one; omega
  ihave Hrmus := rep_le _ _ hle _ $$ Hrmus
  imod bmSlot_init γ b $$ Hbmus with #Hbm
  ihave Hrds := rep_zip rdSlotsN
    (sync.ownRWMutex (rmuOf (baseOf rt)) (rtRes γ P rt))
    (sync.ownRWMutex tm (fun q => tmTok γ q))
    γ.rdt $$ [Hrmus Htms Hrdtt]
  · iframe Hrmus Htms
    iexact Hrdtt
  ihave Hrds := rep_rdTok rdSlotsN γ P b rt tm $$ [$Hbm $Hrt $Htm $Hrds]
  imodintro
  iexists γ
  isplitr
  · ipureintro; rfl
  -- (R2b-3c part 2) the backend's file is at `path`
  isplitr
  · iexact Hbfile0
  isplitl [HK Hviewc Hcvwc Hclnc Hhookc Hrbkc Hrds Hdlg Hdlb Hfkc Hfkdc Hdlsc Hsr Htoks Hokc]
  · unfold newPostKMGInH
    isplitr
    · iexact Hb
    isplitr
    · unfold isStopChansMG
      iexists sc, dc, γsc, γdc
      iexact Hstop
    isplitl [HK]
    · iexact HK
    isplitl [Hviewc Hcvwc Hclnc]
    · unfold bViewC
      simp only [rv0, rb0]
      iframe Hviewc Hcvwc Hclnc
    isplitl [Hhookc]
    · unfold plHook plHookAt
      iexact Hhookc
    isplitl [Hrbkc]
    · iexact Hrbkc
    isplitl [Hrds]
    · iexact Hrds
    isplitl [Hdlg Hdlb]
    · unfold dlInit
      iframe Hdlg Hdlb
    isplitl [Hfkc Hfkdc Hdlsc]
    · unfold fkCl fkVR fkdOwn dlsOwn
      iframe Hfkv
      iframe Hfkc
      isplitl [Hfkdc]
      · iexact Hfkdc
      · rw [show dlR P (∅ : GMap (GoString × GoString) GoString) = ∅ from GMap.map_filter_empty _]
        iexact Hdlsc
    isplitl [Hsr]
    · iexact Hsr
    isplitl [Htoks]
    · iexact Htoks
    -- (claim tie step 4, G1(a) part 2) the client's half of the open-value keys' flag, with the open's record
    unfold okCl okOwn okOpen
    isplitl [Hokc]
    · iexact Hokc
    · iexact Hokv
  unfold runTok
  iframe Hstop Hdcp Hstk Hopnr Husedr HbT Hcmt

/-- I-B, I-F, W06. Guarded allocation preserving idle `rbOwnIn` (`newPostKMGIn`). -/
theorem backend_initGuardedIn [ThreadBoundLe GF (2 ^ 29)] (G : BNames → Data → IProp GF) (P : BParams) (W Pk K : BNames → IProp GF) (h : GoInterface)
    (b t rt tm wg db lg wtx rtx : Loc) (m cm : GoMap) (γv : VDB) (γd : DBNames) (path : GoString)
    (γrw : sync.rwmutex.RWMutexNames) (D : Data) (sc dc : GoChan) (γsc γdc : ChanNames)
    (hP : P.WfAt D) (hrb : receiptBound GF ≤ 2 ^ 60)
    -- (G1 (β)) the backend's mode, and its commit invariant from `Cs` and the fresh parts
    (md : BMode HasLC.hasLC GF) (Cs : IProp GF)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the lock's view-indexed resource and the hook's certificate
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    -- (K-16) with the client law of the certificate (crash mode) and the certificate predicate's name
    (hmk : ∀ (γ : BNames) (g : GName) (gd : Gen), γ.db = γv →
      Cs ∗ cmtFresh γ P D ∗ kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ bModeGic γ (md.gicOr g) ∗ bModeGout γ (md.goutOr g) ∗ dmFresh γ md gd ⊢
        |={⊤}=> (cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) ∗ genCur γ.db (1 : Qp).half.half (some gd))) :
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ hooksOkG G P W Pk h Pr Hk ∗ (∀ γ : BNames, hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
      kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γv b) ∗
    sync.ownRWMutex (bF go!"mu" b) (bmGuard γv b) ∗
    -- Read slots of `b.mu` for both pools.
    bmStock b γv ∗ isDB db γd ∗
    dbFile db γv path ∗
    muOf t ↦ (zero_val sync.Mutex) ∗ txFOf t ↦ wtx ∗ pendOf t ↦ (W64 0) ∗ delOf t ↦ (W64 0) ∗
    ownWB (wbOf t) ⟨∅, ∅⟩ ∗ bF go!"txPostLockInsideApplyHook" b ↦ func.nil ∗
    ownDBN db γv γd D ∗ Cs ∗ ownWTx wtx γd D D ∗ txDB wtx γd db ∗
    sync.rwmutex.isRWMutex (rmuOf (baseOf rt)) γrw (nroot.@"rw") ∗
    sync.rwmutex.ownRWMutex γrw (rwmutex.RLocked 0) ∗
    initialReaderTokens γrw ∗
    rtxOf (baseOf rt) ↦ rtx ∗ txLive rtx γd 1 (bbolt.TxView.ro D) ∗ rdRest γd ∗
    rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
    structFieldRef txReadBuffer go!"txBuffer" (rbufOf (baseOf rt)) ↦
      ({ buckets' := m } : txBuffer) ∗
    structFieldRef txReadBuffer go!"bufVersion" (rbufOf (baseOf rt)) ↦ (W64 0) ∗
    ownMap m (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    rbktOf (baseOf rt) ↦ cm ∗ ownMap cm (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    tm ↦ (zero_val sync.RWMutex) ∗
    cmuOf b ↦ (zero_val sync.Mutex) ∗ cbufOf b ↦ Loc.null ∗ cverOf b ↦ (W64 0) ∗
    isChan sc γsc Unit ∗ ownChan γsc Unit .Idle ∗ isChan dc γdc Unit ∗ ownChan γdc Unit .Idle ∗
    bF go!"safeRangeDeleteMu" b ↦ (zero_val sync.RWMutex) ∗ bF go!"defragMu" b ↦ (zero_val sync.Mutex) ∗
    defragFldPre b md.tagOf.isSome ∗
    bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} db ∗ genCurAt γv (1 : Qp).half.half.half db ∗
    onFs (bbolt.boltCloserQ γd (1 : Qp).half) ⊢
    |={⊤}=> ∃ γ : BNames, ⌜γ.db = γv⌝ ∗ bFile γ path ∗ newPostKMGIn G γ P W Pk K b D md.tagOf Pr Hk ∗
      isStopChansAtMG (G γ) γ P (W γ) (Pk γ) b sc dc γsc γdc md.tagOf (Pr γ) ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P (W γ) (Pk γ) md.tagOf) .Pending ∗ runTok γ ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half 0 ∗
      bModeTag γ md.tagOf ∗ cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) := by
  have init := backend_initGuardedInH G P W Pk Pk K h b t rt tm wg db lg wtx rtx m cm γv γd path γrw D sc dc
    γsc γdc hP hrb md Cs Pr Hk (fun _ => .rfl)
    K (fun γ => kbIcMR P W Pk md γ D (Pr γ) (Hk γ))
  cases md <;> exact init (fun γ g gd he => fupd_alloc_frame (hmk γ g gd he))

/-- I-B, I-F. Install the guard at D, close the hook cycle on that mutex, and
return the actual backend and all the existing client shares. -/
theorem backend_initGuarded [ThreadBoundLe GF (2 ^ 29)] (G : BNames → Data → IProp GF) (P : BParams) (W Pk K : BNames → IProp GF) (h : GoInterface)
    (b t rt tm wg db lg wtx rtx : Loc) (m cm : GoMap) (γv : VDB) (γd : DBNames) (path : GoString)
    (γrw : sync.rwmutex.RWMutexNames) (D : Data) (sc dc : GoChan) (γsc γdc : ChanNames)
    (hP : P.WfAt D) (hrb : receiptBound GF ≤ 2 ^ 60)
    (md : BMode HasLC.hasLC GF) (Cs : IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hmk : ∀ (γ : BNames) (g : GName) (gd : Gen), γ.db = γv →
      Cs ∗ cmtFresh γ P D ∗ kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ bModeGic γ (md.gicOr g) ∗ bModeGout γ (md.goutOr g) ∗ dmFresh γ md gd ⊢
        |={⊤}=> (cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) ∗ genCur γ.db (1 : Qp).half.half (some gd))) :
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ hooksOkG G P W Pk h Pr Hk ∗ (∀ γ : BNames, hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
      kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ G γ D ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γv b) ∗
    sync.ownRWMutex (bF go!"mu" b) (bmGuard γv b) ∗
    bmStock b γv ∗ isDB db γd ∗
    dbFile db γv path ∗
    muOf t ↦ (zero_val sync.Mutex) ∗ txFOf t ↦ wtx ∗ pendOf t ↦ (W64 0) ∗ delOf t ↦ (W64 0) ∗
    ownWB (wbOf t) ⟨∅, ∅⟩ ∗ bF go!"txPostLockInsideApplyHook" b ↦ func.nil ∗
    ownDBN db γv γd D ∗ Cs ∗ ownWTx wtx γd D D ∗ txDB wtx γd db ∗
    sync.rwmutex.isRWMutex (rmuOf (baseOf rt)) γrw (nroot.@"rw") ∗
    sync.rwmutex.ownRWMutex γrw (rwmutex.RLocked 0) ∗
    initialReaderTokens γrw ∗
    rtxOf (baseOf rt) ↦ rtx ∗ txLive rtx γd 1 (bbolt.TxView.ro D) ∗ rdRest γd ∗
    rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
    structFieldRef txReadBuffer go!"txBuffer" (rbufOf (baseOf rt)) ↦
      ({ buckets' := m } : txBuffer) ∗
    structFieldRef txReadBuffer go!"bufVersion" (rbufOf (baseOf rt)) ↦ (W64 0) ∗
    ownMap m (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    rbktOf (baseOf rt) ↦ cm ∗ ownMap cm (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    tm ↦ (zero_val sync.RWMutex) ∗
    cmuOf b ↦ (zero_val sync.Mutex) ∗ cbufOf b ↦ Loc.null ∗ cverOf b ↦ (W64 0) ∗
    isChan sc γsc Unit ∗ ownChan γsc Unit .Idle ∗ isChan dc γdc Unit ∗ ownChan γdc Unit .Idle ∗
    bF go!"safeRangeDeleteMu" b ↦ (zero_val sync.RWMutex) ∗ bF go!"defragMu" b ↦ (zero_val sync.Mutex) ∗
    defragFldPre b md.tagOf.isSome ∗
    bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} db ∗ genCurAt γv (1 : Qp).half.half.half db ∗
    onFs (bbolt.boltCloserQ γd (1 : Qp).half) ⊢
    |={⊤}=> ∃ γ : BNames, ⌜γ.db = γv⌝ ∗ bFile γ path ∗ newPostKMG G γ P W Pk K b D md.tagOf Pr Hk ∗
      isStopChansAtMG (G γ) γ P (W γ) (Pk γ) b sc dc γsc γdc md.tagOf (Pr γ) ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P (W γ) (Pk γ) md.tagOf) .Pending ∗ runTok γ ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half 0 ∗
      bModeTag γ md.tagOf ∗ cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) := by
  iintro H
  imod backend_initGuardedIn G P W Pk K h b t rt tm wg db lg wtx rtx m cm γv γd path γrw D sc dc γsc γdc
    hP hrb md Cs Pr Hk hmk $$ H with ⟨%γ, %hγ, #Hfile, Hpost, Hrest⟩
  imodintro; iexists γ
  iframe Hfile Hrest
  isplitr; · ipureintro; exact hγ
  iapply newPostKMGIn_to_KMG $$ Hpost

/-- (I-B, W06) `backend_initG` preserving idle `rbOwnIn` (`newPostKMIn`). -/
theorem backend_initGIn [ThreadBoundLe GF (2 ^ 29)] (P : BParams) (W Pk K : BNames → IProp GF) (h : GoInterface)
    (b t rt tm wg db lg wtx rtx : Loc) (m cm : GoMap) (γv : VDB) (γd : DBNames) (path : GoString)
    (γrw : sync.rwmutex.RWMutexNames) (D : Data) (sc dc : GoChan) (γsc γdc : ChanNames)
    (hP : P.WfAt D) (hrb : receiptBound GF ≤ 2 ^ 60)
    (md : BMode HasLC.hasLC GF) (Cs : IProp GF)
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    (hmk : ∀ (γ : BNames) (g : GName) (gd : Gen), γ.db = γv →
      Cs ∗ cmtFresh γ P D ∗ kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ bModeGic γ (md.gicOr g) ∗ bModeGout γ (md.goutOr g) ∗ dmFresh γ md gd ⊢
        |={⊤}=> (cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) ∗ genCur γ.db (1 : Qp).half.half (some gd))) :
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ hooksOk P W Pk h Pr Hk ∗ (∀ γ : BNames, hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
      kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γv b) ∗
    sync.ownRWMutex (bF go!"mu" b) (bmGuard γv b) ∗
    bmStock b γv ∗ isDB db γd ∗
    dbFile db γv path ∗
    muOf t ↦ (zero_val sync.Mutex) ∗ txFOf t ↦ wtx ∗ pendOf t ↦ (W64 0) ∗ delOf t ↦ (W64 0) ∗
    ownWB (wbOf t) ⟨∅, ∅⟩ ∗ bF go!"txPostLockInsideApplyHook" b ↦ func.nil ∗
    ownDBN db γv γd D ∗ Cs ∗ ownWTx wtx γd D D ∗ txDB wtx γd db ∗
    sync.rwmutex.isRWMutex (rmuOf (baseOf rt)) γrw (nroot.@"rw") ∗
    sync.rwmutex.ownRWMutex γrw (rwmutex.RLocked 0) ∗
    initialReaderTokens γrw ∗
    rtxOf (baseOf rt) ↦ rtx ∗ txLive rtx γd 1 (bbolt.TxView.ro D) ∗ rdRest γd ∗
    rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
    structFieldRef txReadBuffer go!"txBuffer" (rbufOf (baseOf rt)) ↦
      ({ buckets' := m } : txBuffer) ∗
    structFieldRef txReadBuffer go!"bufVersion" (rbufOf (baseOf rt)) ↦ (W64 0) ∗
    ownMap m (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    rbktOf (baseOf rt) ↦ cm ∗ ownMap cm (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    tm ↦ (zero_val sync.RWMutex) ∗
    cmuOf b ↦ (zero_val sync.Mutex) ∗ cbufOf b ↦ Loc.null ∗ cverOf b ↦ (W64 0) ∗
    isChan sc γsc Unit ∗ ownChan γsc Unit .Idle ∗ isChan dc γdc Unit ∗ ownChan γdc Unit .Idle ∗
    bF go!"safeRangeDeleteMu" b ↦ (zero_val sync.RWMutex) ∗ bF go!"defragMu" b ↦ (zero_val sync.Mutex) ∗
    defragFldPre b md.tagOf.isSome ∗
    bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} db ∗ genCurAt γv (1 : Qp).half.half.half db ∗
    onFs (bbolt.boltCloserQ γd (1 : Qp).half) ⊢
    |={⊤}=> ∃ γ : BNames, ⌜γ.db = γv⌝ ∗ bFile γ path ∗ newPostKMIn γ P W Pk K b D md.tagOf Pr Hk ∗
      isStopChansAtM γ P (W γ) (Pk γ) b sc dc γsc γdc md.tagOf (Pr γ) ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P (W γ) (Pk γ) md.tagOf) .Pending ∗ runTok γ ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half 0 ∗
      bModeTag γ md.tagOf ∗ cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) := by
  iintro ⟨#Hvoff, #Hhk, Hmk, Hpre⟩
  ihave #Hhooks := hooksOkG_true P W Pk h Pr Hk $$ Hhk
  imod backend_initGuardedIn (fun _ _ => iprop(True)) P W Pk K h b t rt tm wg db lg wtx rtx
    m cm γv γd path γrw D sc dc γsc γdc hP hrb md Cs Pr Hk hmk $$ [Hmk Hpre]
    with ⟨%γ, %hγ, #Hfile, Hpost, #Hstop, Hrest⟩
  · iframe Hvoff Hhooks Hpre
    iintro %γ' Hfresh
    imod Hmk $$ %γ' Hfresh with ⟨HW, HPk, HK, HIc, HPr, Hhkc⟩
    imodintro; iframe HW HPk HK HIc HPr Hhkc
  imodintro; iexists γ
  iframe Hfile Hrest
  isplitr; · ipureintro; exact hγ
  isplitl [Hpost]
  · iapply newPostKMGIn_release (fun _ _ => iprop(True)) γ P W Pk K b D md.tagOf Pr Hk $$ Hpost
    iintro !> %_; itrivial
  · iapply isStopChansAtMG_release (fun _ => iprop(True)) γ P (W γ) (Pk γ) b sc dc γsc γdc md.tagOf (Pr γ) $$ Hstop
    iintro !> %_; itrivial

/-- **The backend's invariants and tokens**, allocated by `newBackend` once `newBatchTxBuffered`
has begun bbolt's transactions (`wtx` writing, `rtx` reading, both over `D`) and the backend's
fields are set: the backend (`isBackend`, its hooks' contract from `hooksOk`), its stop channels,
the clients' shares (`newPost`) and the `run` goroutine's (its spec's premises). The batch lock's
resources are the creator's, made from the client's half of the hook's own keys (`Hmk`) and (D22
receiver epochs, S8a, 2026-10-24) the fresh backend's payment rights (`bFresh`), traded for `K γ`. -/
theorem backend_initG [ThreadBoundLe GF (2 ^ 29)] (P : BParams) (W Pk K : BNames → IProp GF) (h : GoInterface)
    (b t rt tm wg db lg wtx rtx : Loc) (m cm : GoMap) (γv : VDB) (γd : DBNames) (path : GoString)
    (γrw : sync.rwmutex.RWMutexNames) (D : Data) (sc dc : GoChan) (γsc γdc : ChanNames)
    (hP : P.WfAt D) (hrb : receiptBound GF ≤ 2 ^ 60)
    -- (G1 (β)) the backend's mode, and its commit invariant from `Cs` and the fresh parts
    (md : BMode HasLC.hasLC GF) (Cs : IProp GF)
    -- (backend-il item (i), ledger 2026-12-12; I-B, I-L) the lock's view-indexed resource and the hook's certificate
    (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
    -- (K-16) with the client law of the certificate (crash mode) and the certificate predicate's name
    (hmk : ∀ (γ : BNames) (g : GName) (gd : Gen), γ.db = γv →
      Cs ∗ cmtFresh γ P D ∗ kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ bModeGic γ (md.gicOr g) ∗ bModeGout γ (md.goutOr g) ∗ dmFresh γ md gd ⊢
        |={⊤}=> (cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) ∗ genCur γ.db (1 : Qp).half.half (some gd))) :
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ hooksOk P W Pk h Pr Hk ∗ (∀ γ : BNames, hkOwn γ (hkData P D) ∗ hkcOwn γ (hkData P D) ∗ bFresh γ ={⊤}=∗ W γ ∗ Pk γ ∗ K γ ∗
      kbIcMR P W Pk md γ D (Pr γ) (Hk γ) ∗ Pr γ (rbData P D) ∗ hkcLaw γ P (W γ) (Pk γ)) ∗
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗ rtmuOf (baseOf rt) ↦□ tm ∗
    bF go!"stopc" b ↦□ sc ∗ bF go!"donec" b ↦□ dc ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (bmGuard γv b) ∗
    sync.ownRWMutex (bF go!"mu" b) (bmGuard γv b) ∗
    -- Read slots of `b.mu` for both pools.
    bmStock b γv ∗ isDB db γd ∗
    dbFile db γv path ∗
    muOf t ↦ (zero_val sync.Mutex) ∗ txFOf t ↦ wtx ∗ pendOf t ↦ (W64 0) ∗ delOf t ↦ (W64 0) ∗
    ownWB (wbOf t) ⟨∅, ∅⟩ ∗ bF go!"txPostLockInsideApplyHook" b ↦ func.nil ∗
    ownDBN db γv γd D ∗ Cs ∗ ownWTx wtx γd D D ∗ txDB wtx γd db ∗
    sync.rwmutex.isRWMutex (rmuOf (baseOf rt)) γrw (nroot.@"rw") ∗
    sync.rwmutex.ownRWMutex γrw (rwmutex.RLocked 0) ∗
    initialReaderTokens γrw ∗
    rtxOf (baseOf rt) ↦ rtx ∗ txLive rtx γd 1 (bbolt.TxView.ro D) ∗ rdRest γd ∗
    rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
    structFieldRef txReadBuffer go!"txBuffer" (rbufOf (baseOf rt)) ↦
      ({ buckets' := m } : txBuffer) ∗
    structFieldRef txReadBuffer go!"bufVersion" (rbufOf (baseOf rt)) ↦ (W64 0) ∗
    ownMap m (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    rbktOf (baseOf rt) ↦ cm ∗ ownMap cm (DFrac.own 1) (∅ : GMap w64 Loc) ∗
    tm ↦ (zero_val sync.RWMutex) ∗
    cmuOf b ↦ (zero_val sync.Mutex) ∗ cbufOf b ↦ Loc.null ∗ cverOf b ↦ (W64 0) ∗
    isChan sc γsc Unit ∗ ownChan γsc Unit .Idle ∗ isChan dc γdc Unit ∗ ownChan γdc Unit .Idle ∗
    bF go!"safeRangeDeleteMu" b ↦ (zero_val sync.RWMutex) ∗ bF go!"defragMu" b ↦ (zero_val sync.Mutex) ∗
    defragFldPre b md.tagOf.isSome ∗
    bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} db ∗ genCurAt γv (1 : Qp).half.half.half db ∗
    onFs (bbolt.boltCloserQ γd (1 : Qp).half) ⊢
    |={⊤}=> ∃ γ : BNames, ⌜γ.db = γv⌝ ∗ bFile γ path ∗ newPostKM γ P W Pk K b D md.tagOf Pr Hk ∗
      isStopChansAtM γ P (W γ) (Pk γ) b sc dc γsc γdc md.tagOf (Pr γ) ∗
      ownBroadcastChan dc γdc (bDoneEscM γ P (W γ) (Pk γ) md.tagOf) .Pending ∗ runTok γ ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ ghostVar γ.used (1 : Qp).half 0 ∗
      bModeTag γ md.tagOf ∗ cmtInvM γ P (W γ) (Pk γ) md (Hk γ) (Pr γ) := by
  iintro ⟨#Hvoff, #Hhk, Hmk, Hpre⟩
  ihave #Hhooks := hooksOkG_true P W Pk h Pr Hk $$ Hhk
  imod backend_initGuarded (fun _ _ => iprop(True)) P W Pk K h b t rt tm wg db lg wtx rtx
    m cm γv γd path γrw D sc dc γsc γdc hP hrb md Cs Pr Hk hmk $$ [Hmk Hpre]
    with ⟨%γ, %hγ, #Hfile, Hpost, #Hstop, Hrest⟩
  · iframe Hvoff Hhooks Hpre
    iintro %γ' Hfresh
    imod Hmk $$ %γ' Hfresh with ⟨HW, HPk, HK, HIc, HPr, Hhkc⟩
    imodintro; iframe HW HPk HK HIc HPr Hhkc
  imodintro; iexists γ
  iframe Hfile Hrest
  isplitr; · ipureintro; exact hγ
  isplitl [Hpost]
  · iapply newPostKMG_release (fun _ _ => iprop(True)) γ P W Pk K b D md.tagOf Pr Hk $$ Hpost
    iintro !> %_; itrivial
  · iapply isStopChansAtMG_release (fun _ => iprop(True)) γ P (W γ) (Pk γ) b sc dc γsc γdc md.tagOf (Pr γ) $$ Hstop
    iintro !> %_; itrivial

end alloc2

end backend
end EtcdGrove
end Perennial

/-
The read side's part of the batch transaction's `Unlock` and commit (`batch_tx.go`): the
transitions of `readTx.mu`'s resource (`rtRes`, held whole through `readTx.Lock`) that the
write-back and the commit make, and the rollback goroutine's `Wait`. Lean-first (no Rocq
counterpart); see `InvBackend.lean` and `notes/decisions.md`, "The backend: the buffers, bbolt
as a key-value contract, the locks and the views".

**The write-back** (`Unlock`, `pending != 0`): `rtRes_wb_open` gives the read buffer
(`ownRB`, for `txWriteBuffer.writeback`) and keeps the rest (`rtWb`); `rtRes_wb_close` takes
the written-back buffer `writebackR W R` (a new version, the history's state `(ver + 1, 0)`),
the clients' whole share of the view and the batch lock's quarter, and gives back `rtRes`. With
`win` (the commit follows: a delete is pending), the window opens: the clients' share is
deposited in `cacheInv` and the new state is poisoned (never cached), since the commit changes
the readers' view under an unchanged version.

**The commit** (`unsafeCommit`): `rtRes_cm_open` gives the shared transaction's fields and the
read buffer (for `readTx.reset`), ends the interval (deposits `wgOpen 1` in its `WaitGroup`'s
protocol) and hands the rollback goroutine `rollbackRes` (with which `wp_rollback_Wait` waits
for the readers and gets the whole bbolt read transaction back, for `Rollback`), keeping the rest
(`rtCm`); `rtRes_cm_close` takes the reset fields and buffer and the new bbolt read
transaction (or, at `CommitAndStop`, `bStopped`), allocates the new interval's invariants, and
records the state `(ver, i + 1)` (the version unchanged) with the new committed data. In an
`Unlock`'s window it gives back the clients' share, the view moved to a logical view `L'` the new
physical view is thin of; out of one the logical view is kept, the new physical view thin of the old
(question 2, 2026-10-29; until then the readers' view unchanged out of a window).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

/-- A reset read buffer is safe over any committed data (its buckets are empty). -/
theorem safeRv_reset (P : BParams) (C : Data) (R : RBuf) : safeRv P (C, R.reset) := by
  intro n i _ _ kc vc e _ he
  have h0 : bkOf (bksReset R.bks) i = [] := by
    unfold bkOf bksReset
    show (((R.bks.filter _).fmap _).lookup i).getD [] = []
    rw [show ((R.bks.filter (fun _ es => !es.isEmpty)).fmap (fun _ => ([] : List Ent))).lookup i =
      ((R.bks.lookup i).filter (fun es => !es.isEmpty)).map (fun _ => []) from rfl]
    cases R.bks.lookup i with
    | none => rfl
    | some es => simp only [Option.filter]; split <;> rfl
  exact absurd he (by show e ∉ bkOf (bksReset R.bks) i; rw [h0]; simp)

/-- A reset read buffer is clean (the restore plan's R5a). -/
theorem rbClean_reset (P : BParams) (R : RBuf) : rbClean P R.reset := by
  intro n i _ _
  unfold bkOf
  show (((R.bks.filter _).fmap _).lookup i).getD [] = []
  rw [show ((R.bks.filter (fun _ es => !es.isEmpty)).fmap (fun _ => ([] : List Ent))).lookup i =
    ((R.bks.lookup i).filter (fun es => !es.isEmpty)).map (fun _ => []) from rfl]
  cases R.bks.lookup i with
  | none => rfl
  | some es => simp only [Option.filter]; split <;> rfl

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `readTx.mu`'s resource during a write-back of the read buffer `R` over the committed data
`C`, but the read buffer. -/
def rtWb (γ : BNames) (P : BParams) (rt : Loc) (C : Data) (R : RBuf) (nm : DBNames) : IProp GF :=
  iprop(∃ (rd : RdSt) (cm : GoMap) (H : GMap (w64 × Nat) RView) (L : VData), ⌜rd.win = false⌝ ∗
    rbktOf (baseOf rt) ↦ cm ∗ rtRest γ P rt 1 rd (C, R) cm H (L := L) ∗
    -- (I-B; D67 step 1c) the batch lock's physical half but the read buffer, joined in for the write-back
    rtxOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} rd.rtx ∗
    txLive rd.rtx nm (1 : Qp).half.half (bbolt.TxView.ro C) ∗ ghostVar γ.hkc (1 : Qp).half.half (hkData P C) ∗ □ intvInv γ P rd.rtx nm cm C)

/-- `readTx.mu`'s resource during a commit from the readers' state `(C, R)` (in a window or
not): its ghost state, without the shared transaction's fields, the read buffer and the
interval. -/
def rtCm (γ : BNames) (P : BParams) (C : Data) (R : RBuf) (win : Bool) (nm : DBNames) : IProp GF :=
  iprop(∃ (rd : RdSt) (H : GMap (w64 × Nat) RView) (L : VData),
    ghostVar γ.rd 1 rd ∗ viewQ γ (1 : Qp).half.half (vData P (C, R)) L ∗
    ghostVar γ.rvs (1 : Qp).half ((C, R), win, nm) ∗
    ghostVar γ.cur (1 : Qp).half ((R.ver, rd.idx), win) ∗ ghostVar γ.cln (1 : Qp).half rd.cln ∗
    rbrHalves γ P 1 (C, R) ∗ ghostMapAuth γ.hist 1 H ∗
    ⌜rd.win = win ∧ R.Wf ∧ idsOk P R.bks ∧ H.lookup (R.ver, rd.idx) = some (C, R) ∧
      (∀ k rv', H.lookup k = some rv' → keyLe k (R.ver, rd.idx)) ∧ (win = true → rd.idx = 0)⌝ ∗
    histAt γ R.ver rd.idx (C, R) ∗ cacheValid γ P (C, R) rd.idx L ∗
    (if win then poisonAt γ R.ver rd.idx else iprop(True)) ∗
    ownTokAuthDfrac γ.rdt DFrac.discard rdMax)

/-- What the rollback goroutine of an ended interval holds: the interval's `WaitGroup`, closed
to readers (its waiters' authority), the other half of the bbolt read transaction and its
snapshot. -/
def rollbackRes0 (γ : BNames) (rtx wg : Loc) (nm : DBNames) (D : Data) : IProp GF :=
  iprop(∃ (γwg : sync.WaitGroupNames) (γw γo γt : GName) (db : Loc),
    sync.isWaitGroup wg γwg (bN.@"wg") ∗ inv (bN.@"wgi") (wgBody γ rtx nm D γwg γw γo γt) ∗
    sync.ownWaitGroupWaiters γwg 0 ∗ ghostVar γt 1 () ∗ txLive rtx nm (1 : Qp).half (bbolt.TxView.ro D) ∗
    isDB db nm)

/-- (I-B; D67 step 1c) What the rollback goroutine holds: `rollbackRes0`, `readTx.mu`'s half of the
transaction, and the batch lock's quarter (`rtPhB`), joined in after the pre-commit hook (`rtRes_cm_join`). -/
def rollbackRes (γ : BNames) (rtx wg : Loc) (nm : DBNames) : IProp GF :=
  iprop(∃ D : Data, rollbackRes0 γ rtx wg nm D ∗ txLive rtx nm (1 : Qp).half.half (bbolt.TxView.ro D))

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `rtCm`'s half of `γ.rvs`, out and back. -/
theorem rtCm_rvs (γ : BNames) (P : BParams) (C : Data) (R : RBuf) (win : Bool) (nm : DBNames) :
    rtCm (GF := GF) γ P C R win nm ⊢ ghostVar γ.rvs (1 : Qp).half ((C, R), win, nm) ∗
      (ghostVar γ.rvs (1 : Qp).half ((C, R), win, nm) -∗ rtCm γ P C R win nm) := by
  unfold rtCm
  iintro ⟨%rd, %H, %L, Hrd, Hview, Hrvs, Hr⟩
  iframe Hrvs
  iintro Hrvs
  iexists rd, H, L
  iframe

/-- (D67 step 1c) **A write-locker joins the read buffer's halves** (`readTx.mu`'s and the batch lock's). -/
theorem rbAt_halves_ownRB (txr : Loc) (m m' : GoMap) (Pb Pb' : BksPhys) (R : RBuf) (h : bksOk Pb R.bks) :
    rbAt (GF := GF) txr (DFrac.own (1 : Qp).half) m Pb R ∗ rbAt txr (DFrac.own (1 : Qp).half) m' Pb' R ⊢
      ownRB txr R := by
  iintro ⟨H1, H2⟩
  ihave %he := rbAt_agree txr _ _ m m' Pb Pb' R $$ [H1 H2]
  · iframe H1 H2
  obtain ⟨rfl, rfl⟩ := he
  ihave H := (rbAt_half_split txr m Pb R).2 $$ [H1 H2]
  · iframe
  iapply rbAt_ownRB txr m Pb R h $$ H

/-- (I-B; D67 step 1c, ledger 1df751cf45e) **The batch lock's holder's view of the shared read transaction**,
out of the held batch lock (for `readTx.UnsafeRange.specBL`: Go's `UnsafeConsistentIndex` from the post-lock hook,
without `RLock`), at the readers' state `(st.C, st.R)`, and back. -/
theorem batchLocked_rtHeldBL (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (c : Bool) :
    batchLocked (GF := GF) γ P b st c ⊢ ∃ rtx, rtHeldBLN γ P b rtx st.nm (st.C, st.R) ∗
      (rtHeldBLN γ P b rtx st.nm (st.C, st.R) -∗ batchLocked γ P b st c) := by
  unfold batchLocked batchLockedAt batchPhys rtBL
  iintro ⟨%t, %db, #Ht, Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, Hwtx, #Htxdb, Hmu, #Hbdb, %rtx, HrB,
    Hinm⟩, Hg, %Hwf⟩
  iexists rtx
  iframe HrB
  iintro HrB
  iexists t, db
  iframe Ht Hown Hg
  isplitl [Htxf Hpend Hdel HW Hhkf Hhk Hdb Hwtx Hmu HrB Hinm]
  · iexists hk
    iframe; iframe #
    try (iexists rtx; iframe HrB Hinm)
  try (ipureintro; exact Hwf)

/-- (D67 step 1c) A closing lemma's `if stop` part, at `stop = false`. -/
theorem ite_false_ent (A B : IProp GF) : (if false = true then A else B) ⊢ B := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

/-! ## The write-back -/

/-- Before the write-back: the read buffer out of `readTx.mu`'s resource (the batch lock's
share of `γ.rvs` says which). -/
theorem rtRes_wb_open (γ : BNames) (P : BParams) (rt : Loc) (C : Data) (R : RBuf) (rtx : Loc) {nm : DBNames} :
    rtRes (GF := GF) γ P rt 1 ∗ rtPhB γ P rt rtx nm (C, R) ∗ ghostVar γ.rvs (1 : Qp).half ((C, R), false, nm) ⊢
      ownRB (rbufOf (baseOf rt)) R ∗ ⌜R.Wf ∧ idsOk P R.bks⌝ ∗ rtWb γ P rt C R nm ∗
      ghostVar γ.rvs (1 : Qp).half ((C, R), false, nm) := by
  unfold rtRes rtResAt rtPhB
  iintro ⟨⟨%rd, %rv, %H, %L, %m, %Pb, %cm, Hrb, %Hok, Hcm, Hr⟩,
    ⟨%m', %Pb', %cm', Hrb', Hcm', Hrtx', Hl', #Hi', HhkcB, -⟩, Hb⟩
  unfold rtRest rtCore
  icases Hr with ⟨Hview, Hrd, Hrvs, Hr⟩
  icombine Hrvs Hb gives %Heq0
  have Heq := Heq0.2
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, Hw, -⟩ := Heq
  -- (D67 step 1c) the batch lock's halves joined in
  ihave Hown := rbAt_halves_ownRB _ m m' Pb Pb' R Hok $$ [$Hrb $Hrb']
  icases typedPointsto_half_combine _ cm cm' 1 $$ [$Hcm $Hcm'] with ⟨%hcm, Hcm⟩
  subst hcm
  icases Hr with ⟨Hcur, Hcln, Hhist, Hrtx, Hwg, %Hf, Hr⟩
  icombine Hrtx Hrtx' gives %hrtx
  subst hrtx
  iframe
  isplitr
  · ipureintro; exact ⟨Hf.1, Hf.2.1⟩
  unfold rtWb
  iexists rd, cm, H, L
  unfold rtRest rtCore
  iframe
  iframe #
  ipureintro; exact ⟨Hw, Hf⟩

/-- The view's two quarters and the clients' half updated together. -/
theorem view_upd3 (γ : BNames) (a1 a2 a3 b : VData) :
    ghostVar (GF := GF) γ.view (1 : Qp).half.half a1 ∗ ghostVar γ.view (1 : Qp).half.half a2 ∗
      ghostVar γ.view (1 : Qp).half a3 ⊢
    |==> (ghostVar γ.view (1 : Qp).half.half b ∗ ghostVar γ.view (1 : Qp).half.half b ∗
      ghostVar γ.view (1 : Qp).half b) := by
  iintro ⟨H1, H2, H3⟩
  icombine H1 H2 gives %h12
  obtain ⟨_, rfl⟩ := h12
  ihave H12 := ((ghostVar_fractional (GF := GF) γ.view a1).fractional
    (1 : Qp).half.half (1 : Qp).half.half).2 $$ [H1 H2]
  · iframe
  have Hq : ((1 : Qp).half.half + (1 : Qp).half.half) + (1 : Qp).half = 1 := by
    rw [Qp.half_add_half, Qp.half_add_half]
  imod ghostVar_update_2 b γ.view a1 _ a3 _ Hq $$ H12 H3 with ⟨H12, H3⟩
  icases ghostVar_split γ.view b (1 : Qp).half.half (1 : Qp).half.half $$ H12 with ⟨H1, H2⟩
  imodintro
  iframe

theorem rtIntv_congr (γ : BNames) (P : BParams) (q : Qp) (rd rd' : RdSt) (cm : GoMap) (D : Data)
    (h1 : rd'.rtx = rd.rtx) (h2 : rd'.wg = rd.wg) (h3 : rd'.γw = rd.γw) (h4 : rd'.γo = rd.γo)
    (h5 : rd'.live = rd.live) (h6 : rd'.γt = rd.γt) (h7 : rd'.nm = rd.nm) :
    rtIntv (GF := GF) γ P q rd cm D ⊢ rtIntv γ P q rd' cm D := by
  unfold rtIntv; rw [h1, h2, h3, h4, h5, h6, h7]

/-- The clients' half of the clean flag clears `readTx.mu`'s (held whole): both `false` (a
write-back that changes the view may put off the hook's buckets; the restore plan's R5a). -/
theorem rtCore_clear_cln (γ : BNames) (P : BParams) (rt : Loc) (rd : RdSt) (rv : RView)
    (cm : GoMap) (H : GMap (w64 × Nat) RView) (c : Bool) (L : VData) :
    rtCore (GF := GF) γ P rt 1 rd rv cm H (L := L) ∗ ghostVar γ.cln (1 : Qp).half c ⊢
      |==> (rtCore γ P rt 1 { rd with cln := false } rv cm H (L := L) ∗
        ghostVar γ.cln (1 : Qp).half false) := by
  iintro ⟨Hc, Hcl⟩
  unfold rtCore clnPart
  icases Hc with ⟨Hrd, Hrvs, Hcur, ⟨Hcln, -, Hrbr, Hhkc⟩, Hhist, Hrtx, Hwg, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv,
    #Hfk⟩
  imod ghostVar_update_halves false γ.cln _ _ $$ Hcln Hcl with ⟨Hcln, Hcl⟩
  imod ghostVar_update { rd with cln := false } γ.rd rd $$ Hrd with Hrd
  imodintro
  iframe Hcl
  iframe; iframe #
  isplitr
  · ipureintro; intro h; cases h
  isplitr
  · ipureintro; exact Hf
  iapply (rtIntv_congr γ P 1 rd { rd with cln := false } cm rv.1 rfl rfl rfl rfl rfl rfl rfl) $$ Hiv

/-- The write-back's common part: the new version's state `(ver + 1, 0)`, given the view's
quarter already at the new view, the clients' share to deposit for a window. -/
theorem wb_core (γ : BNames) (P : BParams) (rt : Loc) (W : WBuf) (C : Data) (R : RBuf)
    (win : Bool) (L' : VData) (Rr : IProp GF) (hW : idsOk P W.bks) (hver : uint.Z R.ver + 1 < 2 ^ 64)
    (hsafe : safeRv P (C, writebackR W R)) {nm : DBNames} :
    cacheInv (GF := GF) γ ∗
      (∃ (rd : RdSt) (cm : GoMap) (H : GMap (w64 × Nat) RView) (L0 : VData), ⌜rd.win = false⌝ ∗
        ⌜rd.cln = true → rbClean P R → rbClean P (writebackR W R)⌝ ∗
        rbktOf (baseOf rt) ↦ cm ∗ rtCore γ P rt 1 rd (C, R) cm H (L := L0) ∗
        rtxOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} rd.rtx ∗
        txLive rd.rtx nm (1 : Qp).half.half (bbolt.TxView.ro C) ∗ ghostVar γ.hkc (1 : Qp).half.half (hkData P C) ∗ □ intvInv γ P rd.rtx nm cm C) ∗
      viewQ γ (1 : Qp).half.half (vData P (C, writebackR W R)) L' ∗
      ownRB (rbufOf (baseOf rt)) (writebackR W R) ∗
      ghostVar γ.rvs (1 : Qp).half ((C, R), false, nm) ∗
      (if win then iprop(∃ vd, bView γ 1 vd) else iprop(True)) ∗ fkRd γ P (C, writebackR W R) ∗
      (rbrHalves γ P 1 (C, R) -∗ |={⊤}=> rbrHalves γ P 1 (C, writebackR W R) ∗ Rr) ⊢
    |={⊤}=> (rtRes γ P rt 1 ∗ ghostVar γ.rvs (1 : Qp).half ((C, writebackR W R), win, nm) ∗ Rr ∗
      (∃ rtx, rtPhB γ P rt rtx nm (C, writebackR W R))) := by
  iintro ⟨#Hci, ⟨%rd, %cm, %H, %L0, %Hw, %Hkeep, Hcm, Hc, HrtxB, HlB, HhkcB, #HiB⟩, Hview, Hrb, Hb, Hdep, #Hfk', Hupd⟩
  ihave #Hth : thinV γ (vData P (C, writebackR W R)) L' $$ [Hview]
  · iunfold viewQ at Hview; icases Hview with ⟨-, #Ht⟩; iexact Ht
  unfold rtCore clnPart
  icases Hc with ⟨Hrd, Hrvs, Hcur, ⟨Hcln, %Hcl, Hrbr, Hhkc⟩, Hhist, Hrtx, Hwg, %Hf, #Hha, #Hcv, Hpo, #Hauth,
    Hiv, -⟩
  icombine Hrvs Hb gives %Hnm0
  have hnm : rd.nm = nm := (Prod.mk.inj (Prod.mk.inj Hnm0.2).2).2
  subst hnm
  -- (A1) the tracked buckets' readers' contents, by the caller's update
  imod Hupd $$ Hrbr with ⟨Hrbr, HRr⟩
  have Hcl' : rd.cln = true → rbClean P (writebackR W R) := fun h => Hkeep h (Hcl h)
  obtain ⟨hRwf, hids, hHl, hHall, -⟩ := Hf
  -- `γ.rvs`
  imod ghostVar_update_halves ((C, writebackR W R), win, rd.nm) γ.rvs _ _ $$ Hrvs Hb with ⟨Hrvs, Hb⟩
  -- the layout: index 0, the window
  let rd' : RdSt := { rd with idx := 0, win := win }
  imod ghostVar_update rd' γ.rd rd $$ Hrd with Hrd
  -- the history
  have hfresh := fresh_next_ver H R.ver rd.idx hHall hver
  imod ghost_map_insert_persist (R.ver + W64 1, 0) (C, writebackR W R) hfresh $$ Hhist
    with ⟨Hhist, #Hnew⟩
  -- the cache's marks
  unfold cacheInv
  iinv Hci with ⟨%Cs, %k, %w0, >Hca, >#Hels, >Hcurinv, >Hcvw, >%Hcs, Hwin⟩ Hclose
  icombine Hcur Hcurinv gives %Hck
  have Hk := Hck.2
  simp only [Prod.mk.injEq] at Hk
  obtain ⟨rfl, rfl⟩ := Hk
  rw [Hw]
  imod ghostVar_update_halves (((R.ver + W64 1), 0), win) γ.cur _ _ $$ Hcur Hcurinv
    with ⟨Hcur, Hcurinv⟩
  have hcfresh := fresh_next_ver Cs R.ver rd.idx (fun k b h => Hcs.1 k b h) hver
  iclear Hwin
  -- the new state's facts
  have hR'wf : (writebackR W R).Wf := writebackR_wf W hRwf
  have hR'ids : idsOk P (writebackR W R).bks := idsOk_writebackR hW hids
  ihave #Hcv' : cacheValid γ P (C, writebackR W R) 0 L' $$ []
  · unfold cacheValid
    rw [show (C, writebackR W R).2.ver = R.ver + W64 1 from rfl]
    iintro !> %i %rv' %hi #Hh' _
    have : i = 0 := by omega
    subst this
    unfold histAt
    ihave %Hag := ghostMapElem_agree (R.ver + W64 1, 0) γ.hist _ _ _ _ $$ Hnew Hh'
    subst Hag
    iexact Hth
  icases ownRB_rbAt _ _ $$ Hrb with ⟨%m, %Pb, Hrb, %Hok⟩
  -- (I-B; D67 step 1c) the batch lock's physical half split back off, at the new state
  icases (rbAt_half_split _ m Pb (writebackR W R)).1 $$ Hrb with ⟨Hrb, HrbB⟩
  icases (typedPointsto_half_split _ cm 1).1 $$ Hcm with ⟨Hcm, HcmB⟩
  ihave %Hhk := fkRd_hkRdV γ P (C, writebackR W R) $$ Hfk'
  ihave HB : (∃ rtx, rtPhB γ P rt rtx rd.nm (C, writebackR W R)) $$ [HrbB HcmB HrtxB HlB HhkcB]
  · iexists rd.rtx
    unfold rtPhB
    iexists m, Pb, cm
    iframe; iframe #
    ipureintro; exact ⟨Hok, hR'wf, hR'ids, Hhk⟩
  -- close the cache's invariant (a window: the clients' share deposited, the state poisoned)
  have h1 : ∀ k' b, Cs.lookup k' = some b → keyLe k' (R.ver + W64 1, 0) :=
    fun k' b h => keyLe_next_ver (Hcs.1 k' b h) hver
  have h2 : Cs.lookup (R.ver + W64 1, 0) ≠ some false := by rw [hcfresh]; simp
  cases win
  · imod Hclose $$ [Hca Hcurinv Hcvw] with -
    · inext
      iexists Cs, (R.ver + W64 1, 0), false
      iframe; iframe #
      isplitr
      · ipureintro; first | exact ⟨h1, fun _ => h2⟩ | exact ⟨⟨h1, fun _ => h2⟩, trivial⟩
      ileft; ipureintro; trivial
    ihave Hpo' : (if false = true then poisonAt γ (R.ver + W64 1) 0 else iprop(True)) $$ []
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    imodintro
    iframe Hb HRr HB
    unfold rtRes rtResAt rtRest rtCore clnPart
    iexists rd', (C, writebackR W R), H.insert (R.ver + W64 1, 0) (C, writebackR W R), L', m, Pb, cm
    simp only [rd']
    iframe
    iframe #
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hcl'
    isplitr
    · ipureintro
      refine ⟨hR'wf, hR'ids, GMap.lookup_insert _ _ _, ?_, fun _ => trivial, hsafe⟩
      intro k rv' hk
      by_cases hkk : (R.ver + W64 1, 0) = k
      · subst hkk; exact keyLe_refl _
      · rw [GMap.lookup_insert_ne _ _ hkk] at hk; exact keyLe_next_ver (hHall k rv' hk) hver
    isplitr
    · rw [show (writebackR W R).ver = R.ver + W64 1 from rfl]; unfold histAt; iexact Hnew
    first
      | iapply (rtIntv_congr γ P 1 rd { rd with idx := 0, win := false } cm C rfl rfl rfl rfl rfl rfl rfl)
          $$ Hiv
      | iapply (rtIntv_congr γ P 1 rd { rd with idx := 0, win := true } cm C rfl rfl rfl rfl rfl rfl rfl)
          $$ Hiv
  · imod ghost_map_insert_persist (R.ver + W64 1, 0) false hcfresh $$ Hca with ⟨Hca, #Hpo⟩
    simp only [↓reduceIte]
    icases Hdep with ⟨%vd, Hdep⟩
    ihave #Hels' : [∗map] k' ↦ b ∈ Cs.insert (R.ver + W64 1, 0) false,
        ghostMapElem γ.cached k' DFrac.discard b $$ []
    · iapply (BigSepM.bigSepM_insert_elim (M := GMap (w64 × Nat)) (m := Cs)
        (Φ := fun k b => ghostMapElem (GF := GF) γ.cached k DFrac.discard b)
        (i := (R.ver + W64 1, 0)) (x := false)) $$ Hpo Hels
    imod Hclose $$ [Hca Hcurinv Hcvw Hdep] with -
    · inext
      iexists Cs.insert (R.ver + W64 1, 0) false, (R.ver + W64 1, 0), true
      iframe Hca Hcurinv Hcvw
      iframe #
      isplitr
      · ipureintro
        constructor
        · intro k' b h
          by_cases hk : k' = (R.ver + W64 1, 0)
          · subst hk; exact keyLe_refl _
          · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk)] at h; exact h1 k' b h
        · intro h; cases h
      iright; iexists vd; iexact Hdep
    ihave Hpo' : (if true = true then poisonAt γ (R.ver + W64 1) 0 else iprop(True)) $$ []
    · simp only [↓reduceIte]; unfold poisonAt; iexact Hpo
    imodintro
    iframe Hb HRr HB
    unfold rtRes rtResAt rtRest rtCore clnPart
    iexists rd', (C, writebackR W R), H.insert (R.ver + W64 1, 0) (C, writebackR W R), L', m, Pb, cm
    simp only [rd']
    iframe
    iframe #
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hcl'
    isplitr
    · ipureintro
      refine ⟨hR'wf, hR'ids, GMap.lookup_insert _ _ _, ?_, fun _ => trivial, hsafe⟩
      intro k rv' hk
      by_cases hkk : (R.ver + W64 1, 0) = k
      · subst hkk; exact keyLe_refl _
      · rw [GMap.lookup_insert_ne _ _ hkk] at hk; exact keyLe_next_ver (hHall k rv' hk) hver
    isplitr
    · rw [show (writebackR W R).ver = R.ver + W64 1 from rfl]; unfold histAt; iexact Hnew
    first
      | iapply (rtIntv_congr γ P 1 rd { rd with idx := 0, win := false } cm C rfl rfl rfl rfl rfl rfl rfl)
          $$ Hiv
      | iapply (rtIntv_congr γ P 1 rd { rd with idx := 0, win := true } cm C rfl rfl rfl rfl rfl rfl rfl)
          $$ Hiv

/-- After the write-back of `W`: the new version's state, the view updated (the clients' whole
share, the batch lock's quarter and the readers' quarter). Out of a window, to the logical view
`L'` the new physical view is thin of (a put session's `relog`: question 2, 2026-10-29); with `win`,
the window opens at the exact new physical view (the clients' share stays in `cacheInv`; the
commit's close moves it to the logical view: review round 11, R11-2). -/
theorem rtRes_wb_close (γ : BNames) (P : BParams) (rt : Loc) (W : WBuf) (C : Data) (R : RBuf)
    (vd L0 L' : VData) (win : Bool) (Rr X : IProp GF) (E : CoPset) (hW : idsOk P W.bks)
    (hver : uint.Z R.ver + 1 < 2 ^ 64) (hsafe : safeRv P (C, writebackR W R)) {nm : DBNames} :
    cacheInv (GF := GF) γ ∗ rtWb γ P rt C R nm ∗ ownRB (rbufOf (baseOf rt)) (writebackR W R) ∗
      ghostVar γ.rvs (1 : Qp).half ((C, R), false, nm) ∗
      viewQ γ (1 : Qp).half.half (vData P (C, R)) L0 ∗
      (|={⊤, E}=> bView γ 1 vd ∗
        (bView γ 1 (if win then vData P (C, writebackR W R) else L') ={E, ⊤}=∗
          (if win then bView γ 1 (vData P (C, writebackR W R)) else X))) ∗
      fkRd γ P (C, writebackR W R) ∗
      (if win then iprop(True) else thinV γ (vData P (C, writebackR W R)) L') ∗
      (rbrHalves γ P 1 (C, R) -∗ |={⊤}=> rbrHalves γ P 1 (C, writebackR W R) ∗ Rr) ⊢
    |={⊤}=> (rtRes γ P rt 1 ∗ ghostVar γ.rvs (1 : Qp).half ((C, writebackR W R), win, nm) ∗ Rr ∗
      viewQ γ (1 : Qp).half.half (vData P (C, writebackR W R))
        (if win then vData P (C, writebackR W R) else L') ∗
      (if win then iprop(True) else X) ∗ (∃ rtx, rtPhB γ P rt rtx nm (C, writebackR W R))) := by
  iintro ⟨#Hci, Hwb, Hrb, Hb, Hvq, Hbv, #Hfk', #HthL, Hupd⟩
  unfold rtWb rtRest
  icases Hwb with ⟨%rd, %cm, %H, %L, %Hw, Hcm, ⟨Hvr, Hcore⟩, HrtxB, HlB, HhkcB, #HiB⟩
  iunfold viewQ at Hvr Hvq
  icases Hvr with ⟨Hvr, -⟩
  icases Hvq with ⟨Hvq, -⟩
  imod Hbv with ⟨Hbv, Hfinish⟩
  iunfold bView at Hbv
  iunfold bViewC at Hbv
  icases Hbv with ⟨%c, Hvc, Hcw, Hcl⟩
  imod rtCore_clear_cln γ P rt rd (C, R) cm H c L $$ [Hcore Hcl] with ⟨Hcore, Hcl⟩
  · iframe
  imod view_upd3 γ _ _ _ (if win then vData P (C, writebackR W R) else L') $$ [Hvr Hvq Hvc]
    with ⟨Hvr, Hvq, Hvc⟩
  · iframe
  imod Hfinish $$ [Hvc Hcw Hcl] with HX
  · unfold bView bViewC
    iexists false
    iframe
  ihave #Hth : thinV γ (vData P (C, writebackR W R)) (if win then vData P (C, writebackR W R) else L')
    $$ []
  · cases win
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact HthL
    · simp only [↓reduceIte]; iapply thinV_refl
  ihave Hvr : viewQ γ (1 : Qp).half.half (vData P (C, writebackR W R))
      (if win then vData P (C, writebackR W R) else L') $$ [Hvr]
  · iunfold viewQ; iframe Hvr; iexact Hth
  ihave Hvq : viewQ γ (1 : Qp).half.half (vData P (C, writebackR W R))
      (if win then vData P (C, writebackR W R) else L') $$ [Hvq]
  · iunfold viewQ; iframe Hvq; iexact Hth
  cases win
  · imod wb_core γ P rt W C R false _ Rr hW hver hsafe $$ [Hcm Hcore HrtxB HlB HhkcB Hvr Hrb Hb Hupd]
      with ⟨Hres, Hb, HRr, HB⟩
    · iframe Hci
      isplitl [Hcm Hcore HrtxB HlB HhkcB]
      · iexists { rd with cln := false }
        iframe Hcore; iframe; iframe #
        ipureintro; exact ⟨Hw, fun h => by cases h⟩
      iframe; iframe #
      simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    imodintro
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hres Hb Hvq HRr HB HX
  · imod wb_core γ P rt W C R true _ Rr hW hver hsafe $$ [Hcm Hcore HrtxB HlB HhkcB Hvr Hrb Hb HX Hupd]
      with ⟨Hres, Hb, HRr, HB⟩
    · iframe Hci
      isplitl [Hcm Hcore HrtxB HlB HhkcB]
      · iexists { rd with cln := false }
        iframe Hcore; iframe; iframe #
        ipureintro; exact ⟨Hw, fun h => by cases h⟩
      iframe; iframe #
      simp only [↓reduceIte]
      iexists _; iexact HX
    imodintro
    simp only [↓reduceIte]
    iframe

/-- After a write-back of `W` that does not change the readers' view (the write buffer only in
the hook's buckets): the new version's state, no window, the view (and the clients' share)
untouched. -/
theorem rtRes_wb_close_same (γ : BNames) (P : BParams) (rt : Loc) (W : WBuf) (C : Data)
    (R : RBuf) (Rr : IProp GF) (hW : idsOk P W.bks) (hver : uint.Z R.ver + 1 < 2 ^ 64)
    (hsame : vData P (C, writebackR W R) = vData P (C, R))
    (hsafe : safeRv P (C, writebackR W R)) (hkeep : rbClean P R → rbClean P (writebackR W R)) {nm : DBNames} :
    cacheInv (GF := GF) γ ∗ rtWb γ P rt C R nm ∗ ownRB (rbufOf (baseOf rt)) (writebackR W R) ∗
      ghostVar γ.rvs (1 : Qp).half ((C, R), false, nm) ∗ fkRd γ P (C, writebackR W R) ∗
      (rbrHalves γ P 1 (C, R) -∗ |={⊤}=> rbrHalves γ P 1 (C, writebackR W R) ∗ Rr) ⊢
    |={⊤}=> (rtRes γ P rt 1 ∗ ghostVar γ.rvs (1 : Qp).half ((C, writebackR W R), false, nm) ∗ Rr ∗
      (∃ rtx, rtPhB γ P rt rtx nm (C, writebackR W R))) := by
  iintro ⟨#Hci, Hwb, Hrb, Hb, #Hfk', Hupd⟩
  unfold rtWb rtRest
  icases Hwb with ⟨%rd, %cm, %H, %L, %Hw, Hcm, ⟨Hvr, Hcore⟩, HrtxB, HlB, HhkcB, #HiB⟩
  rw [← hsame] at *
  iapply wb_core γ P rt W C R false L Rr hW hver hsafe $$ [Hcm Hcore HrtxB HlB HhkcB Hvr Hrb Hb Hupd]
  iframe #; iframe
  isplitr
  · ipureintro; exact ⟨Hw, fun _ => hkeep⟩
  simp only [Bool.false_eq_true, ↓reduceIte]; itrivial

/-! ## The commit -/

/-- The commit begins: the shared transaction's fields and the read buffer out (for
`readTx.reset`), the interval ended (`wgOpen 1` deposited in its protocol) and the rollback
goroutine's resources (unless no interval was open: then the transaction is null and the
backend stopped). -/
theorem rtRes_cm_open (γ : BNames) (P : BParams) (rt : Loc) (C : Data) (R : RBuf) (win : Bool) (nm : DBNames) :
    rtRes (GF := GF) γ P rt 1 ∗ ghostVar γ.rvs (1 : Qp).half ((C, R), win, nm) ⊢
    |={⊤}=> ∃ (rtx : Loc) (cm : GoMap) (wg : Loc) (m : GoMap) (Pb : BksPhys),
      rtxOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} rtx ∗ rbktOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} cm ∗
      rwgOf (baseOf rt) ↦ wg ∗
      (rbAt (rbufOf (baseOf rt)) (DFrac.own (1 : Qp).half) m Pb R ∗ ⌜bksOk Pb R.bks⌝) ∗
      (rollbackRes0 γ rtx wg nm C ∨ (⌜rtx = Loc.null⌝ ∗ bStopped γ)) ∗
      rtCm γ P C R win nm ∗ ghostVar γ.rvs (1 : Qp).half ((C, R), win, nm) ∗ ghostVar γ.hkc (1 : Qp).half.half (hkData P C) := by
  unfold rtRes rtResAt rtRest rtCore clnPart
  iintro ⟨⟨%rd, %rv, %H, %L, %m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs, Hcur, ⟨Hcln, -, Hrbr, Hhkc⟩,
    Hhist, Hrtx, Hwg, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, Hb⟩
  icombine Hrvs Hb gives %Heq0
  have Heq := Heq0.2
  simp only [Prod.mk.injEq] at Heq
  obtain ⟨rfl, Hw, Hnm⟩ := Heq
  subst Hnm
  -- (I-B; D67 step 1c) `readTx.mu`'s physical halves only: the batch lock's are the hook's (`rtRes_cm_join`
  -- joins them after it)
  ihave Hown : (rbAt (rbufOf (baseOf rt)) (DFrac.own (1 : Qp).half) m Pb R ∗ ⌜bksOk Pb R.bks⌝) $$ [Hrb]
  · iframe Hrb; ipureintro; exact Hok
  iexists rd.rtx, cm, rd.wg, m, Pb
  iframe Hrtx Hcm Hwg Hown Hb
  -- (I-B; D67 step 1b) the readers' half of the committed hook keys, out for the commit's law
  iframe Hhkc
  -- the interval ends
  unfold rtCm
  unfold rtIntv
  rw [← Hw]
  cases hl : rd.live
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hiv with ⟨%Hnull, #Hst⟩
    imodintro
    isplitr
    · iright; iframe #; ipureintro; exact Hnull
    iexists rd, H, L
    iframe; iframe #
    ipureintro; obtain ⟨f1, f2, f3, f4, f5, -⟩ := Hf; exact ⟨rfl, f1, f2, f3, f4, f5⟩
  simp only [↓reduceIte]
  icases Hiv with ⟨Hlive, -, #Hwgi, Hwo, Htk⟩
  unfold wgInv
  icases Hwgi with ⟨%γwg, %db, #Hisw, #Hi, -, #Hdb⟩
  iinv Hi with Hbody Hclose
  all_goals try (exact fun _ _ => CoPset.mem_full)
  ihave Hbody := wgBody_later db γ rd.rtx (nm := rd.nm) C γwg rd.γw rd.γo rd.γt $$ Hdb Hbody
  imod Hbody
  iunfold wgBody at Hbody
  icases Hbody with (⟨%n, %outs, %pool, Hwgo, Hoa, Hpool, Htoks, Hrr, %Hn, Hwt⟩ | ⟨Hoa, Hwo', -⟩)
  · icases Hwt with (Hwt | Hwo')
    · imod Hclose $$ [Hwgo Hoa Hpool Htoks Hrr Hwo] with -
      · inext
        unfold wgBody
        ileft
        iexists n, outs, pool
        iframe
        isplitr
        · ipureintro; exact Hn.1
        ipureintro; exact Hn.2
      imodintro
      isplitr [Hrd Hview Hrvs Hcur Hcln Hrbr Hhist Hpo]
      · ileft
        unfold rollbackRes0
        iexists γwg, rd.γw, rd.γo, rd.γt, db
        iframe; iframe #
      iexists rd, H, L
      iframe; iframe #
      ipureintro; obtain ⟨f1, f2, f3, f4, f5, -⟩ := Hf; exact ⟨rfl, f1, f2, f3, f4, f5⟩
    · unfold wgOpen
      ihave %Hv := ghostVar_valid_2 rd.γw () 1 () 1 $$ Hwo Hwo'
      exfalso; have := Hv.1; simp only [Qp.le_iff, Qp.val_add, Qp.val_one] at this; grind
  · unfold wgOpen
    ihave %Hv := ghostVar_valid_2 rd.γw () 1 () 1 $$ Hwo Hwo'
    exfalso; have := Hv.1; simp only [Qp.le_iff, Qp.val_add, Qp.val_one] at this; grind

/-- (I-B; D67 step 1c, ledger 1df751cf45e) **The commit's physical merge**, after the pre-commit hook (Go:
`readTx.reset` follows `OnPreCommitUnsafe`): `readTx.mu`'s physical halves (`rtRes_cm_open`) and the batch lock's
(`rtPhB`, out of the hook's `batchLocked`) joined, for `readTx.reset`; the batch lock's quarter of the interval's
transaction to the rollback goroutine. -/
theorem rtRes_cm_join (γ : BNames) (P : BParams) (rt : Loc) (C : Data) (R : RBuf) (rtx rtxB : Loc) {nm : DBNames} (cm : GoMap)
    (wg : Loc) (m : GoMap) (Pb : BksPhys) :
    rtxOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} rtx ∗ rbktOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} cm ∗
      (rbAt (rbufOf (baseOf rt)) (DFrac.own (1 : Qp).half) m Pb R ∗ ⌜bksOk Pb R.bks⌝) ∗
      (rollbackRes0 (GF := GF) γ rtx wg nm C ∨ (⌜rtx = Loc.null⌝ ∗ bStopped γ)) ∗
      ghostVar γ.hkc (1 : Qp).half.half (hkData P C) ∗ rtPhB γ P rt rtxB nm (C, R) ⊢
    rtxOf (baseOf rt) ↦ rtx ∗ rbktOf (baseOf rt) ↦ cm ∗ ownRB (rbufOf (baseOf rt)) R ∗
      (rollbackRes γ rtx wg nm ∨ (⌜rtx = Loc.null⌝ ∗ bStopped γ)) ∗ hkcOwn γ (hkData P C) := by
  unfold rtPhB
  iintro ⟨Hrtx, Hcm, ⟨Hrb, %Hok⟩, Hrr, Hhkc, ⟨%m', %Pb', %cm', Hrb', Hcm', Hrtx', Hl, -, HhkcB, -⟩⟩
  icombine Hhkc HhkcB as Hhkc
  iunfold hkcOwn
  iframe Hhkc
  ihave Hown := rbAt_halves_ownRB _ m m' Pb Pb' R Hok $$ [$Hrb $Hrb']
  icases typedPointsto_half_combine _ cm' cm 1 $$ [$Hcm' $Hcm] with ⟨-, Hcm⟩
  icases typedPointsto_half_combine _ rtxB rtx 1 $$ [$Hrtx' $Hrtx] with ⟨%he, Hrtx⟩
  subst he
  iframe Hrtx Hcm Hown
  icases Hrr with (Hrr | Hst)
  · ileft
    unfold rollbackRes
    iexists C
    iframe
  · iright; iexact Hst

/-- A new interval for the bbolt read transaction `tx` over `D` (with a fresh buckets map and
`WaitGroup`), or none at a stop: its invariants and `readTx.mu`'s whole share. -/
theorem new_intv (γ : BNames) (P : BParams) (cm : GoMap) (D : Data) (tx wg : Loc) (idx : Nat)
    (stop cln : Bool) (nm : DBNames) :
    (if stop then iprop(⌜tx = Loc.null⌝ ∗ bStopped γ)
       else iprop(txLive tx nm 1 (bbolt.TxView.ro D) ∗ rdRest nm ∗ ∃ db, isDB db nm)) ∗
      cm ↦$ (∅ : GMap w64 Loc) ∗ wg ↦ (zero_val sync.WaitGroup) ∗
      ownTokAuthDfrac (GF := GF) γ.rdt DFrac.discard rdMax ⊢
    |={⊤}=> ∃ rd' : RdSt, ⌜rd'.rtx = tx ∧ rd'.wg = wg ∧ rd'.idx = idx ∧ rd'.win = false ∧ rd'.cln = cln ∧
      rd'.nm = nm⌝ ∗
      rtIntv γ P 1 rd' cm D ∗
      -- (I-B; D67 step 1c) the batch lock's quarter of the transaction and the interval's invariant
      (if stop then iprop(True) else iprop(txLive tx nm (1 : Qp).half.half (bbolt.TxView.ro D) ∗
        □ intvInv γ P tx nm cm D)) := by
  iintro ⟨Hn, Hcm, Hwg, #Hauth⟩
  cases stop
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hn with ⟨Hlive, Hrr, %db, #Hdb⟩
    imod sync.init_WaitGroup (bN.@"wg") wg $$ Hwg with ⟨%γwg, #Hisw, Hctr, Hwt⟩
    imod ghost_map_alloc_empty (K := Nat) (V := Qp) with ⟨%γo, Hoa⟩
    imod ghostVar_alloc () with ⟨%γw, Hwo⟩
    imod ghostVar_alloc () with ⟨%γt, Htk⟩
    imod ownToks_0 γ.rdt with H0
    ihave Hlive2 : txLive tx nm ((1 : Qp).half + (1 : Qp).half) (bbolt.TxView.ro D) $$ [Hlive]
    · rw [Qp.half_add_half]; iexact Hlive
    icases ((txLive_fractional tx nm (bbolt.TxView.ro D)).fractional (1 : Qp).half (1 : Qp).half).1 $$ Hlive2
      with ⟨Hl1, Hl2⟩
    -- (I-B; D67 step 1c) a quarter to the batch lock, a quarter to the `WaitGroup`'s pool
    ihave Hl2q : txLive tx nm ((1 : Qp).half.half + (1 : Qp).half.half) (bbolt.TxView.ro D) $$ [Hl2]
    · rw [Qp.half_add_half]; iexact Hl2
    icases ((txLive_fractional tx nm (bbolt.TxView.ro D)).fractional (1 : Qp).half.half (1 : Qp).half.half).1
      $$ Hl2q with ⟨Hl2, HlB⟩
    imod inv_alloc (bN.@"wgi") ⊤ (wgBody γ tx nm D γwg γw γo γt) $$ [Hctr Hoa Hl2 H0 Hrr Hwt] with #Hi
    · inext
      unfold wgBody
      ileft
      iexists W32 0, ∅, (1 : Qp).half.half
      rw [show sint.nat (W32 0) = 0 from rfl]
      iframe
      isplitr
      · ipureintro; rw [GMap.map_size_empty]; decide
      ipureintro
      rw [qsum_empty]; show (1 : Qp).val / 2 / 2 + 0 = 1 / 4; rw [Qp.val_one]; grind
    imod inv_alloc (bN.@"intv") ⊤ iprop(∃ (M : GMap w64 Loc) (qm : Rat), □ cmFacts γ P tx nm D M ∗
        ⌜0 ≤ qm ∧ qm ≤ 1⌝ ∗ mapPart cm qm M ∗ tokPart γ (1 - qm)) $$ [Hcm] with #Hiv1
    · inext
      iexists ∅, 1
      ihave #Hf := cmFacts_empty (GF := GF) γ P tx (nm := nm) D
      iframe #
      unfold mapPart tokPart
      rw [dif_pos (show (0 : Rat) < 1 by decide), dif_neg (show ¬ (0 : Rat) < 1 - 1 by grind)]
      isplitr
      · ipureintro; decide
      iframe
    imodintro
    iexists (⟨tx, wg, γw, γo, γt, idx, false, true, cln, nm⟩ : RdSt)
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ihave #HiI : intvInv γ P tx nm cm D $$ []
    · unfold intvInv; iframe #
    unfold rtIntv
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe; iframe #
    isplitl []
    · imodintro; unfold wgInv; iexists γwg, db; iframe #
    unfold wgOpen; iframe
  · simp only [↓reduceIte]
    icases Hn with ⟨%Hnull, #Hst⟩
    imodintro
    iexists (⟨tx, wg, γ.rd, γ.rd, γ.rd, idx, false, false, cln, nm⟩ : RdSt)
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold rtIntv
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe #
    first
      | (ipureintro; exact Hnull)
      | (ipureintro; exact ⟨Hnull, trivial⟩)
      | (isplitr
         · ipureintro; exact Hnull
         itrivial)

/-- (I-B; D67 step 1c) The batch lock's physical half of a new interval (none at a stop). -/
theorem rtPhB_new (γ : BNames) (P : BParams) (rt : Loc) (stop : Bool) (tx : Loc) (cm : GoMap) (C' : Data)
    (R' : RBuf) (m : GoMap) (Pb : BksPhys) (hok : bksOk Pb R'.bks) (hwf : R'.Wf) (hids : idsOk P R'.bks)
    (hhk : hkRdV P (C', R')) {nm : DBNames} :
    ghostVar γ.hkc (1 : Qp).half.half (hkData P C') ∗ rbAt (GF := GF) (rbufOf (baseOf rt)) (DFrac.own (1 : Qp).half) m Pb R' ∗
      rbktOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} cm ∗ rtxOf (baseOf rt) ↦{DFrac.own (1 : Qp).half} tx ∗
      (if stop then iprop(True) else iprop(txLive tx nm (1 : Qp).half.half (bbolt.TxView.ro C') ∗
        □ intvInv γ P tx nm cm C')) ⊢
    if stop then iprop(True) else iprop(∃ rtx, rtPhB γ P rt rtx nm (C', R')) := by
  cases stop
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨HhkcB, Hrb, Hcm, Htx, Hl, #Hi⟩
    iexists tx
    unfold rtPhB
    iexists m, Pb, cm
    iframe; iframe #
    ipureintro; exact ⟨hok, hwf, hids, hhk⟩
  · simp only [↓reduceIte]
    iintro -
    itrivial

/-- The commit ends: the reset fields and read buffer back, the new bbolt read transaction
`tx` over the new committed data `C'` (a new interval: its `WaitGroup`, buckets map and
invariants), or, at a stop, none and `bStopped`; the state `(ver, i + 1)` recorded, the view
updated (the batch lock's quarter; in a window, the clients' whole share, back from
`cacheInv`). Out of a window, the logical view `Lb` is kept, the new physical view thin of the old
(so of it); in a window, the view moves to `L'`, the new physical view thin of it (question 2,
2026-10-29, R11-1). -/
theorem rtRes_cm_close (γ : BNames) (P : BParams) (rt : Loc) (C C' : Data) (R : RBuf)
    (win stop : Bool) (tx : Loc) (cm : GoMap) (wg : Loc) (Lb L' : VData) (Rr : IProp GF) (nm nm' : DBNames)
    (Rx : RBuf := R) (hRx : Rx = R ∨ Rx = R.reset := by exact Or.inl rfl) :
    cacheInv (GF := GF) γ ∗ rtCm γ P C R win nm ∗ ghostVar γ.rvs (1 : Qp).half ((C, R), win, nm) ∗
      viewQ γ (1 : Qp).half.half (vData P (C, R)) Lb ∗
      rtxOf (baseOf rt) ↦ tx ∗ rbktOf (baseOf rt) ↦ cm ∗ cm ↦$ (∅ : GMap w64 Loc) ∗
      rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
      ownRB (rbufOf (baseOf rt)) Rx.reset ∗
      (if stop then iprop(⌜tx = Loc.null⌝ ∗ bStopped γ)
       else iprop(txLive tx nm' 1 (bbolt.TxView.ro C') ∗ rdRest nm' ∗ ∃ db, isDB db nm')) ∗ fkRd γ P (C', Rx.reset) ∗
      (if win then thinV γ (vData P (C', Rx.reset)) L'
       else thinV γ (vData P (C', Rx.reset)) (vData P (C, R))) ∗
      (rbrHalves γ P 1 (C, R) -∗ |={⊤}=> rbrHalves γ P 1 (C', Rx.reset) ∗ Rr) ∗ hkcOwn γ (hkData P C') ⊢
    |={⊤}=> (rtRes γ P rt 1 ∗ ghostVar γ.rvs (1 : Qp).half ((C', Rx.reset), false, nm') ∗ Rr ∗
      viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) (if win then L' else Lb) ∗
      (if win then bView γ 1 L' else iprop(True)) ∗
      (if stop then iprop(True) else iprop(∃ rtx, rtPhB γ P rt rtx nm' (C', Rx.reset)))) := by
  have hRxv : Rx.reset.ver = R.ver := by rcases hRx with rfl | rfl <;> rfl
  iintro ⟨#Hci, Hcm, Hb, Hvq, Htx, Hcmf, Hcm0, Hwgf, Hwg0, Hrb, Hn, #Hfk', #Hpre, Hupd, Hhkc⟩
  iunfold hkcOwn at Hhkc
  unfold rtCm
  icases Hcm with ⟨%rd, %H, %L, Hrd, Hvr, Hrvs, Hcur, Hcln, Hrbr, Hhist, %Hf, #Hha, #Hcv, Hpo, #Hauth⟩
  -- (A1) the tracked buckets' readers' contents, by the caller's update
  imod Hupd $$ Hrbr with ⟨Hrbr, HRr⟩
  iunfold viewQ at Hvr
  icases Hvr with ⟨Hvr, #Hth⟩
  iunfold viewQ at Hvq
  icases Hvq with ⟨Hvq, -⟩
  icombine Hvr Hvq gives %HL
  -- the batch lock's quarter and the readers' are at the same logical view
  have hL : Lb = L := HL.2.symm
  subst hL
  obtain ⟨Hw, hRwf, hids, hHl, hHall, hwin0⟩ := Hf
  -- the new interval
  imod new_intv γ P cm C' tx wg (rd.idx + 1) stop rd.cln nm' $$ [Hn Hcm0 Hwg0] with ⟨%rd', %Hrd', Hiv, HlB⟩
  · iframe; iframe #
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := Hrd'
  -- `γ.rvs`, the layout, the history
  imod ghostVar_update_halves ((C', Rx.reset), false, nm') γ.rvs _ _ $$ Hrvs Hb with ⟨Hrvs, Hb⟩
  imod ghostVar_update rd' γ.rd rd $$ Hrd with Hrd
  have hfresh := fresh_next_idx H R.ver rd.idx (fun k x h => hHall k x h)
  imod ghost_map_insert_persist (R.ver, rd.idx + 1) (C', Rx.reset) hfresh $$ Hhist
    with ⟨Hhist, #Hnew⟩
  -- the cache's marks
  unfold cacheInv
  iinv Hci with ⟨%Cs, %k, %w0, >Hca, >#Hels, >Hcurinv, >Hcvw, >%Hcs, Hwin⟩ Hclose
  icombine Hcur Hcurinv gives %Hck
  have Hk := Hck.2
  simp only [Prod.mk.injEq] at Hk
  obtain ⟨rfl, rfl⟩ := Hk
  imod ghostVar_update_halves ((R.ver, rd.idx + 1), false) γ.cur _ _ $$ Hcur Hcurinv
    with ⟨Hcur, Hcurinv⟩
  have hcfresh := fresh_next_idx Cs R.ver rd.idx (fun k b h => Hcs.1 k b h)
  have h1 : ∀ k' b, Cs.lookup k' = some b → keyLe k' (R.ver, rd.idx + 1) :=
    fun k' b h => keyLe_next_idx (Hcs.1 k' b h)
  have h2 : Cs.lookup (R.ver, rd.idx + 1) ≠ some false := by rw [hcfresh]; simp
  have hR'wf : Rx.reset.Wf := RBuf.reset_wf (by rcases hRx with rfl | rfl <;> first | exact hRwf | exact RBuf.reset_wf hRwf)
  have hR'ids : idsOk P Rx.reset.bks := idsOk_reset (by rcases hRx with rfl | rfl <;> first | exact hids | exact idsOk_reset hids)
  have hH' : ∀ k rv', (H.insert (R.ver, rd.idx + 1) (C', Rx.reset)).lookup k = some rv' →
      keyLe k (R.ver, rd.idx + 1) := by
    intro k rv' hk
    by_cases hkk : (R.ver, rd.idx + 1) = k
    · subst hkk; exact keyLe_refl _
    · rw [GMap.lookup_insert_ne _ _ hkk] at hk; exact keyLe_next_idx (hHall k rv' hk)
  icases ownRB_rbAt _ _ $$ Hrb with ⟨%m, %Pb, Hrb, %Hok⟩
  -- (I-B; D67 step 1c) the batch lock's physical half of the new interval split off
  icases (rbAt_half_split _ m Pb Rx.reset).1 $$ Hrb with ⟨Hrb, HrbB⟩
  icases (typedPointsto_half_split _ cm 1).1 $$ Hcmf with ⟨Hcmf, HcmB⟩
  icases (typedPointsto_half_split _ tx 1).1 $$ Htx with ⟨Htx, HtxB⟩
  ihave ⟨Hhkc, HhkcB⟩ : ghostVar γ.hkc (1 : Qp).half.half (hkData P C') ∗
      ghostVar γ.hkc (1 : Qp).half.half (hkData P C') $$ [Hhkc]
  · iapply ghostVar_split γ.hkc _ (1 : Qp).half.half (1 : Qp).half.half
    rw [Qp.half_add_half]; iexact Hhkc
  ihave %Hhk := fkRd_hkRdV γ P (C', Rx.reset) $$ Hfk'
  ihave HB := rtPhB_new γ P rt stop tx cm C' Rx.reset m Pb Hok hR'wf hR'ids Hhk (nm := nm') $$ [$HhkcB $HrbB $HcmB $HtxB $HlB]
  cases win
  · -- not in a window: the logical view kept, the new physical view thin of the old (so of it);
    -- the marks at this version still read right
    simp only [Bool.false_eq_true, ↓reduceIte]
    ihave #HthN : thinV (GF := GF) γ (vData P (C', Rx.reset)) Lb $$ []
    · iapply thinV_trans γ (vData P (C', Rx.reset)) (vData P (C, R)) Lb $$ [$Hpre $Hth]
    ihave #Hcv' : cacheValid γ P (C', Rx.reset) (rd.idx + 1) Lb $$ []
    · unfold cacheValid
      rw [show (C', Rx.reset).2.ver = R.ver from hRxv]
      iintro !> %i %rv' %hi #Hh #Hc
      by_cases hii : i = rd.idx + 1
      · subst hii
        unfold histAt
        ihave %Hag := ghostMapElem_agree (R.ver, rd.idx + 1) γ.hist _ _ _ _ $$ Hnew Hh
        subst Hag
        iexact HthN
      · ihave #Hold := Hcv $$ %i %rv' %(by omega) Hh Hc
        iapply thinV_rebase γ P C C' rv'.2 Rx Lb $$ [$Hold $HthN]
    imod Hclose $$ [Hca Hcurinv Hcvw] with -
    · inext
      iexists Cs, (R.ver, rd.idx + 1), false
      iframe; iframe #
      isplitr
      · ipureintro; first | exact ⟨h1, fun _ => h2⟩ | exact ⟨⟨h1, fun _ => h2⟩, trivial⟩
      ileft; ipureintro; trivial
    imodintro
    ihave HvqQ : viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) Lb $$ [Hvq]
    · iunfold viewQ; iframe Hvq; iexact HthN
    iframe Hb HvqQ HRr HB
    unfold rtRes rtResAt rtRest rtCore clnPart
    iexists rd', (C', Rx.reset), H.insert (R.ver, rd.idx + 1) (C', Rx.reset), Lb, m, Pb, cm
    rw [hr1, hr2, hr3, hr4, hr5, hr6, show Rx.reset.ver = R.ver from hRxv]
    unfold viewQ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe; iframe #
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact fun _ => rbClean_reset P Rx
    isplitr
    · ipureintro
      exact ⟨hR'wf, hR'ids, GMap.lookup_insert _ _ _, hH', (fun h => by cases h), safeRv_reset P C' Rx⟩
    unfold histAt; iexact Hnew
  · -- a window: the clients' share back from the cache's invariant, the view updated
    icases Hwin with (>%Hbad | ⟨%vd, >Hbv⟩)
    · cases Hbad
    unfold bView bViewC
    icases Hbv with ⟨%c, Hvc, Hcw, Hcl⟩
    ihave #Hpo' : poisonAt γ R.ver rd.idx $$ [Hpo]
    · simp only [↓reduceIte]; iexact Hpo
    simp only [↓reduceIte]
    ihave #Hcv' : cacheValid γ P (C', Rx.reset) (rd.idx + 1) L' $$ []
    · unfold cacheValid
      rw [show (C', Rx.reset).2.ver = R.ver from hRxv]
      iintro !> %i %rv' %hi #Hh #Hc
      by_cases hii : i = rd.idx + 1
      · subst hii
        unfold histAt
        ihave %Hag := ghostMapElem_agree (R.ver, rd.idx + 1) γ.hist _ _ _ _ $$ Hnew Hh
        subst Hag
        iexact Hpre
      · have hi0 : i = rd.idx := by have := hwin0 rfl; omega
        subst hi0
        unfold poisonAt cachedAt
        ihave %Hbad := ghostMapElem_agree (R.ver, rd.idx) γ.cached _ _ _ _ $$ Hpo' Hc
        cases Hbad
    imod view_upd3 γ _ _ _ L' $$ [Hvr Hvq Hvc] with ⟨Hvr, Hvq, Hvc⟩
    · iframe
    ihave Hvr : viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) L' $$ [Hvr]
    · iunfold viewQ; iframe Hvr; iexact Hpre
    ihave Hvq : viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) L' $$ [Hvq]
    · iunfold viewQ; iframe Hvq; iexact Hpre
    imod Hclose $$ [Hca Hcurinv Hcvw] with -
    · inext
      iexists Cs, (R.ver, rd.idx + 1), false
      iframe; iframe #
      isplitr
      · ipureintro; first | exact ⟨h1, fun _ => h2⟩ | exact ⟨⟨h1, fun _ => h2⟩, trivial⟩
      ileft; ipureintro; trivial
    imodintro
    iframe Hb Hvq HRr HB
    isplitr [Hvc Hcw Hcl]
    · unfold rtRes rtResAt rtRest rtCore clnPart
      iexists rd', (C', Rx.reset), H.insert (R.ver, rd.idx + 1) (C', Rx.reset), L', m,
        Pb, cm
      rw [hr1, hr2, hr3, hr4, hr5, hr6, show Rx.reset.ver = R.ver from hRxv]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe; iframe #
      isplitr
      · ipureintro; exact Hok
      isplitr
      · ipureintro; exact fun _ => rbClean_reset P Rx
      isplitr
      · ipureintro
        exact ⟨hR'wf, hR'ids, GMap.lookup_insert _ _ _, hH', (fun h => by cases h), safeRv_reset P C' Rx⟩
      unfold histAt; iexact Hnew
    iframe

/-! ## (W-real) The view moved at a window's commit point -/

/-- (W-real, 2026-12-05, d6 §13.3) **`readTx.mu`'s resource during a window's commit, once the commit
point moved the view** (`rtCm_win_move`): `rtCm`'s ghost state in a window, but the readers' quarter
(handed out, at the session's logical view) and the cache's current state, already the next one
`(ver, idx + 1)` out of a window, the clients' share taken out of `cacheInv` (the caller's wand used it). -/
def rtCmV (γ : BNames) (P : BParams) (C : Data) (R : RBuf) (nm : DBNames) : IProp GF :=
  iprop(∃ (rd : RdSt) (H : GMap (w64 × Nat) RView),
    ghostVar γ.rd 1 rd ∗ ghostVar γ.rvs (1 : Qp).half ((C, R), true, nm) ∗
    ghostVar γ.cur (1 : Qp).half ((R.ver, rd.idx + 1), false) ∗ ghostVar γ.cln (1 : Qp).half rd.cln ∗
    rbrHalves γ P 1 (C, R) ∗ ghostMapAuth γ.hist 1 H ∗
    ⌜rd.win = true ∧ R.Wf ∧ idsOk P R.bks ∧ H.lookup (R.ver, rd.idx) = some (C, R) ∧
      (∀ k rv', H.lookup k = some rv' → keyLe k (R.ver, rd.idx)) ∧ rd.idx = 0⌝ ∗
    histAt γ R.ver rd.idx (C, R) ∗ poisonAt γ R.ver rd.idx ∗
    ownTokAuthDfrac γ.rdt DFrac.discard rdMax)

/-- (W-real) **A window's commit point moves the view for real**: the clients' share taken out of
`cacheInv` (the window open: `rtCm`'s half of the current key says so), the view's three fractions moved
to the session's logical view `L'` (`view_upd3`), the caller's wand applied for `W ∗ Qw`; the cache's
current state advanced to the next one, out of a window (fresh, so not poisoned), and `cacheInv` closed
on its no-window side. -/
theorem rtCm_win_move (γ : BNames) (P : BParams) (C : Data) (R : RBuf) (Lb L' : VData)
    (W Qw : IProp GF) (nm : DBNames) :
    iprop(cacheInv (GF := GF) γ ∗ rtCm γ P C R true nm ∗ ghostVar γ.view (1 : Qp).half.half Lb ∗
      (bView γ 1 L' -∗ W ∗ Qw)) ⊢
    |={⊤}=> iprop(W ∗ Qw ∗ rtCmV γ P C R nm ∗ ghostVar γ.view (1 : Qp).half.half L' ∗
      ghostVar γ.view (1 : Qp).half.half L') := by
  iintro ⟨#Hci, Hcm, Hvq, HQw⟩
  unfold rtCm
  icases Hcm with ⟨%rd, %H, %L, Hrd, Hvr, Hrvs, Hcur, Hcln, Hrbr, Hhist, %Hf, #Hha, #Hcv, Hpo, #Hauth⟩
  iunfold viewQ at Hvr
  icases Hvr with ⟨Hvr, -⟩
  ihave #Hpo' : poisonAt γ R.ver rd.idx $$ [Hpo]
  · simp only [↓reduceIte]; iexact Hpo
  unfold cacheInv
  iinv Hci with ⟨%Cs, %k, %w0, >Hca, >#Hels, >Hcurinv, >Hcvw, >%Hcs, Hwin⟩ Hclose
  icombine Hcur Hcurinv gives %Hck
  have Hk := Hck.2
  simp only [Prod.mk.injEq] at Hk
  obtain ⟨rfl, rfl⟩ := Hk
  icases Hwin with (>%Hbad | ⟨%vd, >Hbv⟩)
  · cases Hbad
  unfold bView bViewC
  icases Hbv with ⟨%c, Hvc, Hcw, Hcl⟩
  imod view_upd3 γ _ _ _ L' $$ [Hvr Hvq Hvc] with ⟨Hvr, Hvq, Hvc⟩
  · iframe
  ihave HWQ := HQw $$ [Hvc Hcw Hcl]
  · iexists c; iframe
  imod ghostVar_update_halves ((R.ver, rd.idx + 1), false) γ.cur _ _ $$ Hcur Hcurinv
    with ⟨Hcur, Hcurinv⟩
  have hcfresh := fresh_next_idx Cs R.ver rd.idx (fun k b h => Hcs.1 k b h)
  have h1 : ∀ k' b, Cs.lookup k' = some b → keyLe k' (R.ver, rd.idx + 1) :=
    fun k' b h => keyLe_next_idx (Hcs.1 k' b h)
  have h2 : Cs.lookup (R.ver, rd.idx + 1) ≠ some false := by rw [hcfresh]; simp
  imod Hclose $$ [Hca Hcurinv Hcvw] with -
  · inext
    iexists Cs, (R.ver, rd.idx + 1), false
    iframe; iframe #
    isplitr
    · ipureintro; first | exact ⟨h1, fun _ => h2⟩ | exact ⟨⟨h1, fun _ => h2⟩, trivial⟩
    ileft; ipureintro; trivial
  imodintro
  icases HWQ with ⟨HW, HQ⟩
  iframe HW HQ Hvr Hvq
  unfold rtCmV
  iexists rd, H
  iframe Hrd Hrvs Hcur Hcln Hrbr Hhist
  iframe Hha Hpo' Hauth
  ipureintro
  exact ⟨Hf.1, Hf.2.1, Hf.2.2.1, Hf.2.2.2.1, Hf.2.2.2.2.1, Hf.2.2.2.2.2 rfl⟩

/-- (W-real) The commit ends after a window's commit point (`rtRes_cm_close`'s window case, the view
already at `L'` and the cache's current state already the next one): the reset fields and read buffer
back, the new interval, the state `(ver, i + 1)` recorded; the batch lock's quarter at `L'`, the new
physical view thin of it. -/
theorem rtRes_cm_closeV (γ : BNames) (P : BParams) (rt : Loc) (C C' : Data) (R : RBuf)
    (stop : Bool) (tx : Loc) (cm : GoMap) (wg : Loc) (L' : VData) (Rr : IProp GF) (nm nm' : DBNames)
    (Rx : RBuf := R) (hRx : Rx = R ∨ Rx = R.reset := by exact Or.inl rfl) :
    iprop(rtCmV (GF := GF) γ P C R nm ∗ ghostVar γ.view (1 : Qp).half.half L' ∗
      ghostVar γ.rvs (1 : Qp).half ((C, R), true, nm) ∗ ghostVar γ.view (1 : Qp).half.half L' ∗
      rtxOf (baseOf rt) ↦ tx ∗ rbktOf (baseOf rt) ↦ cm ∗ cm ↦$ (∅ : GMap w64 Loc) ∗
      rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
      ownRB (rbufOf (baseOf rt)) Rx.reset ∗
      (if stop then iprop(⌜tx = Loc.null⌝ ∗ bStopped γ)
       else iprop(txLive tx nm' 1 (bbolt.TxView.ro C') ∗ rdRest nm' ∗ ∃ db, isDB db nm')) ∗ fkRd γ P (C', Rx.reset) ∗
      thinV γ (vData P (C', Rx.reset)) L' ∗
      (rbrHalves γ P 1 (C, R) -∗ |={⊤}=> rbrHalves γ P 1 (C', Rx.reset) ∗ Rr) ∗ hkcOwn γ (hkData P C')) ⊢
    |={⊤}=> iprop(rtRes γ P rt 1 ∗ ghostVar γ.rvs (1 : Qp).half ((C', Rx.reset), false, nm') ∗ Rr ∗
      viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) L' ∗
      (if stop then iprop(True) else iprop(∃ rtx, rtPhB γ P rt rtx nm' (C', Rx.reset)))) := by
  have hRxv : Rx.reset.ver = R.ver := by rcases hRx with rfl | rfl <;> rfl
  iintro ⟨Hcm, Hvr, Hb, Hvq, Htx, Hcmf, Hcm0, Hwgf, Hwg0, Hrb, Hn, #Hfk', #Hpre, Hupd, Hhkc⟩
  iunfold hkcOwn at Hhkc
  unfold rtCmV
  icases Hcm with ⟨%rd, %H, Hrd, Hrvs, Hcur, Hcln, Hrbr, Hhist, %Hf, #Hha, #Hpo, #Hauth⟩
  imod Hupd $$ Hrbr with ⟨Hrbr, HRr⟩
  obtain ⟨Hw, hRwf, hids, hHl, hHall, hidx0⟩ := Hf
  imod new_intv γ P cm C' tx wg (rd.idx + 1) stop rd.cln nm' $$ [Hn Hcm0 Hwg0] with ⟨%rd', %Hrd', Hiv, HlB⟩
  · iframe; iframe #
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := Hrd'
  imod ghostVar_update_halves ((C', Rx.reset), false, nm') γ.rvs _ _ $$ Hrvs Hb with ⟨Hrvs, Hb⟩
  imod ghostVar_update rd' γ.rd rd $$ Hrd with Hrd
  have hfresh := fresh_next_idx H R.ver rd.idx (fun k x h => hHall k x h)
  imod ghost_map_insert_persist (R.ver, rd.idx + 1) (C', Rx.reset) hfresh $$ Hhist
    with ⟨Hhist, #Hnew⟩
  have hR'wf : Rx.reset.Wf := RBuf.reset_wf (by rcases hRx with rfl | rfl <;> first | exact hRwf | exact RBuf.reset_wf hRwf)
  have hR'ids : idsOk P Rx.reset.bks := idsOk_reset (by rcases hRx with rfl | rfl <;> first | exact hids | exact idsOk_reset hids)
  have hH' : ∀ k rv', (H.insert (R.ver, rd.idx + 1) (C', Rx.reset)).lookup k = some rv' →
      keyLe k (R.ver, rd.idx + 1) := by
    intro k rv' hk
    by_cases hkk : (R.ver, rd.idx + 1) = k
    · subst hkk; exact keyLe_refl _
    · rw [GMap.lookup_insert_ne _ _ hkk] at hk; exact keyLe_next_idx (hHall k rv' hk)
  icases ownRB_rbAt _ _ $$ Hrb with ⟨%m, %Pb, Hrb, %Hok⟩
  -- (I-B; D67 step 1c) the batch lock's physical half of the new interval split off
  icases (rbAt_half_split _ m Pb Rx.reset).1 $$ Hrb with ⟨Hrb, HrbB⟩
  icases (typedPointsto_half_split _ cm 1).1 $$ Hcmf with ⟨Hcmf, HcmB⟩
  icases (typedPointsto_half_split _ tx 1).1 $$ Htx with ⟨Htx, HtxB⟩
  ihave ⟨Hhkc, HhkcB⟩ : ghostVar γ.hkc (1 : Qp).half.half (hkData P C') ∗
      ghostVar γ.hkc (1 : Qp).half.half (hkData P C') $$ [Hhkc]
  · iapply ghostVar_split γ.hkc _ (1 : Qp).half.half (1 : Qp).half.half
    rw [Qp.half_add_half]; iexact Hhkc
  ihave %Hhk := fkRd_hkRdV γ P (C', Rx.reset) $$ Hfk'
  ihave HB := rtPhB_new γ P rt stop tx cm C' Rx.reset m Pb Hok hR'wf hR'ids Hhk (nm := nm') $$ [$HhkcB $HrbB $HcmB $HtxB $HlB]
  ihave #Hcv' : cacheValid γ P (C', Rx.reset) (rd.idx + 1) L' $$ []
  · unfold cacheValid
    rw [show (C', Rx.reset).2.ver = R.ver from hRxv]
    iintro !> %i %rv' %hi #Hh #Hc
    by_cases hii : i = rd.idx + 1
    · subst hii
      unfold histAt
      ihave %Hag := ghostMapElem_agree (R.ver, rd.idx + 1) γ.hist _ _ _ _ $$ Hnew Hh
      subst Hag
      iexact Hpre
    · have hi0 : i = rd.idx := by omega
      subst hi0
      unfold poisonAt cachedAt
      ihave %Hbad := ghostMapElem_agree (R.ver, rd.idx) γ.cached _ _ _ _ $$ Hpo Hc
      cases Hbad
  ihave Hvr : viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) L' $$ [Hvr]
  · iunfold viewQ; iframe Hvr; iexact Hpre
  ihave Hvq : viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) L' $$ [Hvq]
  · iunfold viewQ; iframe Hvq; iexact Hpre
  imodintro
  iframe Hb Hvq HRr HB
  unfold rtRes rtResAt rtRest rtCore clnPart
  iexists rd', (C', Rx.reset), H.insert (R.ver, rd.idx + 1) (C', Rx.reset), L', m, Pb, cm
  rw [hr1, hr2, hr3, hr4, hr5, hr6, show Rx.reset.ver = R.ver from hRxv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iframe; iframe #
  isplitr
  · ipureintro; exact Hok
  isplitr
  · ipureintro; exact fun _ => rbClean_reset P Rx
  isplitr
  · ipureintro
    exact ⟨hR'wf, hR'ids, GMap.lookup_insert _ _ _, hH', (fun h => by cases h), safeRv_reset P C' Rx⟩
  unfold histAt; iexact Hnew

/-- (W-real) `rtCm`'s readers' quarter out (at the batch lock's logical view, by agreement), and back. -/
theorem rtCm_viewOut (γ : BNames) (P : BParams) (C : Data) (R : RBuf) (win : Bool) (Lb : VData) (nm : DBNames) :
    iprop(rtCm (GF := GF) γ P C R win nm ∗ ghostVar γ.view (1 : Qp).half.half Lb) ⊢
    iprop(ghostVar γ.view (1 : Qp).half.half Lb ∗ ghostVar γ.view (1 : Qp).half.half Lb ∗
      (ghostVar γ.view (1 : Qp).half.half Lb -∗ rtCm γ P C R win nm)) := by
  unfold rtCm viewQ
  iintro ⟨⟨%rd, %H, %L, Hrd, ⟨Hvr, #Hth⟩, Hr⟩, Hv⟩
  icombine Hvr Hv gives %HL
  have hL : L = Lb := HL.2
  subst hL
  iframe Hvr Hv
  iintro Hvr
  iexists rd, H, L
  iframe Hrd Hvr Hth
  iexact Hr

/-- (W-real) What a commit keeps of `readTx.mu`'s resource across the commit point: in a window `rtCmV`
(the view moved), else `rtCm` but its readers' quarter at the logical view `Lx`. -/
def rtCmX (γ : BNames) (P : BParams) (C : Data) (R : RBuf) (win : Bool) (Lx : VData) (nm : DBNames) : IProp GF :=
  if win then rtCmV γ P C R nm else iprop(ghostVar γ.view (1 : Qp).half.half Lx -∗ rtCm γ P C R false nm)

/-- (W-real) **A commit's view at its commit point**: in a window the real move (`rtCm_win_move`), the
caller's wand applied; out of one, `W` itself and the readers' quarter out (`rtCm_viewOut`). Both
quarters come out at the logical view the commit leaves (`L'` in a window, else `Lb`), the readers' one
to pin the batch lock's back after the commit; the batch lock's quarter's thinness kept. -/
theorem rtCm_prep (γ : BNames) (P : BParams) (C : Data) (R : RBuf) (win : Bool) (Lb L' : VData)
    (W Qw : IProp GF) (nm : DBNames) :
    iprop(cacheInv (GF := GF) γ ∗ rtCm γ P C R win nm ∗ viewQ γ (1 : Qp).half.half (vData P (C, R)) Lb ∗
      (if win then iprop(bView γ 1 L' -∗ W ∗ Qw) else W)) ⊢
    |={⊤}=> iprop(W ∗ (if win then Qw else emp) ∗ rtCmX γ P C R win (if win then L' else Lb) nm ∗
      ghostVar γ.view (1 : Qp).half.half (if win then L' else Lb) ∗
      ghostVar γ.view (1 : Qp).half.half (if win then L' else Lb) ∗ thinV γ (vData P (C, R)) Lb) := by
  iintro ⟨#Hci, Hcm, Hvq, HWc⟩
  iunfold viewQ at Hvq
  icases Hvq with ⟨Hvq, #Hth⟩
  cases win
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases rtCm_viewOut γ P C R false Lb nm $$ [$Hcm $Hvq] with ⟨Hvr, Hvq, Hback⟩
    imodintro
    unfold rtCmX
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe HWc Hvr Hvq Hback Hth
  · simp only [↓reduceIte]
    imod rtCm_win_move γ P C R Lb L' W Qw nm $$ [$Hci $Hcm $Hvq $HWc] with ⟨HW, HQ, HV, Hvr, Hvq⟩
    imodintro
    unfold rtCmX
    simp only [↓reduceIte]
    iframe HW HQ HV Hvr Hvq Hth

/-- (W-real) **The commit ends**, in or out of a window (`rtRes_cm_closeV`, `rtRes_cm_close`): the view
already where the commit point left it. -/
theorem rtRes_cm_closeX (γ : BNames) (P : BParams) (rt : Loc) (C C' : Data) (R : RBuf)
    (win stop : Bool) (tx : Loc) (cm : GoMap) (wg : Loc) (Lb L' : VData) (Rr : IProp GF) (nm nm' : DBNames)
    (Rx : RBuf := R) (hRx : Rx = R ∨ Rx = R.reset := by exact Or.inl rfl) :
    iprop(cacheInv (GF := GF) γ ∗ rtCmX γ P C R win (if win then L' else Lb) nm ∗
      ghostVar γ.view (1 : Qp).half.half (if win then L' else Lb) ∗
      ghostVar γ.rvs (1 : Qp).half ((C, R), win, nm) ∗
      ghostVar γ.view (1 : Qp).half.half (if win then L' else Lb) ∗ thinV γ (vData P (C, R)) Lb ∗
      rtxOf (baseOf rt) ↦ tx ∗ rbktOf (baseOf rt) ↦ cm ∗ cm ↦$ (∅ : GMap w64 Loc) ∗
      rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
      ownRB (rbufOf (baseOf rt)) Rx.reset ∗
      (if stop then iprop(⌜tx = Loc.null⌝ ∗ bStopped γ)
       else iprop(txLive tx nm' 1 (bbolt.TxView.ro C') ∗ rdRest nm' ∗ ∃ db, isDB db nm')) ∗ fkRd γ P (C', Rx.reset) ∗
      (if win then thinV γ (vData P (C', Rx.reset)) L'
       else thinV γ (vData P (C', Rx.reset)) (vData P (C, R))) ∗
      (rbrHalves γ P 1 (C, R) -∗ |={⊤}=> rbrHalves γ P 1 (C', Rx.reset) ∗ Rr) ∗ hkcOwn γ (hkData P C')) ⊢
    |={⊤}=> iprop(rtRes γ P rt 1 ∗ ghostVar γ.rvs (1 : Qp).half ((C', Rx.reset), false, nm') ∗ Rr ∗
      viewQ γ (1 : Qp).half.half (vData P (C', Rx.reset)) (if win then L' else Lb) ∗
      (if stop then iprop(True) else iprop(∃ rtx, rtPhB γ P rt rtx nm' (C', Rx.reset)))) := by
  iintro ⟨#Hci, HX, Hvr, Hb, Hvq, #Hth, Htx, Hcmf, Hcm0, Hwgf, Hwg0, Hrb, Hn, #Hfk', #Hpre, Hupd, Hhkc⟩
  cases win
  · have h := rtRes_cm_close (GF := GF) γ P rt C C' R false stop tx cm wg Lb L' Rr nm nm' Rx hRx
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    unfold rtCmX
    simp only [Bool.false_eq_true, ↓reduceIte]
    ihave Hcm := HX $$ Hvr
    ihave Hvq : viewQ γ (1 : Qp).half.half (vData P (C, R)) Lb $$ [Hvq]
    · iunfold viewQ; iframe Hvq; iexact Hth
    imod h $$ [$Hci $Hcm $Hb $Hvq $Htx $Hcmf $Hcm0 $Hwgf $Hwg0 $Hrb $Hn $Hfk' $Hpre $Hupd $Hhkc]
      with ⟨Hrr, Hb, HRr, Hvq, -, HB⟩
    imodintro
    iframe Hrr Hb HRr Hvq HB
  · simp only [↓reduceIte]
    unfold rtCmX
    simp only [↓reduceIte]
    iapply rtRes_cm_closeV γ P rt C C' R stop tx cm wg L' Rr nm nm' Rx hRx
    iframe HX Hvr Hb Hvq Htx Hcmf Hcm0 Hwgf Hwg0 Hrb Hn Hfk' Hpre Hupd Hhkc

/-- The rollback goroutine's `wg.Wait()`: once every reader of the ended interval is done, the
whole bbolt read transaction (for `Rollback`), with the rest of its thread token (`rdRest`, B10). -/
theorem wp_rollback_Wait (γ : BNames) (rtx wg : Loc) {nm : DBNames} :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ rollbackRes γ rtx wg nm }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Wait")) (Val #()))
    {{ RET #(); ∃ D : Data, txLive rtx nm 1 (bbolt.TxView.ro D) ∗ rdRest nm }} := by
  iintro %Φ ⟨#Hsync, Hr⟩ HΦ
  unfold rollbackRes rollbackRes0
  icases Hr with ⟨%D, ⟨%γwg, %γw, %γo, %γt, %db, #Hisw, #Hi, Hwt, Htk, Hl, #Hdb⟩, HlB⟩
  -- register as the waiter
  iapply fupd_wp
  imod fupd_mask_subseteq (show (↑(bN.@"wg") : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
    with Hmask
  imod sync.alloc_wait_token wg γwg (bN.@"wg") 0 (by decide) $$ Hisw Hwt with ⟨Hwt, Htok⟩
  imod Hmask with -
  imodintro
  iapply sync.WaitGroup.wp_Wait wg γwg (bN.@"wg") $$ [Htok] [Hl Htk Hwt HΦ HlB]
  · iframe #; iframe
  iinv Hi with Hb Hclose
  all_goals try (exact fun _ h => ⟨CoPset.mem_full, fun h' => by
    exact (sync.wg_mask_ndot_ne bN "wg" "wgi" (by decide)) h' |>.2 h⟩)
  ihave Hb := wgBody_later db γ rtx (nm := nm) D γwg γw γo γt $$ Hdb Hb
  imod Hb
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold wgBody at Hb
  icases Hb with (⟨%n, %outs, %pool, Hwgo, Hoa, Hpool, Htoks, Hrr, %Hn, Hwo⟩ | ⟨Hoa, Hwo, Htk'⟩)
  rotate_left
  · ihave %Hv := ghostVar_valid_2 γt () 1 () 1 $$ Htk Htk'
    exfalso; have := Hv.1; simp only [Qp.le_iff, Qp.val_add, Qp.val_one] at this; grind
  iexists n
  iframe Hwgo
  iintro %Hz Hwgo
  imod Hmask with -
  icases Hwo with (Hw0 | Hwo)
  · rw [sync.ownWaitGroupWaiters_unseal]
    unfold sync.ownWaitGroupWaitersDef
    icombine Hwt Hw0 gives %Hbad
    exfalso; have := Hbad.2; simp at this
  have hsz : GMap.size outs = 0 := by omega
  have hout : outs = ∅ := GMap.map_size_empty_inv outs hsz
  subst hout
  have hpool : pool = (1 : Qp).half.half := by
    apply Subtype.ext
    have := Hn.2; rw [qsum_empty] at this
    show pool.val = (1 : Qp).val / 2 / 2
    rw [Qp.val_one]; grind
  subst hpool
  imod Hclose $$ [Hoa Hwo Htk] with -
  · inext
    unfold wgBody
    iright
    iframe
  imodintro
  iintro -
  iapply HΦ
  iexists D
  iframe #
  iframe Hrr
  -- (I-B; D67 step 1c) the pool's quarter and the batch lock's, then `readTx.mu`'s half
  ihave Hq : txLive rtx nm (1 : Qp).half (bbolt.TxView.ro D) $$ [Hpool HlB]
  · iapply ((txLive_fractional rtx nm (bbolt.TxView.ro D)).fractional (1 : Qp).half.half (1 : Qp).half.half |>.2).trans
      (by rw [Qp.half_add_half])
    iframe
  iapply ((txLive_fractional rtx nm (bbolt.TxView.ro D)).fractional (1 : Qp).half (1 : Qp).half |>.2).trans
    (by rw [Qp.half_add_half])
  iframe

end lemmas

end backend
end EtcdGrove
end Perennial

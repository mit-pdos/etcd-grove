/-
The writer slot (R4-A, `boltWr`/`txWr`; the design: core LOG, session 2): the invariant `wrSlot` at
`wrN N` holds the writer right's authority `●F n` (`Inv/Wr.lean`), `n` the writers begun since the
last `DB.Sync`, and the writer side in one of four states:
- `wrIdle n`: no writer; the idle writer side (`wdbOwn`, what `rwlock`'s resource held before R4-A),
  the slot's half of `db.rwtx` (`null`), and, at `n = 0`, the file synced (`wSynced`);
- `wrPend n`: a writer between taking the idle side and registering (`beginRWTx`), or between giving
  up its registration's half of `db.rwtx` and depositing the idle side (`Tx.close_w`): its share's
  fragment, the writer token, half of `wq` (the writer holds the other) recording the share, the
  fragment's count and `n`; and half of `db.rwtx` (`null`, before `beginRWTx`'s store) or half of
  `db.datasz` (after it), which a registered writer (holding all of `datasz`, `rwtx` not `null`)
  refutes;
- `wrHeld`: a registered writer `tx`: half of `db.rwtx` at `tx`, its share's fragment (raised), the
  token, its registration with its share (`reg`, `r.wq`);
- `wrClosed`: the token, half of the closer token (`closedR` the other) and the slot's half of
  `db.rwtx`.
Every transition is a ghost step; the idle side is not timeless, so a writer taking it gets it under
a later (`▷ wdbOwn`), which its next program step strips.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Txs
public import Proof.go_etcd_io.bbolt.Inv.Wr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt FracAuth

section wrslot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The file is synced** (`boltWr γ 1 true`'s meaning, `DB.Close` at `caller true`): no cut
pending, no dirty range. -/
def wSynced (w : WDb) : Prop := w.m.cut = none ∧ w.m.dhi ≤ w.m.dlo

/-- **The live writer `tx` holds the share `q`** (`txWr`'s body): its registration says so. -/
def txWrDef (tx : Loc) (B : BNs) (q : Qp) : IProp GF :=
  iprop(∃ r : TxReg, reg tx B r ∗ ⌜r.rw = true ∧ r.wq = q⌝)

instance txWrDef_persistent (tx : Loc) (B : BNs) (q : Qp) : Persistent (txWrDef (GF := GF) tx B q) := by
  have : ∀ r, Persistent (reg (GF := GF) tx B r) := fun r => by unfold reg; infer_instance
  unfold txWrDef; infer_instance

/-- The slot's idle state. -/
def wrIdle (B : BNs) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (n : Nat) : IProp GF :=
  iprop(∃ w : WDb, wdbOwn B db p sp t0 w ∗
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∗
    (∃ x : Qp × Nat × Nat, ghostVar B.wq 1 x) ∗ ⌜wdbOK w ∧ (n = 0 → wSynced w)⌝)

/-- The slot's state while a writer takes or gives back the idle side. -/
def wrPend (B : BNs) (db : Loc) (n : Nat) : IProp GF :=
  iprop(∃ (q : Qp) (k : Nat), own B.wr (◯F{q} k : WrA) ∗
    ghostVar B.wq (1 : Qp).half (q, k, n) ∗ ghostVar B.wtk 1 () ∗
    (db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∨
     ∃ v : w64, db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v))

/-- The slot's state while the registered writer `tx` is live. -/
def wrHeld (B : BNs) (db : Loc) : IProp GF :=
  iprop(∃ (tx : Loc) (r : TxReg) (q : Qp) (k x : Nat),
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} tx ∗ own B.wr (◯F{q} k : WrA) ∗
    ghostVar B.wq 1 (q, k, x) ∗ ghostVar B.wtk 1 () ∗ reg tx B r ∗
    ⌜r.rw = true ∧ r.wq = q ∧ 1 ≤ k⌝)

/-- The slot's state once the database is closed. -/
def wrClosed (B : BNs) (db : Loc) : IProp GF :=
  iprop(ghostVar B.wtk 1 () ∗ ghostVar B.clo (1 : Qp).half () ∗
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∗
    (∃ x : Qp × Nat × Nat, ghostVar B.wq 1 x))

omit hos in
instance wrPend_timeless (B : BNs) (db : Loc) (n : Nat) : Timeless (wrPend (GF := GF) B db n) := by
  unfold wrPend; infer_instance

omit hos in
instance wrHeld_timeless (B : BNs) (db : Loc) : Timeless (wrHeld (GF := GF) B db) := by
  have : ∀ tx r, Timeless (reg (GF := GF) tx B r) := fun tx r => by unfold reg; infer_instance
  unfold wrHeld; infer_instance

omit hos in
instance wrClosed_timeless (B : BNs) (db : Loc) : Timeless (wrClosed (GF := GF) B db) := by
  unfold wrClosed; infer_instance

/-- **The writer slot** (`inv (wrN N)`, in `isBoltP`). -/
def wrSlot (B : BNs) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) : IProp GF :=
  iprop(∃ n : Nat, own B.wr (●F n : WrA) ∗
    (wrIdle B db p sp t0 n ∨ wrPend B db n ∨ wrHeld B db ∨ wrClosed B db))

/-! ## Exclusivity facts -/

omit hos in
/-- Two points-tos of one pointer field: their fractions are valid together. -/
theorem wr_locPt_valid2 (l : Loc) (v1 v2 : Loc) (dq1 dq2 : DFrac) :
    l ↦{dq1} v1 ∗ l ↦{dq2} v2 ⊢ (⌜✓ (dq1 • dq2)⌝ : IProp GF) := by
  iintro ⟨H1, H2⟩
  ihave H1 := typedPointsto_split l v1 dq1 $$ H1
  ihave H2 := typedPointsto_split l v2 dq2 $$ H2
  rw [typedPointstoDef_heap]
  rw [typedPointstoDef_heap]
  icombine H1 H2 gives %h
  ipureintro; exact h.1

omit hos in
/-- Three halves of a pointer field are too many. -/
theorem wr_loc_halves3 (l : Loc) (a b c : Loc) :
    l ↦{DFrac.own (1 : Qp).half} a ∗ l ↦{DFrac.own (1 : Qp).half} b ∗
      l ↦{DFrac.own (1 : Qp).half} c ⊢ (False : IProp GF) := by
  iintro ⟨H1, H2, H3⟩
  icombine H1 H2 gives %h12
  subst h12
  ihave H := (typedPointsto_half_split l a 1).2 $$ [H1 H2]
  · iframe
  ihave %h := wr_locPt_valid2 l a c _ _ $$ [H H3]
  · iframe
  exfalso; revert h
  rw [DFrac.op_own]
  show ¬ ((1 : Qp) + (1 : Qp).half).val ≤ 1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind

omit hos in
/-- A whole `w64` field and half of it are too much. -/
theorem wr_w64_whole_half (l : Loc) (v w : w64) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ∗ typedPointsto l w (DFrac.own (1 : Qp).half) ⊢
      False := by
  have first : ∀ (x : w64) (dq : DFrac), ∃ b : w8,
      typedPointsto (GF := GF) l x dq ⊢ heapPointsto l dq (LitV (LitByte b)) := fun x dq => by
    cases h : natBytes 8 x.toNat with
    | nil => have := natBytes_length 8 x.toNat; rw [h] at this; simp at this
    | cons b bs =>
      refine ⟨b, (typedPointsto_split l x dq).trans ?_⟩
      rw [typedPointstoDef_w64, h]
      exact sep_elim_left
  obtain ⟨b1, k1⟩ := first v (DFrac.own 1)
  obtain ⟨b2, k2⟩ := first w (DFrac.own (1 : Qp).half)
  iintro ⟨H1, H2⟩
  ihave H1 := k1 $$ H1
  ihave H2 := k2 $$ H2
  icombine H1 H2 gives %Hc
  have h := Hc.1
  exfalso; revert h
  rw [DFrac.op_own]
  show ¬ ((1 : Qp) + (1 : Qp).half).val ≤ 1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind

omit hos in
/-- Two whole writer tokens are too many. -/
theorem wr_tok_excl (B : BNs) :
    ghostVar (GF := GF) B.wtk 1 () ∗ ghostVar B.wtk 1 () ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  exfalso
  have := h.1
  revert this
  show ¬ ((1 : Qp) + 1).val ≤ 1
  simp only [Qp.val_add, Qp.val_one]; grind

omit hos in
/-- Half of `wq` and all of it are too much. -/
theorem wr_wq_excl (B : BNs) (x y : Qp × Nat × Nat) :
    ghostVar (GF := GF) B.wq (1 : Qp).half x ∗ ghostVar B.wq 1 y ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  exfalso
  have := h.1
  revert this
  show ¬ ((1 : Qp).half + 1).val ≤ 1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind

omit hos in
/-- Two closer halves and a whole closer token are too much. -/
theorem wr_clo_excl (B : BNs) :
    ghostVar (GF := GF) B.clo (1 : Qp).half () ∗ ghostVar B.clo 1 () ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  exfalso
  have := h.1
  revert this
  show ¬ ((1 : Qp).half + 1).val ≤ 1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind

omit hos in
/-- `txWr` agrees (`txWr_agree`). -/
theorem txWrDef_agree (tx : Loc) (B : BNs) (q q' : Qp) :
    txWrDef (GF := GF) tx B q ∗ txWrDef tx B q' ⊢ ⌜q = q'⌝ := by
  unfold txWrDef reg
  iintro ⟨⟨%r, ⟨H1, -⟩, %h1⟩, ⟨%r', ⟨H2, -⟩, %h2⟩⟩
  icombine H1 H2 gives %h
  ipureintro
  rw [← h1.2, ← h2.2, h.2]

/-! ## The transitions -/

section lemmas
variable (B : BNs) (N : Namespace) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (E : CoPset)

/-- **`beginRWTx` takes the idle side** (after `rwlock.Lock`, the database open): idle to pending,
the share's fragment deposited, the token too. -/
theorem wr_lock (hE : ↑(wrN N) ⊆ E) (q : Qp) (s : Bool) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wtk 1 () ∗ boltWrDef B q s ⊢
    |={E}=> ∃ (w : WDb) (n k : Nat), ▷ wdbOwn B db p sp t0 w ∗
      ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      ⌜wdbOK w ∧ (n = 0 → wSynced w) ∧ (s = true → k = 0)⌝ := by
  iintro ⟨#Hinv, Htk, Hwr⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n, >Ha, Hs⟩
  unfold boltWrDef
  icases Hwr with ⟨%k, Hf, %hk⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w, Hid⟩
    icases Hid with ⟨Hw, >Hrw, >Hq, >%Hok⟩
    icases Hq with ⟨%x, Hq⟩
    imod ghostVar_update (q, k, n) B.wq x $$ Hq with Hq
    ihave ⟨Hq1, Hq2⟩ := (ghostVar_split_half B.wq 1 (q, k, n)).1 $$ Hq
    imod Hclose $$ [Ha Hf Hq1 Htk Hrw] with -
    · inext; iexists n; iframe Ha; iright; ileft
      unfold wrPend; iexists q, k; iframe
    imodintro
    iexists w, n, k
    iframe
    ipureintro; exact ⟨Hok.1, Hok.2, hk⟩
  · unfold wrPend
    icases Hpd with ⟨%q', %k', -, -, Htk', -⟩
    iexfalso; iapply wr_tok_excl B $$ [Htk Htk']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %x, -, -, -, Htk', -⟩
    iexfalso; iapply wr_tok_excl B $$ [Htk Htk']; iframe
  · unfold wrClosed
    icases Hcl with ⟨Htk', -⟩
    iexfalso; iapply wr_tok_excl B $$ [Htk Htk']; iframe

/-- **`beginRWTx` gives the idle side back** (an error before its store of `db.rwtx`): pending
to idle, the share's fragment and the token back. -/
theorem wr_unlock_err (hE : ↑(wrN N) ⊆ E) (q : Qp) (s : Bool) (w : WDb) (n k : Nat)
    (hw : wdbOK w ∧ (n = 0 → wSynced w) ∧ (s = true → k = 0)) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ wdbOwn B db p sp t0 w ∗
      ghostVar B.wq (1 : Qp).half (q, k, n) ⊢
    |={E}=> ghostVar B.wtk 1 () ∗ boltWrDef B q s := by
  sorry

/-- **`beginRWTx`, before its store of `db.rwtx`**: the slot's half of `db.rwtx` (`null`) for half
of `db.datasz`. -/
theorem wr_swap (hE : ↑(wrN N) ⊆ E) (q : Qp) (k n : Nat) (v : w64) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦ v ⊢
    |={E}=> ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) := by
  sorry

/-- **`beginRWTx` registers its transaction** (an accessor: the slot opened, the half of
`db.datasz` back; the caller builds the exclusive part and registers `tx`, then closes the slot
with half of `db.rwtx` at `tx` and the registration with its share): pending to held, the count
and the fragment raised. -/
theorem wr_register (hE : ↑(wrN N) ⊆ E) (q : Qp) (k n : Nat) (v : w64) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v ⊢
    |={E, E \ ↑(wrN N)}=> db.[DB, go!"datasz"] ↦ v ∗
      ∀ (tx : Loc) (r : TxReg), db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} tx -∗
        reg tx B r -∗ ⌜r.rw = true ∧ r.wq = q⌝ ={E \ ↑(wrN N), E}=∗ emp := by
  sorry

/-- **`Tx.close_w`, before its store of `db.rwtx`**: held to pending; the registration's half of
`db.rwtx` back, half of `db.datasz` deposited; the writer learns its share (its registration's). -/
theorem wr_unhold (hE : ↑(wrN N) ⊆ E) (tx : Loc) (r : TxReg) (v : w64) (htx : tx ≠ null) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ reg tx B r ∗ ⌜r.rw = true⌝ ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} tx ∗ db.[DB, go!"datasz"] ↦ v ⊢
    |={E}=> ∃ (k n : Nat), db.[DB, go!"rwtx"] ↦ tx ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v ∗
      ghostVar B.wq (1 : Qp).half (r.wq, k, n) ∗ ⌜1 ≤ k⌝ := by
  sorry

/-- **`Tx.close_w`, after its store of `db.rwtx`**: pending to idle, the idle side deposited; the
share's fragment (`k ≥ 1`: unsynced) and the token back. -/
theorem wr_unpend (hE : ↑(wrN N) ⊆ E) (q : Qp) (k n : Nat) (w : WDb) (hk : 1 ≤ k) (hw : wdbOK w) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} (W64 (mapLen w.ms : Int)) ∗
      (db.[DB, go!"datasz"] ↦ (W64 (mapLen w.ms : Int)) -∗ wdbOwn B db p sp t0 w) ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ⊢
    |={E}=> ghostVar B.wtk 1 () ∗ boltWrDef B q false := by
  sorry

end lemmas

end wrslot

end bbolt
end EtcdGrove
end Perennial

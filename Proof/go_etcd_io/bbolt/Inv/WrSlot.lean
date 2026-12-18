/-
The writer slot (R4-A, `boltWr`/`txWr`; the design: core LOG, session 2): the invariant `wrSlot` at
`wrN N` holds the writer right's authority `●F n` (`Inv/Wr.lean`), `n` the writers begun since the
last `DB.Sync`, and the writer side in one of five states:
- `wrIdle n`: no writer; the idle writer side (`wdbOwn`, what `rwlock`'s resource held before R4-A),
  the slot's half of `db.rwtx` (`null`), and, at `n = 0`, the file synced (`wSynced`, outside
  crash mode and when the file system does not fail: what `DB.Close` at `caller true` needs);
- `wrPend n`: a writer between taking the idle side and registering (`beginRWTx`), or between giving
  up its registration's half of `db.rwtx` and depositing the idle side (`Tx.close_w`): its share's
  fragment, the writer token, half of `wq` (the writer holds the other) recording the share, the
  fragment's count and `n`; and half of `db.rwtx` (`null`, before `beginRWTx`'s store) or half of
  `db.datasz` (after it), which a registered writer (holding all of `datasz`, `rwtx` not `null`)
  refutes;
- `wrHeld`: a registered writer `tx`: half of `db.rwtx` at `tx`, its share's fragment (raised), the
  token, its registration with its share (`reg`, `r.wq`);
- `wrClosed`: the token, a quarter of the closer token (`closedR` holds half, the store's closed
  `slotsOs` a quarter) and the slot's half of `db.rwtx`;
- `wrSync`: `DB.Sync` holds the idle side (it takes no lock): the whole right's fragment, an
  eighth of the closer token and a quarter of `db.rwtx` (`Sync` holds the rest of both), `wq` whole.
Every transition is a ghost step; the idle side is not timeless, so a writer taking it gets it under
a later (`▷ wdbOwn`), which its next program step strips.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Txs
public import Proof.go_etcd_io.bbolt.Inv.Wr
public import Proof.sync.MutexNames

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

/-- **An `OsMeta` synced**: no cut pending, no dirty range, the crash sizes settled at the size
(`fileHoldsMDurC`'s facts; what `OsMeta.synced` gives with no cut). -/
def mSyn (m : OsMeta) : Prop :=
  m.cut = none ∧ m.dhi ≤ m.dlo ∧ m.lo = m.size ∧ m.hi = m.size ∧
    ∃ l, m.xs = some l ∧ ∀ x ∈ l, x = m.size

theorem mSyn_synced (m : OsMeta) (h : m.cut = none) : mSyn m.synced := by
  unfold mSyn OsMeta.synced
  refine ⟨h, Nat.le_refl _, rfl, rfl, [m.size], rfl, ?_⟩
  intro x hx; simp at hx; exact hx

/-- **The file is synced** (`boltWr γ 1 true`'s meaning, `DB.Close` at `caller true`): what a
successful `DB.Sync` leaves. -/
def wSynced (w : WDb) : Prop := mSyn w.m

/-- **The live writer `tx` holds the share `q`** (`txWr`'s body): its registration says so. -/
def txWrDef (tx : Loc) (B : BNs) (q : Qp) : IProp GF :=
  iprop(∃ r : TxReg, reg tx B r ∗ ⌜r.rw = true ∧ r.wq = q⌝)

private instance reg_persistent_ws (tx : Loc) (B : BNs) (r : TxReg) :
    Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance

instance txWrDef_persistent (tx : Loc) (B : BNs) (q : Qp) : Persistent (txWrDef (GF := GF) tx B q) := by
  unfold txWrDef; infer_instance

/-- The slot's idle state. -/
def wrIdle (B : BNs) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (n L : Nat) : IProp GF :=
  iprop(∃ w : WDb, wdbOwn B db p sp t0 w ∗
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∗
    (∃ x : Qp × Nat × Nat, ghostVar B.wq 1 x) ∗ ⌜wdbOK w ∧ (n = 0 → p.cs = none → FsNoErr → wSynced w)⌝ ∗
    ⌜L = 0 → w.ms ≠ none⌝)

/-- The slot's state while a writer takes or gives back the idle side. -/
def wrPend (B : BNs) (db : Loc) (n : Nat) : IProp GF :=
  iprop(∃ (q : Qp) (k : Nat), own B.wr (◯F{q} k : WrA) ∗
    ghostVar B.wq (1 : Qp).half (q, k, n) ∗ ghostVar B.wtk 1 () ∗
    (db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∨
     ∃ v : w64, db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v) ∗
    (∃ l : Nat, own B.wm (◯F{q} l : WrA)))

/-- The slot's state while the registered writer `tx` is live. -/
def wrHeld (B : BNs) (db : Loc) : IProp GF :=
  iprop(∃ (tx : Loc) (r : TxReg) (q : Qp) (k : Nat) (y : Qp × Nat × Nat),
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} tx ∗ own B.wr (◯F{q} k : WrA) ∗
    ghostVar B.wq 1 y ∗ ghostVar B.wtk 1 () ∗ reg tx B r ∗ (∃ l : Nat, own B.wm (◯F{q} l : WrA)) ∗
    ⌜r.rw = true ∧ r.wq = q ∧ 1 ≤ k⌝)

/-- The slot's state once the database is closed (a quarter of the closer token: `Close` gives
`closedR` half and the store's closed `slotsOs` a quarter), with half of the writer token (2026-12-18,
landing 2a: `Close` gives the other half to its caller, `dbClosed`, with which a later `Close` refutes
`rwR`'s open state, which holds the whole token). -/
def wrClosed (B : BNs) (db : Loc) : IProp GF :=
  iprop(ghostVar B.wtk (1 : Qp).half () ∗ ghostVar B.clo (1 : Qp).half.half () ∗
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∗
    (∃ x : Qp × Nat × Nat, ghostVar B.wq 1 x))

/-- The slot's state while `DB.Sync` holds the idle side: the whole right's fragment, an eighth of
the closer token (so `Close` refutes it), a quarter of `db.rwtx` (`null`; `Sync` holds the other
quarter and the side's half), `wq` whole. -/
def wrSync (B : BNs) (db : Loc) : IProp GF :=
  iprop(∃ k : Nat, own B.wr (◯F{1} k : WrA) ∗ ghostVar B.clo (1 : Qp).half.half.half () ∗
    db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half.half} (null : Loc) ∗
    (∃ x : Qp × Nat × Nat, ghostVar B.wq 1 x) ∗ (∃ l : Nat, own B.wm (◯F{1} l : WrA)))

omit hos in
instance wrSync_timeless (B : BNs) (db : Loc) : Timeless (wrSync (GF := GF) B db) := by
  unfold wrSync; infer_instance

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
  iprop(∃ n L : Nat, own B.wr (●F n : WrA) ∗ own B.wm (●F L : WrA) ∗
    (wrIdle B db p sp t0 n L ∨ wrPend B db n ∨ wrHeld B db ∨ wrClosed B db ∨ wrSync B db))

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
/-- A whole writer token and a half are too many. -/
theorem wr_tok_excl_half (B : BNs) :
    ghostVar (GF := GF) B.wtk 1 () ∗ ghostVar B.wtk (1 : Qp).half () ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  exfalso
  have := h.1
  revert this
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
/-- Any share of the closer token and all of it are too much. -/
theorem wr_clo_excl_q (B : BNs) (q : Qp) :
    ghostVar (GF := GF) B.clo q () ∗ ghostVar B.clo 1 () ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  exfalso
  have := h.1
  revert this
  show ¬ (q + 1).val ≤ 1
  have := q.property
  simp only [Qp.val_add, Qp.val_one]; grind

omit hos in
/-- A writer's share given back, its mapping flag forgotten. -/
theorem wrback_unmap (tx : Loc) (B : BNs) (m : Qp → Bool) :
    (∃ q : Qp, txWrDef (GF := GF) tx B q ∗ boltWrDef B q false (m q)) ⊢
      ∃ q : Qp, txWrDef tx B q ∗ boltWrDef B q false := by
  iintro ⟨%q, Hw, Hb⟩
  iexists q; iframe Hw; iapply boltWrDef_unmap; iexact Hb

omit hos in
/-- `txWr` agrees (`txWr_agree`). -/
theorem txWrDef_agree (tx : Loc) (B : BNs) (q q' : Qp) :
    txWrDef (GF := GF) tx B q ∗ txWrDef tx B q' ⊢ ⌜q = q'⌝ := by
  unfold txWrDef reg
  iintro ⟨⟨%r, ⟨H1, -⟩, %h1⟩, ⟨%r', ⟨H2, -⟩, %h2⟩⟩
  icombine H1 H2 gives %h
  ipureintro
  rw [← h1.2, ← h2.2, h.2]

/-- The transactions' namespace is outside the slot's. -/
theorem txsN_sub_wr (N : Namespace) : (↑(txsN N) : CoPset) ⊆ (⊤ : CoPset) \ ↑(wrN N) := by
  intro x hx
  exact CoPset.in_diff.2 ⟨CoPset.subseteq_top x hx, fun hp =>
    ndot_ne_disjoint N (show "txs" ≠ "wr" by decide) x ⟨hx, hp⟩⟩

/-! ## The transitions -/

section lemmas
variable (B : BNs) (N : Namespace) (db : Loc) (p : BFile) (sp : Loc) (t0 : Nat) (E : CoPset)

/-- **`beginRWTx` takes the idle side** (after `rwlock.Lock`, the database open): idle to pending,
the share's fragment deposited, the token too. -/
theorem wr_lock (hE : ↑(wrN N) ⊆ E) (q : Qp) (s m : Bool) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wtk 1 () ∗ boltWrDef B q s m ⊢
    |={E}=> ∃ (w : WDb) (n k : Nat), ▷ wdbOwn B db p sp t0 w ∗
      ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      ⌜wdbOK w ∧ (n = 0 → p.cs = none → FsNoErr → wSynced w) ∧ (s = true → k = 0)⌝ ∗
      ⌜q = 1 → m = true → w.ms ≠ none⌝ := by
  iintro ⟨#Hinv, Htk, Hwr⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n, %L, >Ha, >HaM, Hs⟩
  unfold boltWrDef boltWrK boltWmK
  icases Hwr with ⟨⟨%k, Hf, %hk⟩, ⟨%l, Hfm, %hl⟩⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w, Hid⟩
    icases Hid with ⟨Hw, >Hrw, >Hq, >%Hok, >%Hms⟩
    icombine HaM Hfm gives %hv
    have hmap : q = 1 → m = true → w.ms ≠ none := by
      intro hq hm
      subst hq
      exact Hms (by rw [agree hv]; exact hl hm)
    icases Hq with ⟨%x, Hq⟩
    imod ghostVar_update (q, k, n) B.wq x $$ Hq with Hq
    ihave ⟨Hq1, Hq2⟩ := (ghostVar_split_half B.wq 1 (q, k, n)).1 $$ Hq
    imod Hclose $$ [Ha HaM Hf Hfm Hq1 Htk Hrw] with -
    · inext; iexists n, L; iframe Ha HaM; iright; ileft
      unfold wrPend; iexists q, k; iframe; try (iexists l; iframe)
    imodintro
    iexists w, n, k
    iframe
    isplitr
    · ipureintro; exact ⟨Hok.1, Hok.2, hk⟩
    · ipureintro; exact hmap
  · unfold wrPend
    icases Hpd with ⟨%q', %k', -, -, Htk', -⟩
    iexfalso; iapply wr_tok_excl B $$ [Htk Htk']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %y, -, -, -, Htk', -⟩
    iexfalso; iapply wr_tok_excl B $$ [Htk Htk']; iframe
  · unfold wrClosed
    icases Hcl with ⟨Htk', -⟩
    iexfalso; iapply wr_tok_excl_half B; isplitl [Htk]
    · iexact Htk
    · iexact Htk'
  · unfold wrSync
    icases Hsy with ⟨%k', Hf', -⟩
    iexfalso; iapply wr_frag_excl B.wr q k' k $$ [Hf' Hf]; iframe

/-- The writer side's `datasz` field, taken out. -/
theorem wdbOwn_dsz (w : WDb) :
    wdbOwn (GF := GF) B db p sp t0 w ⊢ db.[DB, go!"datasz"] ↦ W64 (mapLen w.ms : Int) ∗
      (db.[DB, go!"datasz"] ↦ W64 (mapLen w.ms : Int) -∗ wdbOwn B db p sp t0 w) := by
  unfold wdbOwn wdbCore wdbCoreG
  iintro ⟨⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, Hd, Hrest⟩, Hst, Hfl, Hsp, Hr⟩
  iframe Hd
  iintro Hd
  iframe

/-- **`beginRWTx` gives the idle side back** (an error before its store of `db.rwtx`): pending
to idle, the share's fragment and the token back. -/
theorem wr_unlock_err (hE : ↑(wrN N) ⊆ E) (q : Qp) (s : Bool) (w : WDb) (n k : Nat)
    (hw : wdbOK w ∧ (n = 0 → p.cs = none → FsNoErr → wSynced w) ∧ (s = true → k = 0)) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ wdbOwn B db p sp t0 w ∗
      ghostVar B.wq (1 : Qp).half (q, k, n) ⊢
    |={E}=> ghostVar B.wtk 1 () ∗ boltWrDef B q s := by
  iintro ⟨#Hinv, Hw, Hq⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n', %L, >Ha, >HaM, Hs⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w', Hid⟩
    icases Hid with ⟨-, -, >Hq', -⟩
    icases Hq' with ⟨%x, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrPend
    icases Hpd with ⟨%q', %k', Hf, Hq', Htk, Hor, ⟨%l, Hfm⟩⟩
    icombine Hq Hq' gives %hqq
    have he := hqq.2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    icases Hor with (Hrw | ⟨%v, Hd⟩)
    · ihave Hq := (ghostVar_split_half B.wq 1 (q, k, n)).2 $$ [Hq Hq']
      · iframe
      -- the failed remaps' count raised (the mapping flag given back unset)
      imod wr_raise B.wm L l q $$ HaM Hfm with ⟨HaM, Hfm⟩
      imod Hclose $$ [Ha HaM Hw Hrw Hq] with -
      · inext; iexists n, L + 1; iframe Ha HaM; ileft; unfold wrIdle; iexists w; iframe Hw Hrw
        isplitl [Hq]
        · iexists _; iexact Hq
        · isplitr
          · ipureintro; exact ⟨hw.1, hw.2.1⟩
          · ipureintro; intro h; omega
      imodintro; iframe Htk
      unfold boltWrDef boltWrK boltWmK; isplitl [Hf]
      · iexists k; iframe; ipureintro; exact hw.2.2
      · iexists l + 1; iframe; ipureintro; intro h; cases h
    · icases wdbOwn_dsz B db p sp t0 w $$ Hw with ⟨Hd', -⟩
      iexfalso; iapply wr_w64_whole_half $$ [Hd' Hd]; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %y, -, -, Hq', -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrClosed
    icases Hcl with ⟨-, -, -, %y, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrSync
    icases Hsy with ⟨%k', -, -, -, ⟨%y, Hq'⟩, -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe

/-- **`beginRWTx`, before its store of `db.rwtx`**: the slot's half of `db.rwtx` (`null`) for half
of `db.datasz`. -/
theorem wr_swap (hE : ↑(wrN N) ⊆ E) (q : Qp) (k n : Nat) (v : w64) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦ v ⊢
    |={E}=> ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) := by
  iintro ⟨#Hinv, Hq, Hd⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n', %L, >Ha, >HaM, Hs⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w', Hid⟩
    icases Hid with ⟨-, -, >Hq', -⟩
    icases Hq' with ⟨%x, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrPend
    icases Hpd with ⟨%q', %k', Hf, Hq', Htk, Hor, ⟨%l, Hfm⟩⟩
    icombine Hq Hq' gives %hqq
    have he := hqq.2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    icases Hor with (Hrw | ⟨%v', Hd'⟩)
    · ihave ⟨Hd1, Hd2⟩ := (typedPointsto_half_split _ v 1).1 $$ Hd
      imod Hclose $$ [Ha HaM Hf Hfm Hq' Htk Hd2] with -
      · inext; iexists n, L; iframe Ha HaM; iright; ileft; iexists q, k; iframe; try (iexists l; iframe)
      imodintro; iframe
    · iexfalso; iapply wr_w64_whole_half $$ [Hd Hd']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %y, -, -, Hq', -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrClosed
    icases Hcl with ⟨-, -, -, %y, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrSync
    icases Hsy with ⟨%k', -, -, -, ⟨%y, Hq'⟩, -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe

/-- **`beginRWTx` registers its transaction** (an accessor: the slot opened, the half of
`db.datasz` back, half of `db.rwtx` (at `tx`) kept for the slot; the caller builds the exclusive part
and registers `tx`, then closes the slot with the registration and its share): pending to held, the
count and the fragment raised. -/
theorem wr_register (hE : ↑(wrN N) ⊆ E) (q : Qp) (k n : Nat) (v : w64) (tx : Loc) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v ∗ db.[DB, go!"rwtx"] ↦ tx ⊢
    |={E, E \ ↑(wrN N)}=> db.[DB, go!"datasz"] ↦ v ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} tx ∗
      ∀ (r : TxReg), reg tx B r -∗ ⌜r.rw = true ∧ r.wq = q⌝ ={E \ ↑(wrN N), E}=∗ emp := by
  iintro ⟨#Hinv, Hq, Hd, Hrw⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n', %L, >Ha, >HaM, Hs⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w', Hid⟩
    icases Hid with ⟨-, -, >Hq', -⟩
    icases Hq' with ⟨%x, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrPend
    icases Hpd with ⟨%q', %k', Hf, Hq', Htk, Hor, ⟨%l, Hfm⟩⟩
    icombine Hq Hq' gives %hqq
    have he := hqq.2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    icases Hor with (Hrw' | ⟨%v', Hd'⟩)
    · ihave ⟨Hr1, Hr2⟩ := (typedPointsto_half_split _ tx 1).1 $$ Hrw
      iexfalso; iapply wr_loc_halves3 $$ [Hr1 Hr2 Hrw']; iframe
    icombine Hd Hd' gives %hv
    subst hv
    ihave Hd := (typedPointsto_half_split _ v 1).2 $$ [Hd Hd']
    · iframe
    ihave ⟨Hr1, Hr2⟩ := (typedPointsto_half_split _ tx 1).1 $$ Hrw
    imodintro
    iframe Hd Hr1
    iintro %r #Hreg %hr
    ihave Hq := (ghostVar_split_half B.wq 1 (q, k, n)).2 $$ [Hq Hq']
    · iframe
    imod wr_raise B.wr n k q $$ Ha Hf with ⟨Ha, Hf⟩
    imod Hclose $$ [Ha HaM Hf Hfm Hq Htk Hr2] with -
    · inext; iexists n + 1, L; iframe Ha HaM; iright; iright; ileft; unfold wrHeld
      iexists tx, r, q, k + 1, (q, k, n)
      iframe; iframe #
      ipureintro; exact ⟨hr.1, hr.2, by omega⟩
    imodintro; iempintro
  · unfold wrHeld
    icases Hhd with ⟨%tx', %r, %q', %k', %y, -, -, Hq', -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrClosed
    icases Hcl with ⟨-, -, -, %y, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrSync
    icases Hsy with ⟨%k', -, -, -, ⟨%y, Hq'⟩, -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe

/-- **`Tx.close_w`, before its store of `db.rwtx`**: held to pending; the registration's half of
`db.rwtx` back, half of `db.datasz` deposited; the writer learns its share (its registration's). -/
theorem wr_unhold (hE : ↑(wrN N) ⊆ E) (tx : Loc) (r : TxReg) (v : w64) (htx : tx ≠ null) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ reg tx B r ∗ ⌜r.rw = true⌝ ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} tx ∗ db.[DB, go!"datasz"] ↦ v ⊢
    |={E}=> ∃ (k n : Nat), db.[DB, go!"rwtx"] ↦ tx ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v ∗
      ghostVar B.wq (1 : Qp).half (r.wq, k, n) ∗ ⌜1 ≤ k⌝ := by
  iintro ⟨#Hinv, #Hreg, %hrw, Hrw, Hd⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n, %L, >Ha, >HaM, Hs⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w', Hid⟩
    icases Hid with ⟨-, >Hrw', -⟩
    icombine Hrw Hrw' gives %h
    exact absurd h htx
  · unfold wrPend
    icases Hpd with ⟨%q', %k', -, -, -, Hor, -⟩
    icases Hor with (Hrw' | ⟨%v', Hd'⟩)
    · icombine Hrw Hrw' gives %h
      exact absurd h htx
    · iexfalso; iapply wr_w64_whole_half $$ [Hd Hd']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx', %r', %q, %k, %y, Hrw', Hf, Hq, Htk, #Hreg', ⟨%l, Hfm⟩, %hr⟩
    icombine Hrw Hrw' gives %h
    subst h
    ihave %hrr : ⌜r = r'⌝ $$ [Hreg Hreg']
    · unfold reg
      icases Hreg with ⟨H1, -⟩
      icases Hreg' with ⟨H2, -⟩
      icombine H1 H2 gives %h
      ipureintro; exact h.2
    subst hrr
    obtain ⟨-, hq, hk⟩ := hr
    subst hq
    ihave Hrw := (typedPointsto_half_split _ tx 1).2 $$ [Hrw Hrw']
    · iframe
    imod ghostVar_update (r.wq, k, n) B.wq y $$ Hq with Hq
    ihave ⟨Hq1, Hq2⟩ := (ghostVar_split_half B.wq 1 (r.wq, k, n)).1 $$ Hq
    ihave ⟨Hd1, Hd2⟩ := (typedPointsto_half_split _ v 1).1 $$ Hd
    imod Hclose $$ [Ha HaM Hf Hfm Hq1 Htk Hd2] with -
    · inext; iexists n, L; iframe Ha HaM; iright; ileft; unfold wrPend; iexists r.wq, k; iframe
      try (iexists l; iframe)
    imodintro
    iexists k, n
    iframe
    ipureintro; exact hk
  · unfold wrClosed
    icases Hcl with ⟨-, -, Hrw', -⟩
    icombine Hrw Hrw' gives %h
    exact absurd h htx
  · unfold wrSync
    icases Hsy with ⟨%k', -, -, Hrw', -⟩
    icombine Hrw Hrw' gives %h
    exact absurd h htx

/-- **`Tx.close_w`, after its store of `db.rwtx`**: pending to idle, the idle side deposited; the
share's fragment (`k ≥ 1`: unsynced) and the token back. -/
theorem wr_unpend (hE : ↑(wrN N) ⊆ E) (q : Qp) (k n : Nat) (w : WDb) (v : w64) (hk : 1 ≤ k)
    (hw : wdbOK w) (rs : Bool) (hrs : rs = true → w.ms ≠ none) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wq (1 : Qp).half (q, k, n) ∗
      db.[DB, go!"datasz"] ↦{DFrac.own (1 : Qp).half} v ∗ db.[DB, go!"rwtx"] ↦ (null : Loc) ∗
      (db.[DB, go!"datasz"] ↦ v -∗ db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) -∗
        wdbOwn B db p sp t0 w) ⊢
    |={E}=> ghostVar B.wtk 1 () ∗ boltWrDef B q false (rs && decide (q = 1)) := by
  iintro ⟨#Hinv, Hq, Hd, Hrw, Hw⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n', %L, >Ha, >HaM, Hs⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w', Hid⟩
    icases Hid with ⟨-, -, >Hq', -⟩
    icases Hq' with ⟨%x, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrPend
    icases Hpd with ⟨%q', %k', Hf, Hq', Htk, Hor, ⟨%l, Hfm⟩⟩
    icombine Hq Hq' gives %hqq
    have he := hqq.2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    icases Hor with (Hrw' | ⟨%v', Hd'⟩)
    · ihave ⟨Hr1, Hr2⟩ := (typedPointsto_half_split _ (null : Loc) 1).1 $$ Hrw
      iexfalso; iapply wr_loc_halves3 $$ [Hr1 Hr2 Hrw']; iframe
    icombine Hd Hd' gives %hv
    subst hv
    ihave Hd := (typedPointsto_half_split _ v 1).2 $$ [Hd Hd']
    · iframe
    ihave ⟨Hr1, Hr2⟩ := (typedPointsto_half_split _ (null : Loc) 1).1 $$ Hrw
    ihave Hw := Hw $$ Hd Hr1
    ihave %hle := wr_le B.wr n k q $$ [Ha Hf]
    · iframe
    ihave Hq := (ghostVar_split_half B.wq 1 (q, k, n)).2 $$ [Hq Hq']
    · iframe
    by_cases hrq : (rs && decide (q = 1)) = true
    · -- the whole right, its mapping intact: the failed remaps' count reset
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrq
      obtain ⟨hrs1, hq1⟩ := hrq
      subst hq1
      imod wr_reset B.wm L l $$ HaM Hfm with ⟨HaM, Hfm⟩
      imod Hclose $$ [Ha HaM Hw Hr2 Hq] with -
      · inext; iexists n, 0; iframe Ha HaM; ileft; unfold wrIdle; iexists w; iframe Hw Hr2
        isplitl [Hq]
        · iexists _; iexact Hq
        · isplitr
          · ipureintro; exact ⟨hw, fun h => absurd h (by omega)⟩
          · ipureintro; intro _; exact hrs hrs1
      imodintro; iframe Htk
      unfold boltWrDef boltWrK boltWmK; isplitl [Hf]
      · iexists k; iframe; ipureintro; intro h; cases h
      · iexists 0; iframe; ipureintro; intro _; rfl
    · -- otherwise the count raised (the flag given back unset)
      imod wr_raise B.wm L l q $$ HaM Hfm with ⟨HaM, Hfm⟩
      imod Hclose $$ [Ha HaM Hw Hr2 Hq] with -
      · inext; iexists n, L + 1; iframe Ha HaM; ileft; unfold wrIdle; iexists w; iframe Hw Hr2
        isplitl [Hq]
        · iexists _; iexact Hq
        · isplitr
          · ipureintro; exact ⟨hw, fun h => absurd h (by omega)⟩
          · ipureintro; intro h; omega
      imodintro; iframe Htk
      unfold boltWrDef boltWrK boltWmK; isplitl [Hf]
      · iexists k; iframe; ipureintro; intro h; cases h
      · iexists l + 1; iframe; ipureintro; intro h; exact absurd h hrq
  · unfold wrHeld
    icases Hhd with ⟨%tx', %r, %q', %k', %y, -, -, Hq', -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrClosed
    icases Hcl with ⟨-, -, -, %y, Hq'⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe
  · unfold wrSync
    icases Hsy with ⟨%k', -, -, -, ⟨%y, Hq'⟩, -⟩
    iexfalso; iapply wr_wq_excl B $$ [Hq Hq']; iframe

/-- **`DB.Close` takes the idle side** (after `rwlock.Lock`, the database open; its token from
`rwR`): idle to closed, the token, a quarter of the closer token and the slot's half of `db.rwtx`
deposited (the caller keeps a half and a quarter of the closer token: `closedR`'s and the store's,
`store_close`); with the whole right unsynced-or-synced (`caller true`), the side is synced when the
file system does not fail. -/
theorem wr_close (hE : ↑(wrN N) ⊆ E) (s : Bool) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.wtk 1 () ∗
      ghostVar B.clo 1 () ∗ (⌜s = false⌝ ∨ boltWrDef B 1 s) ⊢
    |={E}=> ∃ w : WDb, ▷ wdbOwn B db p sp t0 w ∗ ghostVar B.clo (1 : Qp).half () ∗
      ghostVar B.clo (1 : Qp).half.half () ∗ ghostVar B.wtk (1 : Qp).half () ∗
      ⌜wdbOK w ∧ (s = true → p.cs = none → FsNoErr → wSynced w)⌝ := by
  iintro ⟨#Hinv, Htk, Hclo, Hor⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n, %L, >Ha, >HaM, Hs⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w, Hid⟩
    icases Hid with ⟨Hw, >Hrw, >Hq, >%Hok, >%Hms⟩
    ihave %hsy : ⌜s = true → p.cs = none → FsNoErr → wSynced w⌝ $$ [Ha Hor]
    · icases Hor with (%hs | Hwr)
      · ipureintro; intro h; rw [hs] at h; cases h
      · unfold boltWrDef boltWrK
        icases Hwr with ⟨⟨%k, Hf, %hk⟩, -⟩
        icombine Ha Hf gives %h
        have hnk := agree h
        ipureintro; intro h1; exact Hok.2 (by rw [hnk]; exact hk h1)
    ihave ⟨Hc1, Hc2⟩ := (ghostVar_split_half B.clo 1 ()).1 $$ Hclo
    ihave ⟨Hc2, Hc3⟩ := (ghostVar_split_half B.clo (1 : Qp).half ()).1 $$ Hc2
    ihave ⟨Htk, Htk2⟩ := (ghostVar_split_half B.wtk 1 ()).1 $$ Htk
    imod Hclose $$ [Ha HaM Htk Hc3 Hrw Hq] with -
    · inext; iexists n, L; iframe Ha HaM; iright; iright; iright; ileft
      unfold wrClosed; iframe
    imodintro
    iexists w
    isplitl [Hw]
    · iexact Hw
    isplitl [Hc1]
    · iexact Hc1
    isplitl [Hc2]
    · iexact Hc2
    isplitl [Htk2]
    · iexact Htk2
    ipureintro; exact ⟨Hok.1, hsy⟩
  · unfold wrPend
    icases Hpd with ⟨%q', %k', -, -, Htk', -⟩
    iexfalso; iapply wr_tok_excl B $$ [Htk Htk']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %y, -, -, -, Htk', -⟩
    iexfalso; iapply wr_tok_excl B $$ [Htk Htk']; iframe
  · unfold wrClosed
    icases Hcl with ⟨Htk', -⟩
    iexfalso; iapply wr_tok_excl_half B; isplitl [Htk]
    · iexact Htk
    · iexact Htk'
  · unfold wrSync
    icases Hsy with ⟨%k', -, Hc', -⟩
    iexfalso; iapply wr_clo_excl_q B _ $$ [Hc' Hclo]; iframe

/-- The writer side's half of `db.rwtx` (idle: `null`), taken out. -/
theorem wdbOwn_rwtx (w : WDb) :
    wdbOwn (GF := GF) B db p sp t0 w ⊢ db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∗
      (db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) -∗ wdbOwn B db p sp t0 w) := by
  unfold wdbOwn wdbCore wdbCoreG
  iintro ⟨⟨H1, H2, H3, H4, H5, H6, H7, H8, Hr, Hrest⟩, Hst, Hfl, Hsp, Hrc⟩
  iframe Hr
  iintro Hr
  iframe

/-- **`DB.Sync` takes the idle side** (no lock: the whole right and the closer token exclude a
writer and `Close`): idle to syncing, the whole right's fragment, an eighth of the closer token and a
quarter of `db.rwtx` deposited; `Sync` keeps the rest of the closer token and the other quarter. -/
theorem wr_sync_begin (hE : ↑(wrN N) ⊆ E) (s : Bool) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.clo 1 () ∗ boltWrDef B 1 s ⊢
    |={E}=> ∃ w : WDb, ▷ wdbOwn B db p sp t0 w ∗ ghostVar B.clo (1 : Qp).half () ∗
      ghostVar B.clo (1 : Qp).half.half () ∗ ghostVar B.clo (1 : Qp).half.half.half () ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half.half} (null : Loc) ∗ ⌜wdbOK w⌝ := by
  iintro ⟨#Hinv, Hclo, Hwr⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n, %L, >Ha, >HaM, Hs⟩
  unfold boltWrDef boltWrK boltWmK
  icases Hwr with ⟨⟨%k, Hf, -⟩, ⟨%l, Hfm, -⟩⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w, Hid⟩
    icases Hid with ⟨Hw, >Hrw, >Hq, >%Hok, >%Hms⟩
    ihave ⟨Hc1, Hc2⟩ := (ghostVar_split_half B.clo 1 ()).1 $$ Hclo
    ihave ⟨Hc2, Hc3⟩ := (ghostVar_split_half B.clo (1 : Qp).half ()).1 $$ Hc2
    ihave ⟨Hc3, Hc4⟩ := (ghostVar_split_half B.clo (1 : Qp).half.half ()).1 $$ Hc3
    ihave ⟨Hr1, Hr2⟩ := (typedPointsto_half_split _ (null : Loc) (1 : Qp).half).1 $$ Hrw
    imod Hclose $$ [Ha HaM Hf Hfm Hc4 Hr2 Hq] with -
    · inext; iexists n, L; iframe Ha HaM; iright; iright; iright; iright
      unfold wrSync; iexists k; iframe; try (iexists l; iframe)
    imodintro
    iexists w
    isplitl [Hw]
    · iexact Hw
    isplitl [Hc1]
    · iexact Hc1
    isplitl [Hc2]
    · iexact Hc2
    isplitl [Hc3]
    · iexact Hc3
    isplitl [Hr1]
    · iexact Hr1
    ipureintro; exact Hok.1
  · unfold wrPend
    icases Hpd with ⟨%q', %k', Hf', -⟩
    iexfalso; iapply wr_frag_excl B.wr q' k k' $$ [Hf Hf']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %y, -, Hf', -⟩
    iexfalso; iapply wr_frag_excl B.wr q' k k' $$ [Hf Hf']; iframe
  · unfold wrClosed
    icases Hcl with ⟨-, Hc', -⟩
    iexfalso; iapply wr_clo_excl_q B _ $$ [Hc' Hclo]; iframe
  · unfold wrSync
    icases Hsy with ⟨%k', -, Hc', -⟩
    iexfalso; iapply wr_clo_excl_q B _ $$ [Hc' Hclo]; iframe

omit hos in
/-- Half, a quarter and half of a pointer field are too much. -/
theorem wr_loc_hqh (l : Loc) (a b c : Loc) :
    l ↦{DFrac.own (1 : Qp).half} a ∗ l ↦{DFrac.own (1 : Qp).half.half} b ∗
      l ↦{DFrac.own (1 : Qp).half} c ⊢ (False : IProp GF) := by
  iintro ⟨H1, H2, H3⟩
  icombine H1 H3 gives %h13
  subst h13
  ihave H := (typedPointsto_half_split l a 1).2 $$ [H1 H3]
  · iframe
  ihave %h := wr_locPt_valid2 l a b _ _ $$ [H H2]
  · iframe
  exfalso; revert h
  rw [DFrac.op_own]
  show ¬ ((1 : Qp) + (1 : Qp).half.half).val ≤ 1
  simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind

/-- **`DB.Sync` gives the idle side back**: syncing to idle; on success (`ok`) the count and the
fragment reset to `0` (the side synced when the file system does not fail), on an error raised; the
closer token whole and the whole right back, synced iff `ok`. -/
theorem wr_sync_end (hE : ↑(wrN N) ⊆ E) (ok : Bool) (w : WDb)
    (hw : wdbOK w ∧ (ok = true → p.cs = none → FsNoErr → wSynced w)) :
    inv (wrN N) (wrSlot (GF := GF) B db p sp t0) ∗ ghostVar B.clo (1 : Qp).half () ∗
      ghostVar B.clo (1 : Qp).half.half () ∗ ghostVar B.clo (1 : Qp).half.half.half () ∗
      db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half.half} (null : Loc) ∗ wdbOwn B db p sp t0 w ⊢
    |={E}=> ghostVar B.clo 1 () ∗ boltWrDef B 1 ok := by
  iintro ⟨#Hinv, Hc1, Hc2, Hc3, Hr, Hw⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  unfold wrSlot
  icases Hi with ⟨%n, %L, >Ha, >HaM, Hs⟩
  icases wdbOwn_rwtx B db p sp t0 w $$ Hw with ⟨Hrw, Hw⟩
  icases Hs with (Hid | >Hpd | >Hhd | >Hcl | >Hsy)
  · unfold wrIdle
    imod later_exists_except0 $$ Hid with ⟨%w', Hid⟩
    icases Hid with ⟨-, >Hrw', -⟩
    iexfalso; iapply wr_loc_hqh $$ [Hrw Hr Hrw']; iframe
  · unfold wrPend
    icases Hpd with ⟨%q', %k', -, -, -, Hor, -⟩
    icases Hor with (Hrw' | ⟨%v', Hd'⟩)
    · iexfalso; iapply wr_loc_hqh $$ [Hrw Hr Hrw']; iframe
    · ihave Hw := Hw $$ Hrw
      icases wdbOwn_dsz B db p sp t0 w $$ Hw with ⟨Hd, -⟩
      iexfalso; iapply wr_w64_whole_half $$ [Hd Hd']; iframe
  · unfold wrHeld
    icases Hhd with ⟨%tx, %r, %q', %k', %y, Hrw', -⟩
    iexfalso; iapply wr_loc_hqh $$ [Hrw Hr Hrw']; iframe
  · unfold wrClosed
    icases Hcl with ⟨-, -, Hrw', -⟩
    iexfalso; iapply wr_loc_hqh $$ [Hrw Hr Hrw']; iframe
  · unfold wrSync
    icases Hsy with ⟨%k, Hf, Hc4, Hr', Hq, ⟨%l, Hfm⟩⟩
    ihave Hr := (typedPointsto_half_split _ (null : Loc) (1 : Qp).half).2 $$ [Hr Hr']
    · iframe
    ihave Hw := Hw $$ Hrw
    ihave Hc3 := (ghostVar_split_half B.clo (1 : Qp).half.half ()).2 $$ [Hc3 Hc4]
    · iframe
    ihave Hc2 := (ghostVar_split_half B.clo (1 : Qp).half ()).2 $$ [Hc2 Hc3]
    · iframe
    ihave Hc1 := (ghostVar_split_half B.clo 1 ()).2 $$ [Hc1 Hc2]
    · iframe
    -- the failed remaps' count raised: `Sync` gives the flag back unset
    imod wr_raise B.wm L l 1 $$ HaM Hfm with ⟨HaM, Hfm⟩
    cases ok
    · imod wr_raise B.wr n k 1 $$ Ha Hf with ⟨Ha, Hf⟩
      imod Hclose $$ [Ha HaM Hw Hr Hq] with -
      · inext; iexists n + 1, L + 1; iframe Ha HaM; ileft; unfold wrIdle; iexists w; iframe Hw Hr
        isplitl [Hq]
        · iexact Hq
        · isplitr
          · ipureintro; exact ⟨hw.1, fun h => absurd h (by omega)⟩
          · ipureintro; intro h; omega
      imodintro; iframe Hc1
      unfold boltWrDef boltWrK boltWmK; isplitl [Hf]
      · iexists k + 1; iframe; ipureintro; intro h; cases h
      · iexists l + 1; iframe; ipureintro; intro h; cases h
    · imod wr_reset B.wr n k $$ Ha Hf with ⟨Ha, Hf⟩
      imod Hclose $$ [Ha HaM Hw Hr Hq] with -
      · inext; iexists 0, L + 1; iframe Ha HaM; ileft; unfold wrIdle; iexists w; iframe Hw Hr
        isplitl [Hq]
        · iexact Hq
        · isplitr
          · ipureintro; exact ⟨hw.1, fun _ => hw.2 rfl⟩
          · ipureintro; intro h; omega
      imodintro; iframe Hc1
      unfold boltWrDef boltWrK boltWmK; isplitl [Hf]
      · iexists 0; iframe; ipureintro; intro _; rfl
      · iexists l + 1; iframe; ipureintro; intro h; cases h

/-- **The writer right's names at `Open`** (`openNames`): the count at `1` with its whole fragment
(`Open` gives `boltWr γ 1 false`), the token, `wq` whole. -/
def openWr (B : BNs) : IProp GF :=
  iprop(own B.wr (●F 1 : WrA) ∗ own B.wr (◯F{1} 1 : WrA) ∗ ghostVar B.wtk 1 () ∗
    ghostVar B.wq 1 (((1 : Qp), 0, 0) : Qp × Nat × Nat) ∗ sync.mutexFresh B.rwl ∗
    own B.wm (●F 0 : WrA) ∗ own B.wm (◯F{1} 0 : WrA))

/-- **`Open`'s writer phase**: the slot made, idle at `1`; the token (for `rwlock`'s resource) and
the whole writer right, unsynced. -/
theorem wr_slot_init (w : WDb) (hw : wdbOK w) (hms : w.ms ≠ none) :
    openWr (GF := GF) B ∗ db.[DB, go!"rwtx"] ↦{DFrac.own (1 : Qp).half} (null : Loc) ∗
      wdbOwn B db p sp t0 w ⊢
    |={E}=> inv (wrN N) (wrSlot B db p sp t0) ∗ ghostVar B.wtk 1 () ∗ boltWrDef B 1 false true ∗
      sync.mutexFresh B.rwl := by
  unfold openWr
  iintro ⟨⟨Ha, Hf, Htk, Hq, Hmf, HaM, Hfm⟩, Hrw, Hw⟩
  imod inv_alloc (wrN N) E (wrSlot (GF := GF) B db p sp t0) $$ [Ha HaM Hq Hrw Hw] with #Hinv
  · inext; unfold wrSlot; iexists 1, 0; iframe Ha HaM; ileft; unfold wrIdle; iexists w; iframe Hw Hrw
    isplitl [Hq]
    · iexists _; iexact Hq
    · isplitr
      · ipureintro; exact ⟨hw, fun h => absurd h (by omega)⟩
      · ipureintro; intro _; exact hms
  imodintro; iframe Hinv Htk Hmf
  unfold boltWrDef boltWrK boltWmK; isplitl [Hf]
  · iexists 1; iframe; ipureintro; intro h; cases h
  · iexists 0; iframe; ipureintro; intro _; rfl

end lemmas

end wrslot

end bbolt
end EtcdGrove
end Perennial

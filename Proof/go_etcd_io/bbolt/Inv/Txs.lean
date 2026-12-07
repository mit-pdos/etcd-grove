/-
The transactions' invariant (U0a of `notes/bbolt-proof-plan.md`; design §3.7): `txsInv`, the
registry of transactions with, per live transaction, the anchor of `txDB` (a quarter of
`tx.db`), its statistics (the atomics' cell), and its exclusive part (`txExcl`) or the token of
its being checked out.

A holder of `boltTx 1` takes `txExcl` out by swapping in `ghostVar r.n.ex 1`; holders of
fractions use only `tx.stats`, through atomic operations on the invariant (`txs_stats_atomic`). At
close the statistics come out (`txDone`) and the entry turns `done`.

The agreed state of a transaction (`boltTx`'s `ghostVar r.n.v`, half of it in `txExcl`) is a
`TxViewC` (a countable encoding of `TxView`, whose `gen` is a function: U0a deviation) and a
`TxX` (a reader's view, meta copy and registry key, or a writer's `WX`).
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Shape
public import Proof.go_etcd_io.bbolt.Model.WOps
public import Perennial.Proof.ThreadPool
public import Proof.go_etcd_io.bbolt.Inv.State

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section txx
variable [GooseExts]

/-- A countable encoding of a `TxView`: `rw`, `base`, `cur`, and the generations as a finite map
(absent names at `0`). -/
abbrev TxViewC := Bool × Data × Data × GMap GoString Nat

/-- The view a `TxViewC` encodes. -/
def TxView.ofC (c : TxViewC) : TxView :=
  { rw := c.1, base := c.2.1, cur := c.2.2.1, gen := fun n => (c.2.2.2 !! n).getD 0 }

/-- A transaction's private state: a reader's view, meta copy and registry key; or a writer's
records. -/
inductive TxX where
  | rd (v : View) (mv : Meta) (k : Nat)
  | wr (X : WX)

instance TxX.countable : Pos.Countable TxX :=
  countableOfLeftInverse
    (fun x => match x with | .rd v mv k => Sum.inl (v, mv, k) | .wr X => Sum.inr X)
    (fun s => match s with | .inl (v, mv, k) => .rd v mv k | .inr X => .wr X)
    (fun x => by cases x <;> rfl)

/-- A reader's handle: its bucket's name and header (`b ↪[r.n.rbk]□`). -/
abbrev RHandle := GoString × InBucket

end txx

section txs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The transaction's view is `v`** (persistent, agreeing): its registry's entry at the fixed
key `null`, for both kinds (maintainer R's U6g item 2 for readers; U6w, the review's F2, for
writers: two fragments agree, so a cursor's, a handle's or a slice's view is the writer's current
`X.v` on a later call). A writer's base view, minted at `beginRWTx`; its re-based views (a remap
in `Commit`) are `viewBase`. -/
def viewOf (r : TxReg) (v : View) : IProp GF :=
  iprop(null ↪[r.n.vw]□ v)

/-- **A writer's registration carries the synced mark of its view's version** (W3; `emp` for a
reader): `beginRWTx` mints it, the committed state being idle at that version (`bMeta_syncedB`), so
that the backend's crash record made from a fresh write transaction (C-I1's `dbCrashKeep_new`, which
opens no invariant) knows no commit to that version is still in flight. -/
def regX (B : BNs) (r : TxReg) : IProp GF :=
  if r.rw then iprop(∃ v : View, viewOf r v ∗ syncedB B v.txid) else iprop(emp)

instance regX_persistent (B : BNs) (r : TxReg) : Persistent (regX (GF := GF) B r) := by
  unfold regX viewOf; split <;> infer_instance

instance regX_timeless (B : BNs) (r : TxReg) : Timeless (regX (GF := GF) B r) := by
  unfold regX viewOf; split <;> infer_instance

/-- `tx` is registered in `B`'s transactions as `r` (persistent, timeless), with `regX`. -/
def reg (tx : Loc) (B : BNs) (r : TxReg) : IProp GF := iprop(tx ↪[B.txs]□ r ∗ regX B r)

/-- A registration's `regX`. -/
theorem reg_regX (tx : Loc) (B : BNs) (r : TxReg) : reg (GF := GF) tx B r ⊢ regX B r := by
  unfold reg; iintro ⟨-, #H⟩; iexact H

/-- A writer's `regX`: the synced mark at its view's version. -/
theorem regX_rw (B : BNs) (r : TxReg) (h : r.rw = true) :
    regX (GF := GF) B r ⊢ ∃ v : View, viewOf r v ∗ syncedB B v.txid := by
  unfold regX; rw [if_pos h]

/-- A reader's `regX`. -/
theorem regX_ro (B : BNs) (r : TxReg) (h : r.rw = false) : ⊢ regX (GF := GF) B r := by
  unfold regX; rw [h]; iempintro

/-- The store's writer state of a live writer on the view `v`, of the committed state `C`, before
its publish, its view lent. -/
def wLive (v : View) (C : CommitSt) : WSt := (some v, some (C.txid + 1), false, true)

/-- **The writer's meta copy is the committed meta's** (batch 44.4, U10g's `wMetaOK`): magic,
version and page size (`writeMeta`'s `metaValid`, `commitStep_commit`'s page size), the high-water
mark and the synced freelist page the committed state's (`beginRWTx` copies the current meta and
bumps the txid; nothing before `Commit`'s spill writes `tx.meta`). -/
def metaCopyOK (mv : Meta) (C : CommitSt) : Prop :=
  mv.magic'.toNat = boltMagic ∧ mv.version'.toNat = boltVersion ∧ mv.pageSize'.toNat = 4096 ∧
    mv.pgid'.toNat = C.hwm ∧ metaFlpg mv = C.flpg

/-- **A transaction's exclusive part** (design §3.7): half of its agreed state, half of its
`done` flag, and
- a writer's: `rwlock` locked, the writer side's half of the closed flag (`rwR`'s idle branch
  holds it), its database side (`wdbLive` with `wdbOK`, the store's writer state live on its base
  view `X.v`, unpublished: `wLive`; mapped at the view's base, the view the committed state
  `w.C`'s, batch 34), its page tokens, the records agreeing with the freelist (`flViewU`), and
  (batches 43.1, 44.4) the meta copy the committed meta's (`metaCopyOK`) and the committed tree
  well-formed (`treeOK`);
- a reader's: `mmaplock` read-locked, the pool loan (for `loan`), its `statlock` token, its
  registry entry in the store (session S4: half of it, with the reader's recorded synced freelist
  page `fx`; the other half is the reader's, `rdx`). -/
def txExcl (B : BNs) (p : BFile) (sp : Loc) (t0 : Nat) (tx : Loc) (r : TxReg) : IProp GF :=
  iprop(∃ (c : TxViewC) (x : TxX), ghostVar r.n.v (1 : Qp).half (c, x) ∗
    ghostVar r.n.done (1 : Qp).half false ∗
    match x with
    | .wr X => iprop(sync.ownMutex r.db.[DB, go!"rwlock"] ∗ ghostVar B.cls (1 : Qp).half false ∗
        ∃ (w : WDb) (extra : GMap Nat Unit),
          wdbLive B r.db p sp t0 tx (wLive X.v w.C) w ∗ txShape r.n.pg X extra ∗
          ⌜wdbOK w ∧ w.ms = some (X.v.base, mapLen w.ms) ∧ X.v = View.ofC X.v.base w.C ∧
            flViewU X w.fl ∧ metaCopyOK X.t.mv w.C ∧ treeOK w.C⌝)
    | .rd v _ k => iprop(sync.ownRWMutexRLocked r.db.[DB, go!"mmaplock"] (Pm B r.db) ∗
        (if r.src = .loan then threadPool.ownThreadLoan B.pool else emp) ∗
        sync.ownRWMutex r.db.[DB, go!"statlock"] (Ps sp) ∗
        ∃ fx, k ↪[B.rds]{DFrac.own (1 : Qp).half} (⟨v, fx⟩ : RdInfo)))

/-- **A writer's view registry** `γ` (batch 37.3, maintainer 11): its authority, every entry's
persistent fragment, and every entry the same view up to its base (`{v0 with base := u.base}`),
at its key but the fixed key `null` (U6w, F2: the writer's base view there, `viewOf`), so that a
remap finds or inserts the view at the new base (`Mmap/RemapGaps.wtxCore_viewOf_rebase`). -/
def vwOwn (γ : GName) : IProp GF :=
  iprop(∃ (V : GMap Loc View) (v0 : View), ghostMapAuth γ 1 V ∗
    ([∗map] k ↦ u ∈ V, k ↪[γ]□ u) ∗
    ⌜∀ k u, V !! k = some u → u = { v0 with base := u.base } ∧ (k ≠ null → u.base = k)⌝)

/-- A transaction's registries' authorities kept in its entry: a reader's handle registry (the
auth; the handles' fragments are persistent), a writer's view registry (`vwOwn`, batch 37.3). -/
def readerHandles (r : TxReg) : IProp GF :=
  if r.rw then vwOwn r.n.vw else iprop(∃ H : GMap Loc RHandle, ghostMapAuth r.n.rbk 1 H)

/-- One transaction's entry: while live, the quarter of `tx.db` (`txDB`'s anchor), its
statistics and its exclusive part or the checked-out token; once done, the token (so that no
holder of a fraction remains) and the statistics read-only (batch 17: no share of `tx.db`, which
`Tx.close` sets to nil with a plain store, outside the invariant) and (R6) a writer's loan ledger,
whose callers swap their halves for their bytes (`putLoan_done`). A registered entry excludes a
new registration's whole `tx.db` (live) or whole `tx.stats` (done). -/
def txEntry (B : BNs) (p : BFile) (sp : Loc) (t0 : Nat) (tx : Loc) (r : TxReg) : IProp GF :=
  iprop((tx.[Tx, go!"db"] ↦{DFrac.own (1 : Qp).half.half} r.db ∗
      ghostVar r.n.done (1 : Qp).half false ∗ (∃ s : TxStats, tx.[Tx, go!"stats"] ↦ s) ∗
      (txExcl B p sp t0 tx r ∨ ghostVar r.n.ex 1 ()) ∗ readerHandles r) ∨
    (ghostVar r.n.done (1 : Qp).half true ∗ ghostVar r.n.ex 1 () ∗
      (∃ s : TxStats, tx.[Tx, go!"stats"] ↦□ s) ∗
      (if r.rw then loansBack r.n.loan else iprop(emp))))

/-- **The transactions' invariant** (design §3.7). -/
def txsInv (B : BNs) (p : BFile) (sp : Loc) (t0 : Nat) : IProp GF :=
  iprop(∃ M : GMap Loc TxReg, ghostMapAuth B.txs 1 M ∗
    [∗map] tx ↦ r ∈ M, txEntry B p sp t0 tx r)

/-! ## Lemma statements (U5), fancy updates at `txsN N` -/

private instance txX_inhabited_i : Inhabited TxX := ⟨TxX.rd default (zeroValDef) 0⟩

private instance reg_persistent_txs_i (tx : Loc) (B : BNs) (r : TxReg) :
    Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance

open Iris.ProofMode in
/-- Two points-tos of one pointer field: their fractions are valid together. -/
private theorem locPt_valid2_i (l : Loc) (v1 v2 : Loc) (dq1 dq2 : DFrac) :
    l ↦{dq1} v1 ∗ l ↦{dq2} v2 ⊢ (⌜✓ (dq1 • dq2)⌝ : IProp GF) := by
  iintro ⟨H1, H2⟩
  ihave H1 := typedPointsto_split l v1 dq1 $$ H1
  ihave H2 := typedPointsto_split l v2 dq2 $$ H2
  rw [typedPointstoDef_heap]
  rw [typedPointstoDef_heap]
  icombine H1 H2 gives %h
  ipureintro; exact h.1

omit hos in
open Iris.ProofMode in
/-- A `w64` owned whole is no read-only one. -/
private theorem w64_own_discard_false_i (l : Loc) (v w : w64) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ∗ typedPointsto l w DFrac.discard ⊢ False := by
  have first : ∀ (x : w64) (dq : DFrac), ∃ b : w8,
      typedPointsto (GF := GF) l x dq ⊢ heapPointsto l dq (LitV (LitByte b)) := fun x dq => by
    cases h : natBytes 8 x.toNat with
    | nil => have := natBytes_length 8 x.toNat; rw [h] at this; simp at this
    | cons b bs =>
      refine ⟨b, (typedPointsto_split l x dq).trans ?_⟩
      rw [typedPointstoDef_w64, h]
      exact sep_elim_left
  obtain ⟨b1, k1⟩ := first v (DFrac.own 1)
  obtain ⟨b2, k2⟩ := first w DFrac.discard
  iintro ⟨H1, H2⟩
  ihave H1 := k1 $$ H1
  ihave H2 := k2 $$ H2
  icombine H1 H2 gives %Hc
  have h := DFrac.valid_own_op_discard.1 Hc.1
  exact absurd h (by simp)

omit hos in
open Iris.ProofMode in
/-- **Statistics owned whole are no read-only ones** (their `PageCount` field). -/
theorem txStats_own_discard_false (l : Loc) (s s' : TxStats) :
    typedPointsto (GF := GF) l s (DFrac.own 1) ∗ typedPointsto l s' DFrac.discard ⊢ False := by
  iintro ⟨H1, H2⟩
  iStructNamed H1
  irename PageCount => P1
  iStructNamed H2
  iapply w64_own_discard_false_i $$ [P1 PageCount]
  iframe

private theorem qp_one_add_not_le_i (q : Qp) : ¬ ((1 : Qp) + q ≤ 1) := by
  rw [Qp.le_iff, Qp.val_add, Qp.val_one]; have := q.2; grind

private theorem qp_add_one_not_le_i (q : Qp) : ¬ (q + (1 : Qp) ≤ 1) := by
  rw [Qp.le_iff, Qp.val_add, Qp.val_one]; have := q.2; grind

private theorem qp_three_halves_i (q : Qp) :
    ¬ ((1 : Qp).half + (1 : Qp).half + (1 : Qp).half ≤ 1) := by
  rw [Qp.le_iff]; simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind

section lemmas
variable (B : BNs) (N : Namespace) (p : BFile) (sp : Loc) (t0 : Nat) (E : CoPset)
  (hE : ↑(txsN N) ⊆ E)
include hE

open Iris.ProofMode in
/-- Open `txsInv` at a registered transaction's entry. -/
private theorem txs_open_i (tx : Loc) (r : TxReg) :
    inv (txsN N) (txsInv (GF := GF) B p sp t0) ∗ reg tx B r ⊢
    |={E, E \ ↑(txsN N)}=> ▷ txEntry B p sp t0 tx r ∗
      (▷ txEntry B p sp t0 tx r ={E \ ↑(txsN N), E}=∗ True) := by
  iintro ⟨#Hinv, #Hreg⟩
  iinv Hinv with Hi Hclose
  unfold txsInv
  icases Hi with ⟨%M, >Hauth, Hm⟩
  unfold reg
  icases Hreg with ⟨#Hreg, -⟩
  icombine Hauth Hreg gives %Hlk
  ihave Hm := (later_mono (BigSepM.bigSepM_lookup_acc (Φ := fun tx r => txEntry (GF := GF) B p sp t0 tx r) Hlk).1) $$ Hm
  icases Hm with ⟨He, Hback⟩
  imodintro
  iframe He
  iintro He
  imod Hclose $$ [Hauth Hback He] with -
  · inext
    iexists M
    iframe Hauth
    iapply Hback $$ He
  imodintro; itrivial


open Iris.ProofMode in
/-- **Register a new transaction** `tx` (its names `r.n` allocated by the caller, which keeps
their `ex` token): with all of `tx.db` (so that `tx` is not yet registered: every entry holds a
quarter), its statistics and its exclusive part; it gets its registration and `tx.db` at `¾`. -/
theorem txs_register (tx : Loc) (r : TxReg) (s : TxStats) :
    inv (txsN N) (txsInv (GF := GF) B p sp t0) ∗
      tx.[Tx, go!"db"] ↦ r.db ∗ tx.[Tx, go!"stats"] ↦ s ∗
      txExcl B p sp t0 tx r ∗ ghostVar r.n.done (1 : Qp).half false ∗ readerHandles r ∗
      regX B r ⊢
    |={E}=> reg tx B r ∗
      tx.[Tx, go!"db"] ↦{DFrac.own ((1 : Qp).half + (1 : Qp).half.half)} r.db := by
  iintro ⟨#Hinv, Hdb, Hst, Hx, Hd, Hrh, #HrX⟩
  iinv Hinv with Hi Hclose
  unfold txsInv
  icases Hi with ⟨%M, >Hauth, Hm⟩
  cases hlk : M.lookup tx with
  | some r' =>
    ihave Hm := (later_mono (BigSepM.bigSepM_lookup_acc (Φ := fun tx r => txEntry (GF := GF) B p sp t0 tx r) hlk).1) $$ Hm
    icases Hm with ⟨He, -⟩
    unfold txEntry
    icases He with (⟨>Hdb', -⟩ | ⟨-, -, >Hst', -⟩)
    · ihave %h := locPt_valid2_i _ _ _ _ _ $$ [Hdb Hdb']
      · iframe Hdb Hdb'
      exfalso
      revert h
      rw [DFrac.op_own]
      show ¬ ((1 : Qp) + (1 : Qp).half.half).val ≤ 1
      simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind
    · icases Hst' with ⟨%s', Hst'⟩
      iexfalso
      iapply txStats_own_discard_false $$ [Hst Hst']
      iframe
  | none =>
    have h1 : (1 : Qp) = ((1 : Qp).half + (1 : Qp).half.half) + (1 : Qp).half.half :=
      Subtype.ext (by simp only [Qp.val_add, Qp.val_half, Qp.val_one]; grind)
    have hs := typedPointsto_frac_add (GF := GF) (tx.[Tx, go!"db"]) r.db
      ((1 : Qp).half + (1 : Qp).half.half) (1 : Qp).half.half
    rw [← h1] at hs
    ihave ⟨Hdb, Hdb4⟩ := hs.1 $$ Hdb
    imod (ghost_map_insert_persist tx r hlk) $$ Hauth with ⟨Hauth, #Hreg⟩
    imod Hclose $$ [Hauth Hm Hdb4 Hst Hx Hd Hrh] with -
    · inext
      iexists (M.insert tx r)
      iframe Hauth
      iapply (BigSepM.bigSepM_insert (Φ := fun tx r => txEntry (GF := GF) B p sp t0 tx r) hlk).2
      iframe Hm
      unfold txEntry
      ileft
      iframe Hdb4 Hd Hx Hrh
      iexists s; iexact Hst
    imodintro
    iframe Hdb
    unfold reg; iframe Hreg HrX

open Iris.ProofMode in
/-- The holder of the whole `ex` token takes the exclusive part out (under a later: it is not
timeless). -/
theorem txExcl_take (tx : Loc) (r : TxReg) :
    inv (txsN N) (txsInv (GF := GF) B p sp t0) ∗ reg tx B r ∗ ghostVar r.n.ex 1 () ⊢
    |={E}=> ▷ txExcl B p sp t0 tx r := by
  iintro ⟨#Hinv, #Hreg, Hex⟩
  imod txs_open_i B N p sp t0 E hE tx r $$ [] with ⟨He, Hcl⟩
  · iframe Hinv Hreg
  unfold txEntry
  icases He with (⟨Hdb, Hdone, Hst, (Hx | >Hex'), Hrh⟩ | ⟨>Hdone, >Hex', -⟩)
  · imod Hcl $$ [Hdb Hdone Hst Hex Hrh] with -
    · inext; ileft; iframe Hdb Hdone Hst Hrh
      iright; iexact Hex
    imodintro; iexact Hx
  · icombine Hex Hex' gives %h
    exact absurd h.1 (by rw [Qp.le_iff]; simp; grind)
  · icombine Hex Hex' gives %h
    exact absurd h.1 (by rw [Qp.le_iff]; simp; grind)

open Iris.ProofMode in
/-- The exclusive part goes back, for the whole `ex` token. -/
theorem txExcl_put (tx : Loc) (r : TxReg) :
    inv (txsN N) (txsInv (GF := GF) B p sp t0) ∗ reg tx B r ∗ txExcl B p sp t0 tx r ⊢
    |={E}=> ghostVar r.n.ex 1 () := by
  iintro ⟨#Hinv, #Hreg, Hx⟩
  imod txs_open_i B N p sp t0 E hE tx r $$ [] with ⟨He, Hcl⟩
  · iframe Hinv Hreg
  unfold txEntry
  icases He with (⟨Hdb, >Hdone, Hst, (Hx' | >Hex), Hrh⟩ | ⟨>Hdone, >Hex, -⟩)
  · iunfold txExcl at Hx
    icases Hx with ⟨%c, %x, Hv, Hd1, Hrest⟩
    icombine Hdone Hd1 as Hd
    iunfold txExcl at Hx'
    icases Hx' with ⟨%c', %x', -, >Hd2, -⟩
    icombine Hd Hd2 gives %h
    exact absurd h.1 (by rw [Qp.le_iff]; simp; grind)
  · imod Hcl $$ [Hdb Hdone Hst Hx Hrh] with -
    · inext; ileft; iframe Hdb Hdone Hst Hrh
      ileft; iexact Hx
    imodintro; iexact Hex
  · iunfold txExcl at Hx
    icases Hx with ⟨%c, %x, Hv, Hd1, Hrest⟩
    icombine Hdone Hd1 gives %h
    exact absurd h.2 (by decide)

open Iris.ProofMode in
/-- **Close**: with the exclusive part's `done` half (the exclusive part's other contents given
back, its `ex` token in the invariant), the entry turns done; its quarter of `tx.db` comes out
and the statistics stay read-only (batch 17). -/
theorem txs_close (tx : Loc) (r : TxReg) :
    inv (txsN N) (txsInv (GF := GF) B p sp t0) ∗ reg tx B r ∗
      ghostVar r.n.done (1 : Qp).half false ∗ (if r.rw then loanAuth r.n.loan 1 else iprop(emp)) ⊢
    |={E}=> tx.[Tx, go!"db"] ↦{DFrac.own (1 : Qp).half.half} r.db ∗
      (∃ s : TxStats, tx.[Tx, go!"stats"] ↦□ s) ∗ ghostVar r.n.done (1 : Qp).half true := by
  iintro ⟨#Hinv, #Hreg, Hd, Hln⟩
  ihave Hln : (if r.rw then loansBack (GF := GF) r.n.loan else iprop(emp)) $$ [Hln]
  · cases r.rw
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hln
    · simp only [↓reduceIte]
      iapply loanAuth_back $$ Hln
  imod txs_open_i B N p sp t0 E hE tx r $$ [] with ⟨He, Hcl⟩
  · iframe Hinv Hreg
  unfold txEntry
  icases He with (⟨>Hdb, >Hdone, >Hst, (Hx | >Hex), -⟩ | ⟨>Hdone, >Hex', -⟩)
  · icombine Hdone Hd as Hd'
    iunfold txExcl at Hx
    icases Hx with ⟨%c', %x', -, >Hd2, -⟩
    icombine Hd' Hd2 gives %h
    exact absurd h.1 (by rw [Qp.le_iff]; simp; grind)
  · ihave Hu := ghostVar_update_halves true r.n.done _ _ $$ Hdone Hd
    imod Hu
    icases Hu with ⟨Hdone, Hd⟩
    icases Hst with ⟨%s, Hst⟩
    imod (typedPointsto_dfractional (GF := GF) _ s).dfractional_persist _ $$ Hst with #Hst
    imod Hcl $$ [Hdone Hex Hln] with -
    · inext; iright; iframe Hdone Hex Hln; iexists s; iexact Hst
    imodintro; iframe Hdb Hd; iexists s; iexact Hst
  · icombine Hd Hdone gives %h
    exact absurd h.2 (by decide)

open Iris.ProofMode in
/-- **The statistics of a live transaction**, for an atomic access by a holder of a fraction of
its `ex` token. -/
theorem txs_stats_atomic (tx : Loc) (r : TxReg) (q : Qp) :
    inv (txsN N) (txsInv (GF := GF) B p sp t0) ∗ reg tx B r ∗ ghostVar r.n.ex q () ⊢
    |={E, E \ ↑(txsN N)}=> ∃ s : TxStats, tx.[Tx, go!"stats"] ↦ s ∗
      (∀ s' : TxStats, tx.[Tx, go!"stats"] ↦ s' ={E \ ↑(txsN N), E}=∗ ghostVar r.n.ex q ()) := by
  iintro ⟨#Hinv, #Hreg, Hex⟩
  imod txs_open_i B N p sp t0 E hE tx r $$ [] with ⟨He, Hcl⟩
  · iframe Hinv Hreg
  unfold txEntry
  icases He with (⟨Hdb, Hdone, >Hst, Hx, Hrh⟩ | ⟨>Hdone, >Hex', -⟩)
  · icases Hst with ⟨%s, Hst⟩
    imodintro
    iexists s
    iframe Hst
    iintro %s' Hst
    imod Hcl $$ [Hdb Hdone Hst Hx Hrh] with -
    · inext; ileft; iframe Hdb Hdone Hx Hrh
      iexists s'; iexact Hst
    imodintro; iexact Hex
  · icombine Hex Hex' gives %h
    exact absurd h.1 (by rw [Qp.le_iff]; simp; have := q.2; grind)

end lemmas

end txs

end bbolt
end EtcdGrove
end Perennial

/-
The public writer cursor triples' (U6z, `notes/bbolt-proof-plan.md`, "Writer reads at a fraction")
frame: a writer's `boltTx`/`boltCur` at a fraction `q` opened into the internal writer cursor specs'
resources (`wtxWQ`, the cursor's stack with its persistent part, `wCurAt`) with the bucket's facts
(`wCurCtx`, its entries the cursor's `es`), and closed at a new position (`wrCur_open`); a move's
result as the public `curAt` (`wEntKV_curAt`).
-/
module

public import Proof.go_etcd_io.bbolt.Read.WCur
public import Proof.go_etcd_io.bbolt.Read.PubWBkt
public import Proof.go_etcd_io.bbolt.Read.TxBytes
public import Spec.go_etcd_io.bbolt.Api
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section pubWCur
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- The writer's heap facts (`heapOK`), out of `wtxWQ`. -/
theorem wtxWQ_heapOK (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) :
    wtxWQ (GF := GF) K tx r m q X ⊢ wtxWQ K tx r m q X ∗ ⌜heapOK (GF := GF) tx X⌝ := by
  unfold wtxWQ wtxCoreQ
  iintro ⟨⟨Hpkg, Hcore, %Hr, Hreg, Hh, Hrest⟩, Hcells, Hmap⟩
  ihave %Hok := wtxHeap_heapOK tx (DFrac.own q) X $$ Hh
  isplitl
  · iframe; ipureintro; exact Hr
  · ipureintro; exact Hok

/-- **The writer's `tx.db` field** (non-nil: the database's) out of `wtxWQ`, and back. -/
theorem wtxWQ_db_acc (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) :
    wtxWQ (GF := GF) K tx r m q X ⊢ tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db ∗ ⌜K.db ≠ null⌝ ∗
      (tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db -∗ wtxWQ K tx r m q X) := by
  unfold wtxWQ wtxCoreQ
  iintro ⟨⟨#Hpkg, #Hcore, %Hc, #Hreg, Hheap, Hfills, Hbk, Hnl, Hdb, Hvo, Hst, Hln⟩, Hvc, Hmap⟩
  have hdb : r.db = K.db := Hc.1
  rw [hdb]
  ihave #Hcore' : isBoltCoreP K.B K.N K.db K.p K.sp K.t0 $$ []
  · unfold BC.core; iexact Hcore
  unfold isBoltCoreP
  icases Hcore' with ⟨-, -, %Ht0, -⟩
  iframe Hdb
  isplitr
  · ipureintro; exact Ht0.2.1
  iintro Hdb
  rw [← hdb]
  iframe; iframe #
  ipureintro; exact ⟨rfl, Hc.2⟩

/-- **The root bucket's `tx` field and the writer's `tx.db`** (B3: a root cursor's moves read
`c.bucket.tx.db`), out of `wtxWQ` together and back. -/
theorem wtxWQ_root_tx_db (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX)
    (R : BRec) (hb : X.t.bs !! X.rl = some R) (hok : heapOK (GF := GF) tx X) :
    wtxWQ (GF := GF) K tx r m q X ⊢ X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} tx ∗
      tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db ∗ ⌜K.db ≠ null⌝ ∗
      (X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} tx -∗ tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db -∗
        wtxWQ K tx r m q X) := by
  have htx : R.bv.tx' = tx := (hok.2.2.1 X.rl R hb).1
  have he : X.rl = R.bv.tx'.[Tx, go!"root"] := by rw [htx]; exact hok.1
  unfold wtxWQ wtxCoreQ
  iintro ⟨⟨#Hpkg, #Hcore, %Hc, #Hreg, Hheap, Hfills, Hbk, Hnl, Hdb, Hvo, Hst, Hln⟩, Hvc, Hmap⟩
  icases wtxHeap_bkt_obj_acc tx (DFrac.own q) X X.rl R (bobjs_bkt X.t X.rl R hb) $$ Hheap
    with ⟨Ho, Hhback⟩
  isimp only [objOwn] at Ho
  icases Ho with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩
  rw [if_pos he]
  ihave H2 : X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} tx $$ [H2]
  · rw [← htx]; iexact H2
  have hdb : r.db = K.db := Hc.1
  rw [hdb]
  ihave #Hcore' : isBoltCoreP K.B K.N K.db K.p K.sp K.t0 $$ []
  · unfold BC.core; iexact Hcore
  unfold isBoltCoreP
  icases Hcore' with ⟨-, -, %Ht0, -⟩
  iframe H2 Hdb
  isplitr
  · ipureintro; exact Ht0.2.1
  iintro H2 Hdb
  ihave H2 : X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} R.bv.tx' $$ [H2]
  · rw [htx]; iexact H2
  ihave Hheap := Hhback $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10]
  · isimp only [objOwn]; rw [if_pos he]; iframe
  rw [← hdb]
  iframe; iframe #
  ipureintro; exact ⟨rfl, Hc.2⟩

/-- **The root bucket's `tx` field and the statistics token** (B3: `Tx.Cursor` on a writer, its
`Bucket.Cursor`), out of `wtxWQ` together with the core and the registration, and back. -/
theorem wtxWQ_root_tx_stats (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX)
    (R : BRec) (hb : X.t.bs !! X.rl = some R) (hok : heapOK (GF := GF) tx X) :
    wtxWQ (GF := GF) K tx r m q X ⊢ K.core ∗ reg tx K.B r ∗
      X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} tx ∗ statsTok r m q ∗
      (X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} tx -∗ statsTok r m q -∗ wtxWQ K tx r m q X) := by
  have htx : R.bv.tx' = tx := (hok.2.2.1 X.rl R hb).1
  have he : X.rl = R.bv.tx'.[Tx, go!"root"] := by rw [htx]; exact hok.1
  unfold wtxWQ wtxCoreQ
  iintro ⟨⟨#Hpkg, #Hcore, %Hc, #Hreg, Hheap, Hfills, Hbk, Hnl, Hdb, Hvo, Hst, Hln⟩, Hvc, Hmap⟩
  icases wtxHeap_bkt_obj_acc tx (DFrac.own q) X X.rl R (bobjs_bkt X.t X.rl R hb) $$ Hheap
    with ⟨Ho, Hhback⟩
  isimp only [objOwn] at Ho
  icases Ho with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩
  rw [if_pos he]
  ihave H2 : X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} tx $$ [H2]
  · rw [← htx]; iexact H2
  iframe H2 Hst
  iframe #
  iintro H2 Hst
  ihave H2 : X.rl.[Bucket, go!"tx"] ↦{DFrac.own q} R.bv.tx' $$ [H2]
  · rw [htx]; iexact H2
  ihave Hheap := Hhback $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10]
  · isimp only [objOwn]; rw [if_pos he]; iframe
  iframe; iframe #
  ipureintro; exact Hc

/-- **A writer cursor's bucket's `tx` field and the writer's `tx.db`** (`Cursor`'s public moves'
`Assert`): a top-level bucket's persistent field, or the root's at `q` (`wtxWQ_root_tx_db`). -/
theorem wtxWQ_cur_tx_db (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) (S : CurB)
    (b : Loc) (rt : Nat) (hc : wCurCtx X S b rt) (hok : heapOK (GF := GF) tx X) :
    wtxWQ (GF := GF) K tx r m q X ⊢ ∃ dq : DFrac, b.[Bucket, go!"tx"] ↦{dq} tx ∗
      tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db ∗ ⌜K.db ≠ null⌝ ∗
      (b.[Bucket, go!"tx"] ↦{dq} tx -∗ tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db -∗
        wtxWQ K tx r m q X) := by
  cases S with
  | bkt n =>
    obtain ⟨C, hC⟩ := PubW.bktLoc_rec X hc.1 n b hc.2.1
    iintro Hw
    icases wtxWQ_child_tx K tx r m q X b C hC (wCurCtx_bkt_ne hc) hok $$ Hw with ⟨Hw, #Hbtx⟩
    icases wtxWQ_db_acc K tx r m q X $$ Hw with ⟨Hdb, %Hdbn, Hwdb⟩
    iexists DFrac.discard
    iframe Hdb
    isplitl []
    · iexact Hbtx
    isplitr
    · ipureintro; exact Hdbn
    iintro - Hdb
    iapply Hwdb $$ Hdb
  | root =>
    have hrl : b = X.rl := hc.2.1
    subst hrl
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 hc.1.1.2.2.2.2.1
    iintro Hw
    icases wtxWQ_root_tx_db K tx r m q X R hR hok $$ Hw with ⟨Htx, Hdb, %Hn, Hback⟩
    iexists DFrac.own q
    iframe
    ipureintro; exact Hn

/-- **A writer's transaction and cursor at `q`, opened** (the public writer cursor triples' frame):
the writer's `wtxWQ`, the cursor's stack at `wCurAt … pos` (in the bucket's mode) with its persistent
part, the bucket's facts (`S`: a handle's top-level bucket, or the root, B3), the registration and
view (for `curAt`); closed at any new position of the same bucket. `hD1` is `gensOK`'s third clause
(maintainer 14); the cursor's facts are `wtxFrac`'s (`wrCurFacts`). -/
theorem wrCur_open (B : BNs) (N : Namespace) (tx c : Loc) (q : Qp) (T : TxView)
    (es : List BoltEnt) (pos : Option Nat) (hrw : T.rw = true)
    (hD1 : ∀ X : WX, gensOK T X →
      ∀ b n, X.handles !! b = some (n, T.gen n) → bktLoc X n = some b)
 :
    boltTxDef (GF := GF) B N tx q T ∗ boltCurDef B tx c T es pos ⊢
    ∃ (K : BC) (r : TxReg) (X : WX) (S : CurB) (b : Loc) (rt : Nat) (stk : GoSlice)
      (els : List elemRef) (nl : Loc → Option (Loc × Nat)) (ipg : List w8),
      wtxWQ K tx r true q X ∗ c ↦ Cursor.mk b stk ∗ stk ↦* els ∗
      ownSliceCap elemRef stk (DFrac.own 1) ∗ wStkOwn r nl X.v rt ipg els ∗
      reg tx B r ∗ viewOf r X.v ∗
      ⌜wCurCtx X S b rt ∧ es = wEs X S ∧ wCurAt S.isRoot nl X.v es b rt ipg els pos⌝ ∗
      (∀ (stk' : GoSlice) (els' : List elemRef) (nl' : Loc → Option (Loc × Nat))
          (ipg' : List w8) (pos' : Option Nat),
        wtxWQ K tx r true q X -∗ c ↦ Cursor.mk b stk' -∗ stk' ↦* els' -∗
        ownSliceCap elemRef stk' (DFrac.own 1) -∗
        wStkOwn r nl' X.v rt ipg' els' -∗
        ⌜wCurAt S.isRoot nl' X.v es b rt ipg' els' pos'⌝ -∗
        boltTxDef B N tx q T ∗ boltCurDef B tx c T es pos') := by
  iintro ⟨Ht, Hc⟩
  ihave Ht := (boltTxDef_wtxWQ B N tx q T hrw).1 $$ Ht
  icases Ht with ⟨%K, %r, %cv, %X, %HK, #Hfull, #Hvo, Hv, Hw, Hst, %Hf⟩
  obtain ⟨hKB, hKN, hTc⟩ := HK
  obtain ⟨hok, hcur, hbase, hgens, hwr, hwc⟩ := Hf
  unfold boltCurDef
  have hfp : ∀ (r' : TxReg) (b : Loc) (n : GoString) (g : Nat),
      Persistent (handleFrag (GF := GF) r' b n g) := fun r' b n g => by
    unfold handleFrag; split <;> infer_instance
  have hnp : ∀ (r' : TxReg) (nl : Loc → Option (Loc × Nat)) (e : elemRef),
      Persistent (nodeLoc (GF := GF) r' nl e) := fun r' nl e => by
    unfold nodeLoc; split <;> infer_instance
  have hnlc := hwc.1
  have hroot := hwc.2.1
  icases Hc with (Hc | Hc)
  rotate_left
  · -- a root cursor (B3)
    unfold boltCurRootDef
    icases Hc with ⟨%r', %stk, %els, %v', #Hreg', Hc, Hs, Hcap, #Hvo', %Hes, Hbr⟩
    icases wtxWQ_heapOK K tx r true q X $$ Hw with ⟨Hw, %Hhok⟩
    icases wtxWQ_reg_rw K tx r true q X $$ Hw with ⟨Hw, #Hreg, %Hrw⟩
    ihave #Hreg'' : reg (GF := GF) tx K.B r' $$ []
    · rw [hKB]; iexact Hreg'
    ihave #Hreg3 : reg (GF := GF) tx K.B r' $$ []
    · rw [hKB]; iexact Hreg'
    iunfold reg at Hreg Hreg''
    icases Hreg with ⟨#Hreg, -⟩
    icases Hreg'' with ⟨#Hreg'', -⟩
    icombine Hreg Hreg'' gives %hr
    obtain ⟨-, rfl⟩ := hr
    ihave %Hvv := viewOf_agree r X.v v' $$ [Hvo Hvo']
    · iframe #
    subst Hvv
    isimp only [Hrw, ↓reduceIte] at Hbr
    icases Hbr with ⟨%nl, %ipg, #Hnl, #Hinl, %Hpos⟩
    have hrl : X.rl = txRoot (GF := GF) tx := Hhok.1
    have hctx : wCurCtx X .root (txRoot (GF := GF) tx) X.v.root :=
      ⟨hok, hrl.symm, hnlc, by rw [← hrl]; exact hwc.2.2.2.2, ⟨fun _ => rfl, fun _ => hrl.symm⟩⟩
    have hesX : es = wEs X .root := by rw [Hes, hcur]; rfl
    iexists K, r, X, CurB.root, txRoot (GF := GF) tx, X.v.root, stk, els, nl, ipg
    iframe Hw Hc Hs Hcap
    isplitr
    · unfold wStkOwn; iframe #
    rw [← hKB]
    iframe #
    isplitr
    · ipureintro; exact ⟨hctx, hesX, Hpos⟩
    iintro %stk' %els' %nl' %ipg' %pos' Hw Hc Hs Hcap #Hown %Hpos'
    isplitl [Hw Hv Hst]
    · iapply (boltTxDef_wtxWQ K.B N tx q T hrw).2
      iexists K, r, cv, X
      iframe; iframe #
      ipureintro; exact ⟨⟨rfl, hKN, hTc⟩, hok, hcur, hbase, hgens, hwr, hwc⟩
    iright
    iexists r, stk', els', X.v
    iframe; iframe #
    isplitr
    · ipureintro; exact Hes
    isimp only [Hrw, ↓reduceIte]
    iexists nl', ipg'
    iunfold wStkOwn at Hown
    icases Hown with ⟨#H1, #H2⟩
    iframe #
    ipureintro; exact Hpos'
  unfold boltCurBktDef
  icases Hc with ⟨%r', %b, %n, %g, %stk, %els, %v', #Hreg', #Hh, Hc, Hs, Hcap, #Hvo', %Hes, Hbr⟩
  obtain ⟨hes, hg⟩ := Hes
  subst hg
  ihave #Hreg'' : reg (GF := GF) tx K.B r' $$ []
  · rw [hKB]; iexact Hreg'
  icases wtxWQ_handle K tx r r' true q X b n (T.gen n) $$ [Hw] with ⟨Hw, %Hhd⟩
  · iframe; iframe #
  obtain ⟨hrr, hhd⟩ := Hhd
  subst hrr
  icases wtxWQ_reg_rw K tx r' true q X $$ Hw with ⟨Hw, -, %Hrw⟩
  ihave %Hvv := viewOf_agree r' X.v v' $$ [Hvo Hvo']
  · iframe #
  subst Hvv
  isimp only [Hrw, ↓reduceIte] at Hbr
  icases Hbr with ⟨%nl, %ipg, #Hnl, #Hinl, %Hpos⟩
  have hbl := hD1 X hgens b n hhd
  have hbr : b ≠ X.rl := by
    intro e
    unfold bktLoc at hbl
    cases hR : X.t.bs !! X.rl with
    | none => rw [hR] at hbl; cases hbl
    | some R =>
      rw [hR] at hbl
      simp only [Option.bind_some] at hbl
      exact hwr.2.2 R hR n b hbl e
  have hesX : es = wEs X (.bkt n) := by rw [hes, hcur]; rfl
  iexists K, r', X, CurB.bkt n, b, wRoot X.v T n, stk, els, nl, ipg
  iframe Hw Hc Hs Hcap
  isplitr
  · unfold wStkOwn; iframe #
  rw [← hKB]
  iframe #
  isplitr
  · ipureintro
    exact ⟨⟨hok, hbl, hnlc, hroot n b hbl, ⟨fun e => absurd e hbr, fun h => by cases h⟩⟩, hesX, Hpos⟩
  iintro %stk' %els' %nl' %ipg' %pos' Hw Hc Hs Hcap #Hown %Hpos'
  isplitl [Hw Hv Hst]
  · iapply (boltTxDef_wtxWQ K.B N tx q T hrw).2
    iexists K, r', cv, X
    iframe; iframe #
    ipureintro; exact ⟨⟨rfl, hKN, hTc⟩, hok, hcur, hbase, hgens, hwr, hwc⟩
  ileft
  iexists r', b, n, (T.gen n), stk', els', X.v
  iframe; iframe #
  isplitr
  · ipureintro; exact ⟨hes, rfl⟩
  isimp only [Hrw, ↓reduceIte]
  iexists nl', ipg'
  iunfold wStkOwn at Hown
  icases Hown with ⟨#H1, #H2⟩
  iframe #
  ipureintro; exact Hpos'

/-- A writer's registration is writable. -/
theorem wtxWQ_rw' (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) :
    wtxWQ (GF := GF) K tx r m q X ⊢ wtxWQ K tx r m q X ∗ ⌜r.rw = true⌝ := by
  unfold wtxWQ wtxCoreQ
  iintro ⟨⟨Hpkg, Hcore, %Hr, Hrest⟩, Hcells, Hmap⟩
  iframe
  isplitr
  · ipureintro; exact Hr
  ipureintro; exact Hr.2.1

/-- A writer's records' loans are its ledger's. -/
theorem wtxWQ_loansAt (K : BC) (tx : Loc) (r : TxReg) (m : Bool) (q : Qp) (X : WX) :
    wtxWQ (GF := GF) K tx r m q X ⊢ wtxWQ K tx r m q X ∗ ⌜loansAt r.n.loan X.t.bs⌝ := by
  unfold wtxWQ wtxCoreQ
  iintro ⟨⟨Hpkg, Hcore, Hr, Hreg, Hh, Hfills, Hbk, Hnl, Hdb, Hview, Hst, Hln⟩, Hcells, Hmap⟩
  icases loanL_loansAt r.n.loan q X.t.bs $$ Hln with ⟨%h, Hln⟩
  iframe
  ipureintro; exact h

/-- **A writer cursor move's result as the public `curAt`**: the entry at `i` with its bytes'
sources (persistent bytes, or the writer's view) is `curAt`'s, the value Go's (`nil` when the flags
are a bucket's: a root cursor's entries, whose values are empty). -/
theorem wEntKV_curAt (md : Bool) (γ : BoltName) (tx : Loc) (r : TxReg) (X : WX) (es : List BoltEnt)
    (i : Nat) (k vl : GoSlice) (fl : w32) (hrw : r.rw = true) :
    reg tx (bnsOf γ.gs γ.lvl) r ∗ viewOf r X.v ∗
      wEntKV (GF := GF) md X.v es i k vl fl r.n.loan ⊢
      curAt tx γ es i k (if fl &&& W32 1 = W32 0 then vl else slice.nil) := by
  unfold curAt wEntKV txBytes txBytesDef
  cases he : es[i]? with
  | some e =>
    simp only
    cases md
    · simp only [Bool.cond_false]
      iintro ⟨#Hreg, #Hvo, ⟨%Hk, #Hks, #Hvs⟩⟩
      have h0 : fl &&& W32 1 = W32 0 := by
        have := Hk.2; unfold isBktFlag at this; exact Classical.not_not.1 this
      rw [if_pos h0]
      isplitr
      · ipureintro; exact Hk.1
      isplitl
      · icases Hks with (#H | %H)
        · ileft; iexact H
        · iright; ileft; iexists r, X.v; iframe #; ipureintro; exact H
      · icases Hvs with (#H | %H | ⟨%j, %dv, #H⟩)
        · ileft; iexact H
        · iright; ileft; iexists r, X.v; iframe #; ipureintro; exact H
        · iright; iright; iexists r, j, dv; iframe #; ipureintro; exact hrw
    · simp only [Bool.cond_true]
      iintro ⟨#Hreg, #Hvo, ⟨%Hk, #Hks, %Hv⟩⟩
      have h1 : ¬ fl &&& W32 1 = W32 0 := Hk.2
      rw [if_neg h1, Hv]
      isplitr
      · ipureintro; exact Hk.1
      isplitl
      · icases Hks with (#H | %H)
        · ileft; iexact H
        · iright; ileft; iexists r, X.v; iframe #; ipureintro; exact H
      · ileft; iapply (ownSlice_nil (V := w8) (GF := GF) DFrac.discard)
  | none =>
    simp only
    iintro ⟨-, -, %Hn⟩
    obtain ⟨h1, h2, h3⟩ := Hn
    rw [if_pos (by rw [h3]; rfl)]
    ipureintro; exact ⟨h1, h2⟩

end pubWCur

end bbolt
end EtcdGrove
end Perennial

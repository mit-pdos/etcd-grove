/-
A new reader's `rdTxK` (U5 of `notes/bbolt-proof-plan.md`): what `beginTx` assembles once
`Tx.init` ran, the reader is registered (`store_register`, `txs_register`) and its `mmaplock`
share is deposited.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.Ctx
public import Proof.go_etcd_io.bbolt.Txn.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section rd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- The root bucket's header a reader's root bucket stands for. -/
theorem inBucketOf_rootVal (v : View) :
    inBucketOf (rootVal v) = (⟨W64 (v.root : Int), W64 0⟩ : InBucket) := by
  unfold inBucketOf rootVal bytesAt
  rw [List.drop_zero, List.take_of_length_le (by rw [ByteEncoding.encode_length]; exact Nat.le_refl _),
    ByteEncoding.decode_encode]

omit [GooseExts] [GooseSemantics] [GooseInterp] in
/-- A `TxViewC` of a read-only view. -/
theorem ofC_ro (D : Data) : TxView.ofC ((false, D, D, ∅) : TxViewC) = TxView.ro D := by
  unfold TxView.ofC TxView.ro
  simp

private instance BC_core_persistent_ri (K : BC) : Persistent (K.core (GF := GF)) := by
  unfold BC.core; infer_instance

private theorem QpMul_one_r (q : Qp) : QpMul 1 q = q := Subtype.ext (by simp [QpMul])

omit package_sem in
/-- **A new reader's `rdTxK`** (design §3.11, "Reader begin"), from `Tx.init`'s fields, the meta
copy and the root bucket, the registration, the view's cells and `mmaplock`'s share. -/
theorem rdTxK_intro (K : BC) (tx : Loc) (src : PairSrc) (n : TxNames) (C : CommitSt) (b : Loc)
    (l k : Nat) (m ibp : Loc) (hok : C.metaOk) (htree : treeOK C) (htx : tx ≠ null)
    (hpgb : ∀ id pg, C.pages !! id = some pg → (id + 1) * 4096 ≤ l)
    (htx1 : 1 ≤ C.txid) (hhwm : C.hwm * 4096 ≤ 0xFFFFFFFFFFFF) (fx : Option (Nat × List w8))
    (hfx : fxOK C fx) :
    reg tx K.B ⟨K.db, n, false, src, 1⟩ ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗
      K.core ∗
      ghostVar n.v (1 : Qp).half (((false, (View.ofC b C).data, (View.ofC b C).data, ∅) : TxViewC),
        TxX.rd (View.ofC b C) (metaOf (C.slot C.txid)) k) ∗
      ghostVar n.ex 1 () ∗
      tx.[Tx, go!"writable"] ↦ false ∗ tx.[Tx, go!"managed"] ↦ false ∗ tx.[Tx, go!"meta"] ↦ m ∗
      tx.[Tx, go!"root"] ↦ initRoot tx null null ibp ∗ tx.[Tx, go!"pages"] ↦ null ∗
      (∃ ch : GoSlice, tx.[Tx, go!"commitHandlers"] ↦ ch) ∗ tx.[Tx, go!"WriteFlag"] ↦ (W64 0) ∗
      tx.[Tx, go!"db"] ↦{DFrac.own ((1 : Qp).half + (1 : Qp).half.half)} K.db ∗
      m ↦ metaOf (C.slot C.txid) ∗ ibp ↦ (metaOf (C.slot C.txid)).root' ∗
      viewCells rq (View.ofC b C) ∗
      ghostVar K.B.map sync.rfrac.half.half (some (b, l) : MapSt) ∗
      mapFields K.db (DFrac.own sync.rfrac.half) (some (b, l) : MapSt) ∗
      (null ↪[n.vw]□ View.ofC b C) ∗ ⧖ C.txid ∗ rdxFile K.B K.db (DFrac.own sync.rfrac.half) ∗
      k ↪[K.B.rds]{DFrac.own (1 : Qp).half} (⟨View.ofC b C, fx⟩ : RdInfo) ∗
      (if src = .loan then threadPool.isThreadPoolL (poolN K.N) K.B.lvl K.B.pool (rdPair K.B K.db K.sp)
       else ghostVar K.B.spr (1 : Qp).half (some k)) ∗
      dghostVar n.mg (DFrac.own 1) () ⊢
    |==> rdTxK K tx src 1 (TxView.ro (View.ofC b C).data) (View.ofC b C) := by
  iintro ⟨#Hreg, #Hpkg, #Hcore, Hv, Hex, Hw, Hmg, Hme, Hrt, Hpg, ⟨%ch, Hch⟩, Hwf, Hdb,
    Hmv, Hib, Hvc, Hmap, Hmf, #Hvw, #Hrcpt, Hfile, Hrds, Hpool, Hmt⟩
  -- B2: the `managed` token, half of it discarded (`mgOwn`)
  ihave ⟨Hmt1, Hmt2⟩ := dghostVar_split n.mg () (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
    $$ [Hmt]
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hmt
  imod dghostVar_persist n.mg _ () $$ Hmt1 with #Hmd
  ihave Hmg : mgOwn (GF := GF) ⟨K.db, n, false, src, 1⟩ tx 1 false $$ [Hmg Hmt2]
  · unfold mgOwn
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe; iframe #
  have hroot2 : 2 ≤ C.root := by
    obtain ⟨⟨hwf, -⟩, -⟩ := htree
    cases hwf with
    | page _ _ h2 _ _ _ _ _ => exact h2
  have hroot64 : C.root < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, ⟨-, hr, -⟩, -⟩ := hok
    rw [← hr]; exact BitVec.isLt _
  have hrt : (metaOf (C.slot C.txid)).root'.root' = W64 (C.root : Int) := by
    obtain ⟨-, -, -, -, -, -, ⟨-, hr, -⟩, -⟩ := hok
    apply BitVec.eq_of_toNat_eq; rw [hr]; simp; omega
  ipersist Hib
  icases typedPointsto_not_null_dup _ _ _ $$ Hrt with ⟨Hrt, %Hrtn⟩
  unfold initRoot newBucketV
  iStructNamed Hrt
  imodintro
  unfold rdTxK
  iexists ⟨K.db, n, false, src, 1⟩, ((false, (View.ofC b C).data, (View.ofC b C).data, ∅) : TxViewC),
    metaOf (C.slot C.txid), k
  isplitr
  · ipureintro; exact ⟨(ofC_ro _).symm, rfl, rfl, rfl⟩
  iframe Hreg Hpkg Hcore Hv Hex Hpool
  unfold rtxFrac
  simp only [QpMul_one_r]
  iexists ⟨false, false, null, m, initRoot tx null null ibp, null, zeroValDef, ch, W64 0⟩
  iframe Hw Hmg Hme Hpg Hch Hwf Hmv Hvc
  isplitl [InBucket tx buckets page rootNode nodes]
  · unfold rBkt
    iexists ibp, null
    iframe
    isplitl []
    · ileft
      iexists (metaOf (C.slot C.txid)).root'
      iframe Hib
      ipureintro
      rw [inBucketOf_rootVal, hrt]; rfl
    have h0 : inBucketRoot (rootVal (View.ofC b C)) ≠ 0 := by
      unfold inBucketRoot; rw [inBucketOf_rootVal]
      simp only [View.ofC]
      rw [toNat_W64_of_lt C.root hroot64]; omega
    simp only [h0, ↓reduceIte]
    ipureintro; trivial
  isplitl [FillPercent]
  · unfold txRoot; iexists _; iexact FillPercent
  isplitl [Hdb]
  · unfold txDbQ; simp only [QpMul_one_r]; iexact Hdb
  isplitl [Hmap Hmf]
  · iexists l; iframe; ipureintro; exact hpgb
  isplitl []
  · unfold viewOf; iexact Hvw
  isplitl [Hfile Hrds]
  · unfold rdx rdxC
    simp only [QpMul_one_r]
    iframe Hfile
    iexists fx
    iframe Hrds
    iexists C
    iframe Hrcpt
    ipureintro
    exact ⟨hok, htree, htx1, hhwm, rfl, rfl, hfx⟩
  ipureintro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | trivial | rfl | exact ⟨C, htree, rfl⟩ | exact hok.2.2.2.2.2.2.1.1 | exact htx |
      exact Hrtn | skip
  -- batch 42: the view's pages' extents lie below the meta's high-water mark (`treeOK`, `isMeta`)
  intro id pg h
  have h1 := htree.2.2.2.1 id pg h
  have h2 := hok.2.2.2.2.2.2.1.2.2.1
  omega

omit package_sem in
/-- **What `Rollback` reads of a reader** (`managed`, `db`, `writable`), and back: the `managed`
field's value `m` is not set in a whole reader (B2, `mgOwn_whole`). -/
theorem rdTxK_flags_acc (K : BC) (tx : Loc) (src : PairSrc) (q : Qp) (T : TxView) (v : View) :
    rdTxK (GF := GF) K tx src q T v ⊢ ∃ m : Bool, ⌜q = 1 → m = false⌝ ∗
      tx.[Tx, go!"managed"] ↦{DFrac.own q} m ∗
      tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db ∗ tx.[Tx, go!"writable"] ↦{DFrac.own q} false ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ⌜K.db ≠ null⌝ ∗
      (tx.[Tx, go!"managed"] ↦{DFrac.own q} m -∗
        tx.[Tx, go!"db"] ↦{DFrac.own (txDbQ q)} K.db -∗ tx.[Tx, go!"writable"] ↦{DFrac.own q} false -∗
        rdTxK K tx src q T v) := by
  unfold rdTxK rtxFrac
  iintro ⟨%r, %c, %mv, %k, %Hc, #Hreg, #Hpkg, #Hcore, Hv, Hex,
    ⟨%t, Hw, Hmg, Hrest⟩, Hpool⟩
  icases Hrest with ⟨Hme, Hrb, Hfp, Hpg, Hch, Hwf, Hdb, Hrest⟩
  icases Hrest with ⟨Hmv, Hvc, Hmap, Hvo, Hrdx, %Hf⟩
  have hdb : r.db = K.db := Hc.2.1
  ihave %hdbn : ⌜K.db ≠ null⌝ $$ []
  · unfold BC.core isBoltCoreP
    icases Hcore with ⟨-, -, %Ht, -⟩
    ipureintro; exact Ht.2.1
  iunfold mgOwn at Hmg
  icases Hmg with ⟨Hmg, #Hmd, Hmo⟩
  icombine Hmd Hmo gives %hv
  have hm : q = 1 → t.managed' = false := by
    intro hq
    cases hmt : t.managed'
    · rfl
    · rw [hmt, hq] at hv
      exact absurd (DFrac.valid_op_own hv.1) (by simp [Qp.val_one])
  iexists t.managed'
  rw [hdb]
  iframe Hmg Hdb Hw Hpkg
  isplitr
  · ipureintro; exact hm
  isplitr
  · ipureintro; exact hdbn
  iintro Hmg Hdb Hw
  iexists r, c, mv, k
  isplitr
  · ipureintro; exact Hc
  iframe Hreg Hcore Hv Hex Hpool
  iexists t
  rw [← hdb]
  iunfold mgOwn
  iframe; iframe #
  ipureintro; exact Hf

end rd

end bbolt
end EtcdGrove
end Perennial

/-
The proof of `Spec/go_etcd_io/bbolt/Tx__Cursor.lean` (B3 of `notes/bbolt-etcdapi-gap.md`).
`tx.root.Cursor()`: `Bucket.Cursor_i` on the transaction's root bucket. A reader (`wp_reader`): half
of its `rdTxK` beside half of its root bucket (`rdTxK_root_split`), the statistics token of the half
(`rdTxK_cur_acc`); the new cursor is `boltCurDef`'s root case (`boltCurRootDef`), unpositioned. A
writer (`wp_writer`): its `wtxWQ` lends the statistics token (`wtxWQ_stats_acc`) and the root
bucket's `tx` field (`wtxWQ_root_tx_db`); the cursor's stack is empty. `wp_proof` splits on the kind.
-/
module

public import Spec.go_etcd_io.bbolt.Tx__Cursor
public import Proof.go_etcd_io.bbolt.Bucket__Cursor_iSpec
public import Proof.go_etcd_io.bbolt.Read.Pub
public import Proof.go_etcd_io.bbolt.Read.PubWCur
public import Proof.go_etcd_io.bbolt.Commit.CheckSplit
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **A reader's `Tx.Cursor`.** -/
theorem Tx.Cursor.wp_proofReader [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (hcur : Bucket.Cursor_i.spec (GF := GF) (hG := hG))
    (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView) (hro : T.rw = false) :
  {{ boltTx (GF := GF) tx γ q T }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Cursor")) (Val #()))
  {{ (c : Loc), RET #c; boltTx tx γ q T ∗ boltCur tx γ c T (rootCurEnts T.cur) none }} := by
  wp_start as Ht
  unfold boltTx boltCur
  ihave Ht := (boltTx_rdTx _ _ tx q T hro).1 $$ Ht
  icases Ht with ⟨%db, Hr, #Hdb⟩
  ihave Hr := (rdTx_rdTxK _ _ tx .loan q T).1 $$ Hr
  icases Hr with ⟨%K, %v, %HK, Hk⟩
  obtain ⟨KB, KN, Kdb, Kp, Ksp, Kt0⟩ := K
  obtain ⟨hKB, hKN⟩ := HK
  simp only at hKB hKN
  subst hKB hKN
  icases rdTxK_root_split _ tx .loan q T v $$ Hk with ⟨%ibp, %pp, Hk, Hrb, Hback⟩
  icases rdTxK_cur_acc _ tx .loan q.half T v $$ Hk with ⟨%r, #Hcore, #Hreg, #Hvo, %Hro, Hst, Hkb⟩
  iunfold rBktP at Hrb
  icases Hrb with ⟨HIB, Htx, Hbks, Hpage, Hroot, Hnodes, #Hhdr, Hil⟩
  wp_auto
  rw [show tx.[Tx, go!"root"] = txRoot (GF := GF) tx from rfl]
  wp_apply hcur _ tx r true q.half (txRoot (GF := GF) tx) (DFrac.own q.half) $$ [Hst Htx]
    as %c ⟨%stk, Hc, Hs, Hcap, Hst, Htx⟩
  · iframe; iframe #
  ihave Hk := Hkb $$ Hst
  ihave Hrb : rBktP (GF := GF) v tx (txRoot (GF := GF) tx) (DFrac.own q.half) (rootVal v) ibp pp
    $$ [HIB Htx Hbks Hpage Hroot Hnodes Hil]
  · unfold rBktP; iframe; iframe #
  ihave Hk := Hback $$ Hk Hrb
  iapply HΦ
  isplitl [Hk]
  · iapply (boltTx_rdTx _ _ tx q T hro).2
    iexists db; iframe #
    iapply (rdTx_rdTxK _ _ tx .loan q T).2
    iexists _, v; iframe; ipureintro; exact ⟨rfl, rfl⟩
  unfold boltCurDef
  iright
  unfold boltCurRootDef
  iexists r, stk, [], v
  simp only [Hro, Bool.false_eq_true, ite_false]
  iframe; iframe #
  isplitr
  · ipureintro; trivial
  ipureintro; rfl

/-- **A writer's `Tx.Cursor`.** -/
theorem Tx.Cursor.wp_proofWriter [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (hcur : Bucket.Cursor_i.spec (GF := GF) (hG := hG))
    (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView) (hrw : T.rw = true) :
  {{ boltTx (GF := GF) tx γ q T }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Cursor")) (Val #()))
  {{ (c : Loc), RET #c; boltTx tx γ q T ∗ boltCur tx γ c T (rootCurEnts T.cur) none }} := by
  wp_start as Ht
  unfold boltTx boltCur
  ihave Ht := (boltTxDef_wtxWQ _ _ tx q T hrw).1 $$ Ht
  icases Ht with ⟨%K, %r, %cv, %X, %HK, #Hfull, #Hvo, Hv, Hw, Hst, %Hf⟩
  obtain ⟨hKB, hKN, hTc⟩ := HK
  obtain ⟨hok, hcur', hbase, hgens, hwr, hwc⟩ := Hf
  icases wtxWQ_heapOK K tx r true q X $$ Hw with ⟨Hw, %Hhok⟩
  icases wtxWQ_reg_rw K tx r true q X $$ Hw with ⟨Hw, #Hreg, %Hrw⟩
  have hrl : X.rl = txRoot (GF := GF) tx := Hhok.1
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 hok.1.2.2.2.2.1
  icases wtxWQ_root_tx_stats K tx r true q X R hR Hhok $$ Hw with ⟨#Hcore, -, Htx, Hsk, Hwb⟩
  wp_auto
  rw [show tx.[Tx, go!"root"] = txRoot (GF := GF) tx from rfl, ← hrl]
  wp_apply hcur K tx r true q X.rl (DFrac.own q) $$ [Hsk Htx]
    as %c ⟨%stk, Hc, Hs, Hcap, Hsk, Htx⟩
  · iframe; iframe #
  ihave Hw := Hwb $$ Htx Hsk
  iapply HΦ
  isplitl [Hw Hv Hst]
  · iapply (boltTxDef_wtxWQ _ _ tx q T hrw).2
    iexists K, r, cv, X
    iframe; iframe #
    ipureintro; exact ⟨⟨hKB, hKN, hTc⟩, hok, hcur', hbase, hgens, hwr, hwc⟩
  unfold boltCurDef
  iright
  unfold boltCurRootDef
  iexists r, stk, [], X.v
  simp only [Hrw, ite_true]
  rw [← hrl]
  rw [← hKB]
  iframe; iframe #
  isplitr
  · ipureintro; trivial
  iexists (fun _ => none), []
  isplitr
  · iempintro
  isplitr
  · unfold wInlOwn; iempintro
  ipureintro; rfl

/-- **`Tx.Cursor`**: a reader's or a writer's. -/
theorem Tx.Cursor.wp_proof (hcur : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      Bucket.Cursor_i.spec (GF := GF) (hG := hG)) :
    Tx.Cursor.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q T
  cases hrw : T.rw
  · exact Tx.Cursor.wp_proofReader hcur tx γ q T hrw
  · exact Tx.Cursor.wp_proofWriter hcur tx γ q T hrw

end proof

end bbolt
end EtcdGrove
end Perennial

/-
The proof of `Spec/go_etcd_io/bbolt/Tx__Bucket.lean` (U6g, `notes/bbolt-proof-plan.md`).
A reader (`wp_reader`): half of its `rdTxK` beside half of its root bucket (`rdTxK_root_split`),
`tx.root.Bucket(name)` by `Bucket.Bucket_r.spec` (the name caller-owned); a miss is no bucket of
the view's data (`rd_root_lookup_none`), a hit is one (`rd_root_lookup_some`) whose handle is the
opened child, over `RdHandleMint` (the handle's registry fragment; OPEN, reported). A writer
(`wp_writer`): OPEN, `Bucket.Bucket_w.spec` takes the name as `srcOwn` (persistent) and gives no
handle fragment. The name, the caller's slice or the transaction's `txBytes`, is a key of the
transaction's view for both (`txName_keyR`: a `txBytes` of the view is of the transaction's own
view, by its registration and `viewOf_agree`).
-/
module

public import Proof.go_etcd_io.bbolt.Write.WrCur
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Proof.go_etcd_io.bbolt.Bucket__Bucket_r
public import Proof.go_etcd_io.bbolt.Read.Pub
public import Proof.go_etcd_io.bbolt.Read.GetFacts
public import Proof.go_etcd_io.bbolt.Commit.CheckSplit
public import Proof.go_etcd_io.bbolt.Bucket__Bucket_w
public import Proof.go_etcd_io.bbolt.Read.PubWBktFl
public import Proof.go_etcd_io.bbolt.Write.Retarget
public import Proof.go_etcd_io.bbolt.Inv.ShapeOpsOpen
public import Proof.go_etcd_io.bbolt.Inv.ShapeOpsGens
public import Proof.go_etcd_io.bbolt.Read.TxBytes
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

private instance reg_persistent_txb (tx : Loc) (B : BNs) (r : TxReg) :
    Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance

/-- **`Tx.Bucket`'s name is a key of the transaction's view** (`keyR`), and back: the caller's
slice at its fraction (`KeyR.heap dq`), or the transaction's `txBytes`: persistent heap bytes
(`KeyR.heap DFrac.discard`) or bytes of a view of the transaction's registration, which is `v`
(`viewOf_agree`; `KeyR.view`). -/
theorem txName_keyR [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (tx : Loc)
    (r : TxReg) (v : View) (byTx : Bool) (name : GoSlice) (n : GoString) (dq : DFrac) :
    reg (GF := GF) tx B r ∗ viewOf r v ∗
      (if byTx then txBytesDef B tx name n else name ↦*{dq} n) ⊢
      ∃ kr, ⌜kr.at r.n.loan ∧ (r.rw = false → kr.plain)⌝ ∗ keyR v name kr n ∗
        (keyR v name kr n -∗ if byTx then txBytesDef B tx name n else name ↦*{dq} n) := by
  cases byTx
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨-, -, Hn⟩
    iexists KeyR.heap dq
    unfold keyR
    iframe Hn
    isplitr
    · ipureintro; exact ⟨trivial, fun _ => trivial⟩
    iintro H
    iexact H
  · simp only [↓reduceIte]
    iintro ⟨#Hreg, #Hvo, #Hs⟩
    ihave #Hs0 : txBytesDef (GF := GF) B tx name n $$ []
    · iexact Hs
    unfold txBytesDef
    icases Hs with (#Hs | ⟨%r', %v', #Hreg', #Hvo', %Hin⟩ | ⟨%r', %i, %dv, #Hreg', %Hrw', #Hl⟩)
    · iexists KeyR.heap DFrac.discard
      unfold keyR
      isplitr
      · ipureintro; exact ⟨trivial, fun _ => trivial⟩
      isplitr
      · iexact Hs
      iintro -
      iexact Hs0
    · iunfold reg at Hreg Hreg'
      icases Hreg with ⟨#Hreg, -⟩
      icases Hreg' with ⟨#Hreg', -⟩
      icombine Hreg Hreg' gives %hr
      obtain ⟨-, hrr⟩ := hr
      subst hrr
      ihave %Hvv := viewOf_agree r v v' $$ [Hvo Hvo']
      · iframe #
      iexists KeyR.view
      unfold keyR
      isplitr
      · ipureintro; exact ⟨trivial, fun _ => trivial⟩
      isplitr
      · ipureintro; rw [Hvv]; exact Hin
      iintro -
      iexact Hs0
    · iunfold reg at Hreg Hreg'
      icases Hreg with ⟨#Hreg, -⟩
      icases Hreg' with ⟨#Hreg', -⟩
      icombine Hreg Hreg' gives %hr
      obtain ⟨-, hrr⟩ := hr
      subst hrr
      iexists KeyR.loan r.n.loan i dv
      unfold keyR
      isplitr
      · ipureintro
        refine ⟨rfl, fun h => ?_⟩
        rw [h] at Hrw'; cases Hrw'
      isplitr
      · iexact Hl
      iintro -
      iexact Hs0

theorem Tx.Bucket.wp_proofReader [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (hmint : RdHandleMint (GF := GF))
    (hBr : Bucket.Bucket_r.spec (GF := GF) (hG := hG))
    (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView) (name : GoSlice) (n : GoString) (dq : DFrac)
    (byTx : Bool) (hro : T.rw = false) :
  {{ boltTx (GF := GF) tx γ q T ∗ (if byTx then txBytes tx γ name n else name ↦*{dq} n) ∗
      ⌜T.rw = true → q = 1⌝ }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Bucket")) (Val #name))
  {{ (b : Loc), RET #b; boltTx tx γ q T ∗ (if byTx then txBytes tx γ name n else name ↦*{dq} n) ∗
      ((⌜T.cur.lookup n = none ∧ b = Loc.null⌝) ∨
       (⌜T.cur.lookup n ≠ none ∧ b ≠ Loc.null⌝ ∗ boltBkt tx γ b n (T.gen n))) }} := by
  wp_start as ⟨Ht, Hname, -⟩
  unfold boltTx boltBkt txBytes at *
  ihave Ht := (boltTx_rdTx _ _ tx q T hro).1 $$ Ht
  icases Ht with ⟨%db, Hr, #Hdb⟩
  ihave Hr := (rdTx_rdTxK _ _ tx .loan q T).1 $$ Hr
  icases Hr with ⟨%K, %v, %HK, Hk⟩
  obtain ⟨KB, KN, Kdb, Kp, Ksp, Kt0⟩ := K
  obtain ⟨hKB, hKN⟩ := HK
  simp only at hKB hKN
  subst hKB hKN
  icases (persistent_entails_left (rdTxK_view _ tx .loan q T v)) $$ Hk with ⟨Hk, %Hvw⟩
  obtain ⟨hT, hvwf⟩ := Hvw
  icases rdTxK_cur_acc _ tx .loan q T v $$ Hk with ⟨%r, #Hcore, #Hreg, #Hvo, %Hro, Hst, Hkb⟩
  ihave Hname := txName_keyR (bnsOf γ.gs γ.lvl) tx r v byTx name n dq $$ [Hname]
  · iframe Hname; iframe #
  icases Hname with ⟨%kr, %hkr, Hkey, Hnb⟩
  ihave Hk := Hkb $$ Hst
  icases rdTxK_root_split _ tx .loan q T v $$ Hk with ⟨%ibp, %pp, Hk, Hrb, Hback⟩
  wp_auto
  rw [show tx.[Tx, go!"root"] = txRoot (GF := GF) tx from rfl]
  wp_apply hBr _ tx .loan q.half T v (txRoot (GF := GF) tx) (DFrac.own q.half) (rootVal v) ibp pp
    name kr n (Or.inl rfl) (hkr.2 Hro) $$ [Hk Hrb Hkey] as %c ⟨Hk, Hrb, Hkey, Hres⟩
  · iframe
  ihave Hk := Hback $$ Hk Hrb
  ihave Hname := Hnb $$ Hkey
  icases Hres with (⟨%hc0, %hnn⟩ | ⟨%cv, ⟨%hcn, %hbe⟩, #Hcb⟩)
  · iapply HΦ
    isplitl [Hk]
    · iapply (boltTx_rdTx _ _ tx q T hro).2
      iexists db; iframe #
      iapply (rdTx_rdTxK _ _ tx .loan q T).2
      iexists _, v; iframe; ipureintro; exact ⟨rfl, rfl⟩
    iframe Hname
    ileft; ipureintro
    exact ⟨by rw [hT]; exact rd_root_lookup_none v hvwf n hnn, hc0⟩
  · ihave Hh := hmint _ _ db tx c r n Hro $$ [Hdb Hreg]
    · iframe #
    iapply HΦ
    isplitl [Hk]
    · iapply (boltTx_rdTx _ _ tx q T hro).2
      iexists db; iframe #
      iapply (rdTx_rdTxK _ _ tx .loan q T).2
      iexists _, v; iframe; ipureintro; exact ⟨rfl, rfl⟩
    iframe Hname
    iright
    isplitr
    · ipureintro
      exact ⟨by rw [hT]; exact rd_root_lookup_some v hvwf n cv hbe, hcn⟩
    unfold boltBktDef
    iexists r
    iframe #
    have hg : T.gen n = 0 := by rw [hT]; rfl
    rw [hg]
    iframe #
    iframe Hh
    isplitr
    · unfold rBkt; icases Hcb with ⟨%ibp', %pp', #HIB, #Htx, -⟩; iexact Htx
    simp only [Hro, Bool.false_eq_true, ite_false]
    iexists v, cv
    iframe #
    ipureintro; exact hbe

/-- **A writer's `Tx.Bucket`** (all of the transaction, U6x): over `wtxW` (`boltTxDef_wtxW`),
`tx.root.Bucket(name)` by `Bucket.Bucket_w.spec` on the root bucket (the name caller-owned, the
cached child's handle at `T.gen n` by `gensOK`); a miss is no bucket of the data
(`wtxData_none_of`), a cached child leaves the records as they are, and an open closes the new
records back (`boltTxDef_wclose`: `txShape_bktOpened`, `gensOK_bktOpened`, `wrFacts_bktOpened`,
and `flViewU_bktOpened_root'`, `Read/PubWBktFl`). -/
theorem Tx.Bucket.wp_proofWriter [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (hBw : Bucket.Bucket_w.spec (GF := GF) (hG := hG))
    (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView) (name : GoSlice) (n : GoString) (dq : DFrac)
    (byTx : Bool) (hrw : T.rw = true) :
  {{ boltTx (GF := GF) tx γ q T ∗ (if byTx then txBytes tx γ name n else name ↦*{dq} n) ∗
      ⌜T.rw = true → q = 1⌝ }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Bucket")) (Val #name))
  {{ (b : Loc), RET #b; boltTx tx γ q T ∗ (if byTx then txBytes tx γ name n else name ↦*{dq} n) ∗
      ((⌜T.cur.lookup n = none ∧ b = Loc.null⌝) ∨
       (⌜T.cur.lookup n ≠ none ∧ b ≠ Loc.null⌝ ∗ boltBkt tx γ b n (T.gen n))) }} := by
  wp_start as ⟨Ht, Hname, %Hq⟩
  have hq := Hq hrw
  subst hq
  unfold boltTx boltBkt txBytes at *
  ihave Ht := (boltTxDef_wtxW _ _ tx T hrw).1 $$ Ht
  icases Ht with ⟨%K, %r, %c, %X, %HK, #Hfull, #Hvo, Hv, Hw, Hst, %Hf⟩
  obtain ⟨hKB, hKN, hTc⟩ := HK
  obtain ⟨hok, hcur', hbase, hgens, hwr, hwc⟩ := Hf
  icases wtxW_heapOK' K tx r true X $$ Hw with ⟨Hw, %Hhok⟩
  ihave Hw : wtxWQ (GF := GF) K tx r true 1 X $$ [Hw]
  · rw [wtxWQ_one]; iexact Hw
  icases wtxWQ_reg_rw K tx r true 1 X $$ Hw with ⟨Hw, #Hreg0, -⟩
  ihave Hw : wtxW (GF := GF) K tx r true X $$ [Hw]
  · rw [← wtxWQ_one]; iexact Hw
  ihave Hname := txName_keyR (bnsOf γ.gs γ.lvl) tx r X.v byTx name n dq $$ [Hname]
  · iframe Hname; rw [← hKB]; iframe #
  icases Hname with ⟨%kr, %hkr, Hkey, Hnb⟩
  obtain ⟨R, hR⟩ : ∃ R, X.t.bs !! X.rl = some R := Option.isSome_iff_exists.1 hok.1.2.2.2.2.1
  have hloc := PubW.bktLocalOK_of_wOK X hok X.rl R hR
  have hpm := PubW.pmFresh_of_wOK X hok
  have hwrt : X.t.t.writable' = true := hok.1.1
  have hhg : ∀ c', R.bm !! n = some c' → X.handles !! c' = some (n, T.gen n) :=
    fun c' h => hgens.2.1 n c' (by unfold bktLoc; rw [hR]; exact h)
  have hrl : X.rl = txRoot (GF := GF) tx := Hhok.1
  wp_auto
  rw [show tx.[Tx, go!"root"] = txRoot (GF := GF) tx from rfl, ← hrl]
  iapply wp_fupd
  wp_apply hBw K tx r true X X.rl R name n kr (T.gen n) hR hloc hpm hwrt hhg hkr.1 $$
    [Hw Hkey] as %b ⟨%X', Hw, Hkey, Hcf, %Hpost⟩
  · iframe
  ihave Hname := Hnb $$ Hkey
  have hdT : T.cur = wtxData X := hcur'
  rcases Hpost with ⟨hb0, hXX, hnone⟩ | ⟨hbn, hcase, hok'⟩
  · -- a miss
    subst X'
    imodintro
    iapply HΦ
    iframe Hname
    isplitl [Hv Hw Hst]
    · iapply (boltTxDef_wtxW _ _ tx T hrw).2
      iexists K, r, c, X
      iframe; iframe #
      ipureintro; exact ⟨⟨hKB, hKN, hTc⟩, hok, hcur', hbase, hgens, hwr, hwc⟩
    ileft; ipureintro
    exact ⟨by rw [hdT]; exact PubW.wtxData_none_of X n hnone, hb0⟩
  · icases Hcf with (%hb0 | #Hcf)
    · exact absurd hb0 hbn
    obtain ⟨hokX', hdX'⟩ := hok' hok
    -- the child's record and its `tx` field
    have hbX' : ∃ C, X'.t.bs !! b = some C := by
      rcases hcase with ⟨hbm, hXX⟩ | hop
      · subst X'
        exact Option.isSome_iff_exists.1 ((hok.1.2.2.2.2.2 X.rl R hR).2 n b hbm)
      · obtain ⟨B, C, w, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX'⟩ := hop
        exact ⟨C, by rw [hX']; simp⟩
    obtain ⟨C, hC⟩ := hbX'
    have hrl' : X'.rl = X.rl := by
      rcases hcase with ⟨-, hXX⟩ | hop
      · subst X'
        rfl
      · obtain ⟨B, C, w, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX'⟩ := hop
        rw [hX']
    have hbrl : b ≠ X.rl := by
      rcases hcase with ⟨hbm, hXX⟩ | hop
      · subst X'
        exact hwr.2.2 R hR n b hbm
      · obtain ⟨B, C', w, hB, -, -, -, -, -, hcf, -, -, -, -, -, -, -, -, -⟩ := hop
        intro e
        rw [e] at hcf
        have := bobjs_bkt X.t X.rl R hR
        rw [Option.isNone_iff_eq_none] at hcf; rw [hcf] at this; cases this
    icases wtxW_heapOK' K tx r true X' $$ Hw with ⟨Hw, %Hhok'⟩
    ihave Hw : wtxWQ (GF := GF) K tx r true 1 X' $$ [Hw]
    · rw [wtxWQ_one]; iexact Hw
    icases wtxWQ_child_tx K tx r true 1 X' b C hC (hrl' ▸ hbrl) Hhok' $$ Hw with ⟨Hw, #Hbtx⟩
    have hbl' : bktLoc X' n = some b := by
      rcases hcase with ⟨hbm, hXX⟩ | hop
      · subst X'
        unfold bktLoc; rw [hR]; exact hbm
      · obtain ⟨B, C', w, hB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX'⟩ := hop
        unfold bktLoc; rw [hX']
        simp [GMap.lookup_insert_eq_iff, hbrl]
    have hsome : T.cur.lookup n ≠ none := by
      rw [hdT, ← hdX']
      exact PubW.wtxData_some_of X' hokX' n b hbl'
    icases wtxWQ_reg_rw K tx r true 1 X' $$ Hw with ⟨Hw, #Hreg, %Hrw⟩
    ihave Hw : wtxW (GF := GF) K tx r true X' $$ [Hw]
    · rw [← wtxWQ_one]; iexact Hw
    ihave #Hbkt : boltBktDef (GF := GF) (bnsOf γ.gs γ.lvl) tx b n (T.gen n) $$ []
    · unfold boltBktDef
      iexists r
      rw [← hKB]
      iframe #
      unfold handleFrag
      simp only [Hrw, ite_true]
      iframe #
    rcases hcase with ⟨-, hXX⟩ | hop
    · subst X'
      imodintro
      iapply HΦ
      iframe Hname
      isplitl [Hv Hw Hst]
      · iapply (boltTxDef_wtxW _ _ tx T hrw).2
        iexists K, r, c, X
        iframe; iframe #
        ipureintro; exact ⟨⟨hKB, hKN, hTc⟩, hok, hcur', hbase, hgens, hwr, hwc⟩
      iright
      iframe #
      ipureintro; exact ⟨hsome, hbn⟩
    · have hk : XclKeep X X' := by
        obtain ⟨B, C', w, hB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX'⟩ := id hop
        exact ⟨by rw [hX'], by rw [hX'],
          fun fl h => PubW.flViewU_bktOpened_root' X X' b n (T.gen n) fl hok hokX' hop h⟩
      have hvX : X'.v = X.v := hk.v
      have hgens' : gensOK T X' :=
        gensOK_bktOpened T X X' X.rl b n (T.gen n) hop hok.2.2.2.2.1 (Nat.le_refl _) (fun _ => rfl) (fun h => absurd rfl h)
          hgens
      have hwr' : wrFacts X' :=
        PubW.wrFacts_bktOpened X X' X.rl b n (T.gen n) hop hok.2.2.2.2.2.1.1
          (by rw [hR]; rfl) hwr
      imod boltTxDef_wclose K tx r c c X X' T ⊤ (by simp) hTc hk
        (fun extra => txShape_bktOpened r.n.pg X X' X.rl b n (T.gen n) extra hokX' hop)
        ⟨hokX', hrw, by rw [hdT, hdX'], by rw [hvX]; exact hbase, hgens', hwr',
          Write.wrCurFacts_bktOpened T X X' b n (T.gen n) hop hok hwc⟩ $$
        [Hv Hw Hst] with Ht
      · rw [hKB, hvX]; iframe; iframe #
      imodintro
      iapply HΦ
      rw [hKB, hKN]
      iframe Ht Hname
      iright
      iframe #
      ipureintro; exact ⟨hsome, hbn⟩

theorem Tx.Bucket.wp_proof (hBr : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Bucket.Bucket_r.spec (GF := GF) (hG := hG))
    (hBw : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Bucket.Bucket_w.spec (GF := GF) (hG := hG)) :
    Tx.Bucket.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q T name n dq byTx
  by_cases hrw : T.rw = true
  · exact Tx.Bucket.wp_proofWriter hBw tx γ q T name n dq byTx hrw
  · exact Tx.Bucket.wp_proofReader rdHandleMint_holds hBr tx γ q T name n dq byTx
      (Bool.eq_false_iff.2 hrw)

end proof

end bbolt
end EtcdGrove
end Perennial

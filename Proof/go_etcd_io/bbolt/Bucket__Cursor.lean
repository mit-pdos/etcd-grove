/-
The proof of `Spec/go_etcd_io/bbolt/Bucket__Cursor.lean` (U6g, `notes/bbolt-proof-plan.md`): the
internal `Bucket.Cursor_i` with the statistics token of the transaction's fraction (its `ex` share)
and the handle's `tx` field (`boltBkt`'s); the new cursor's empty stack is unpositioned, over the
handle's registration and the transaction's view (a writer's `wtxFrac`, a reader's `rdTxK`).
-/
module

public import Spec.go_etcd_io.bbolt.Bucket__Cursor
public import Proof.go_etcd_io.bbolt.Bucket__Cursor_iSpec
public import Proof.go_etcd_io.bbolt.Read.PubR
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

omit package_sem in
/-- Keep the cursor's bucket origin when the reader needs to distinguish
plain values from the root cursor's nested buckets. -/
theorem Bucket.Cursor.wp_proofBkt (plain : Bool)
    (hcur : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Bucket.Cursor_i.spec (GF := GF) (hG := hG)) :
    ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName) (q : Qp)
      (T : TxView) (b : Loc) (n : GoString) (m : BktData),
  {{ boltTx (GF := GF) tx γ q T ∗ boltBkt tx γ b n (T.gen n) ∗ ⌜T.cur.lookup n = some m⌝ }}
    (App (Val (b @!! go.GoType.PointerType Bucket.ty @!! go!"Cursor")) (Val #()))
  {{ (c : Loc), RET #c; boltTx tx γ q T ∗ rdCursor plain (bnsOf γ.gs γ.lvl) tx c T (bktEnts m) none }} := by
  intro _ _ _ tx γ q T b n m
  iintro %Φ ⟨Ht, #Hb, %Hm⟩ HΦ
  unfold boltTx boltBkt boltTxDef boltBktDef rdCursor boltCurBktDef at *
  icases Hb with ⟨%r', #Hreg', #Hbtx, #Hh, Hrb⟩
  split
  · rename_i hrw
    icases Ht with ⟨%db, %p, %sp, %t0, %r, %c, %X, %Hc, #Hreg, #HbP, Hv, Hex, Hw⟩
    iunfold reg at Hreg Hreg'
    icases Hreg with ⟨#Hreg, #Hreg_x⟩
    icases Hreg' with ⟨#Hreg', -⟩
    icombine Hreg Hreg' gives %hr
    obtain ⟨-, rfl⟩ := hr
    ihave #Hcore : BC.core (GF := GF) ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ $$ []
    · unfold BC.core; unfold isBoltP; icases HbP with ⟨$, -⟩
    iapply hcur ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ tx r true q b DFrac.discard $$ [Hex]
    · unfold statsTok; simp only [ite_true]; iframe; iframe #; unfold reg; iframe #
    inext
    iintro %cur ⟨%stk, Hc, Hs, Hcap, Hex, -⟩
    unfold wtxFrac
    icases Hw with ⟨Hh0, Hf, Hvc, Hst, Hbk, Hnl, Hdb, Hmf, Hln, #Hvo, %Hfacts⟩
    ihave #Hvf : viewOf (GF := GF) r X.v $$ []
    · iunfold viewW at Hvo; icases Hvo with ⟨#H1, -⟩; iexact H1
    iapply HΦ
    unfold statsTok
    simp only [ite_true]
    isplitl [Hv Hex Hh0 Hf Hvc Hst Hbk Hnl Hdb Hmf Hln]
    · iexists db, p, sp, t0, r, c, X
      unfold reg
      iframe; iframe #
      ipureintro; exact ⟨Hc, Hfacts⟩
    ileft
    iexists r, b, n, (T.gen n), stk, [], X.v
    unfold reg
    iframe; iframe #
    isplitr
    · ipureintro; exact ⟨by rw [Hm]; rfl, rfl⟩
    simp only [Hc.2.2, ite_true]
    iexists (fun _ => none), []
    isplitr
    · iempintro
    isplitr
    · unfold wInlOwn; iempintro
    ipureintro; rfl
  · rename_i hrw
    icases Ht with ⟨%db, Hr, #Hdb⟩
    ihave Hr := (rdTx_rdTxK _ _ tx .loan q T).1 $$ Hr
    icases Hr with ⟨%K, %v, %HK, Hk⟩
    obtain ⟨KB, KN, Kdb, Kp, Ksp, Kt0⟩ := K
    obtain ⟨hKB, hKN⟩ := HK
    simp only at hKB hKN
    subst hKB hKN
    icases rdTxK_cur_acc _ tx .loan q T v $$ Hk with ⟨%r, #Hcore, #Hreg, #Hvo, %Hro, Hst, Hkb⟩
    iunfold reg at Hreg Hreg'
    icases Hreg with ⟨#Hreg, #Hreg_x⟩
    icases Hreg' with ⟨#Hreg', -⟩
    icombine Hreg Hreg' gives %hr
    obtain ⟨-, rfl⟩ := hr
    iapply hcur _ tx r true q b DFrac.discard $$ [Hst]
    · iframe; iframe #; unfold reg; iframe #
    inext
    iintro %cur ⟨%stk, Hc, Hs, Hcap, Hst, -⟩
    ihave Hk := Hkb $$ Hst
    iapply HΦ
    isplitl [Hk]
    · iexists db
      iframe; iframe #
      iapply (rdTx_rdTxK _ _ tx .loan q T).2
      iexists _, v
      iframe
      ipureintro; exact ⟨rfl, rfl⟩
    isimp only [Hro, Bool.false_eq_true, ↓reduceIte] at Hrb
    icases Hrb with ⟨%v', %bv, #Hvo', #Hrbk, %Hbe⟩
    ileft
    iexists r, b, n, (T.gen n), stk, [], v'
    unfold reg
    iframe; iframe #
    isplitr
    · ipureintro; exact ⟨by rw [Hm]; rfl, rfl⟩
    simp only [Hro, Bool.false_eq_true, ite_false]
    unfold rBkt
    icases Hrbk with ⟨%ibp, %pp, #Hp⟩
    iexists bv, ibp, pp
    isplitr
    · unfold rBktP; iexact Hp
    ipureintro
    exact ⟨Hbe, rfl⟩

theorem Bucket.Cursor.wp_proof (hcur : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt], Bucket.Cursor_i.spec (GF := GF) (hG := hG)) :
    Bucket.Cursor.spec (GF := GF) (hG := hG) :=
  Bucket.Cursor.wp_proofBkt false hcur

end proof

end bbolt
end EtcdGrove
end Perennial

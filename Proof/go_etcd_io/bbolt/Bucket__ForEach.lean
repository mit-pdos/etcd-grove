/-
The proof of `Spec/go_etcd_io/bbolt/Bucket__ForEach.lean` (auth-schema-srv port, 2026-11-19): the
transaction's `db` field is not nil (a writer's `isBoltP`, a reader's `rdTxK`), then the public
`Bucket.Cursor`, `Cursor.First` and `Cursor.Next` over the bucket's entries, the visitor on each.
The loop holds `I i`, the cursor at the `i`-th entry while there is one, and `curAt` of the `i`-th.
-/
module

public import Spec.go_etcd_io.bbolt.Bucket__ForEach
public import Spec.go_etcd_io.bbolt.Bucket__Cursor
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next
public import Proof.go_etcd_io.bbolt.Read.Iter
public import Proof.go_etcd_io.bbolt.Inv.Ctx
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

/-- The transaction's `db` field, not nil (either kind), out of `boltTx` and back. -/
private theorem boltTx_db_nn [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc)
    (γ : BoltName) (q : Qp) (T : TxView) :
    boltTx (GF := GF) tx γ q T ⊢ ∃ (d : Loc) (dq : DFrac), tx.[Tx, go!"db"] ↦{dq} d ∗ ⌜d ≠ null⌝ ∗
      (tx.[Tx, go!"db"] ↦{dq} d -∗ boltTx tx γ q T) := by
  unfold boltTx boltTxDef
  split
  · iintro ⟨%db, %p, %sp, %t0, %r, %c, %X, %Hc, #Hreg, #Hb, Hv, Hex, Hw⟩
    ihave #Hcore : BC.core (GF := GF) ⟨bnsOf γ.gs γ.lvl, γ.ns, db, p, sp, t0⟩ $$ []
    · unfold BC.core; unfold isBoltP; icases Hb with ⟨$, -⟩
    ihave %Hnn := BC.core_db_nonnull _ $$ Hcore
    unfold wtxFrac
    icases Hw with ⟨Hh, Hf, Hvc, Hst, Hbk, Hnl, Hdb, Hm, Hln, #Hvo, %Hok⟩
    iexists r.db, _
    iframe Hdb
    isplitr
    · ipureintro; rw [Hc.2.1]; exact Hnn
    iintro Hdb
    iexists db, p, sp, t0, r, c, X
    iframe Hreg Hb Hv Hex
    isplitr
    · ipureintro; exact Hc
    iframe Hh Hf Hvc Hst Hbk Hnl Hdb Hm Hvo
    iframe Hln; ipureintro; exact Hok
  · iintro ⟨%db', Hr, #Hb'⟩
    ihave Hr := (rdTx_rdTxK _ _ tx .loan q T).1 $$ Hr
    icases Hr with ⟨%K, %v, %HK, Hk⟩
    icases rdTxK_db_acc K tx .loan q T v $$ Hk with ⟨%dd, Hdb, %Hnn, Hcl⟩
    iexists K.db, dd
    iframe Hdb
    isplitr
    · ipureintro; exact Hnn
    iintro Hdb
    ihave Hk := Hcl $$ Hdb
    iexists db'
    iframe Hb'
    iapply (rdTx_rdTxK _ _ tx .loan q T).2
    iexists K, v
    iframe
    ipureintro; exact HK

/-- `curAt` past the entries: the key is nil. -/
private theorem curAt_end [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName)
    (es : List BoltEnt) (i : Nat) (k v : GoSlice) (hk : k ≠ slice.nil) :
    curAt (GF := GF) tx γ es i k v ⊢ ⌜i < es.length⌝ := by
  unfold curAt
  split
  · rename_i e he
    iintro -; ipureintro
    exact (List.getElem?_eq_some_iff.mp he).1
  · iintro %H; exact absurd H.1 hk

/-- `curAt` with a nil key: past the entries. -/
private theorem curAt_nil [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (γ : BoltName)
    (es : List BoltEnt) (i : Nat) (v : GoSlice) :
    curAt (GF := GF) tx γ es i slice.nil v ⊢ ⌜es.length ≤ i⌝ := by
  unfold curAt
  split
  · iintro ⟨%H, -⟩; exact absurd rfl H
  · rename_i he
    iintro -; ipureintro
    exact List.getElem?_eq_none_iff.mp he

/-- A single cursor loop for both contracts. The usual contract allows a
writer. A reader over a plain bucket supplies a non-nil slice at every visit. -/
theorem Bucket.ForEach.wp_proofWith [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (plain : Bool) (tx : Loc) (γ : BoltName) (q : Qp) (T : TxView)
    (b : Loc) (n : GoString) (m : BktData) (fn : GoFunc) (I : Nat → IProp GF)
    (E : Nat → GoInterface → IProp GF)
    (hcur : {{ boltTx (GF := GF) tx γ q T ∗ boltBkt tx γ b n (T.gen n) ∗ ⌜T.cur.lookup n = some m⌝ }}
        (App (Val (b @!! go.GoType.PointerType Bucket.ty @!! go!"Cursor")) (Val #()))
      {{ (c : Loc), RET #c; boltTx tx γ q T ∗
        rdCursor plain (bnsOf γ.gs γ.lvl) tx c T (bktEnts m) none }})
    (hfst : ∀ c : Loc,
      {{ boltTx (GF := GF) tx γ q T ∗ rdCursor plain (bnsOf γ.gs γ.lvl) tx c T (bktEnts m) none }}
        (App (Val (c @!! go.GoType.PointerType Cursor.ty @!! go!"First")) (Val #()))
      {{ (k v : GoSlice), RET (PairV #k #v); boltTx tx γ q T ∗
        rdCursor plain (bnsOf γ.gs γ.lvl) tx c T (bktEnts m) (some 0) ∗
        rdAt plain tx γ (bktEnts m) 0 k v }})
    (hnx : ∀ (c : Loc) (p : Nat),
      {{ boltTx (GF := GF) tx γ q T ∗ rdCursor plain (bnsOf γ.gs γ.lvl) tx c T (bktEnts m) (some p) }}
        (App (Val (c @!! go.GoType.PointerType Cursor.ty @!! go!"Next")) (Val #()))
      {{ (k v : GoSlice), RET (PairV #k #v); boltTx tx γ q T ∗
        rdCursor plain (bnsOf γ.gs γ.lvl) tx c T (bktEnts m)
          (some (if p + 1 < (bktEnts m).length then p + 1 else p)) ∗
        rdAt plain tx γ (bktEnts m) (p + 1) k v }}) :
  {{ boltTx (GF := GF) tx γ q T ∗ boltBkt tx γ b n (T.gen n) ∗ ⌜T.cur.lookup n = some m⌝ ∗ I 0 ∗
      □ (∀ (i : Nat) (k v : GoSlice),
          {{ ⌜i < (bktEnts m).length⌝ ∗ (if plain then iprop(⌜v ≠ slice.nil⌝ ∗ I i ∗
                curAt tx γ (bktEnts m) i k v ∗ boltTx tx γ q T)
             else iprop(I i ∗ curAt tx γ (bktEnts m) i k v ∗ boltTx tx γ q T)) }}
            (App (App (Val #fn) (Val #k)) (Val #v))
          {{ (err : GoInterface), RET #err; boltTx tx γ q T ∗
              ((⌜err = interface.nil⌝ ∗ I (i + 1)) ∨ (⌜err ≠ interface.nil⌝ ∗ E i err)) }}) }}
    (App (Val (b @!! go.GoType.PointerType Bucket.ty @!! go!"ForEach")) (Val #fn))
  {{ (err : GoInterface), RET #err; boltTx tx γ q T ∗
      ((⌜err = interface.nil⌝ ∗ I (bktEnts m).length) ∨
       (∃ i : Nat, ⌜err ≠ interface.nil ∧ i < (bktEnts m).length⌝ ∗ E i err)) }} := by
  wp_start as ⟨Ht, #Hb, %Hm, HI, #Hfn⟩
  ihave #Hbtx : b.[Bucket, go!"tx"] ↦□ tx $$ []
  · unfold boltBkt boltBktDef; icases Hb with ⟨%r, -, #H, -⟩; iexact H
  icases boltTx_db_nn tx γ q T $$ Ht with ⟨%d, %dq, Hdb, %Hnn, Hcl⟩
  wp_auto
  simp only [decide_eq_false Hnn]
  wp_auto
  ihave Ht := Hcl $$ Hdb
  wp_apply hcur $$ [Ht] as %c ⟨Ht, Hc⟩
  · iframe; iframe #; ipureintro; exact Hm
  try wp_auto
  wp_apply hfst c $$ [Ht Hc] as %k0 %v0 ⟨Ht, Hc, #Hcur⟩
  · iframe
  try wp_auto
  ihave IH : (∃ (i : Nat) (p : Nat) (k vl : GoSlice),
      "k" ∷ k_ptr ↦ k ∗ "v" ∷ v_ptr ↦ vl ∗ "Ht" ∷ boltTx tx γ q T ∗
      "Hc" ∷ rdCursor plain (bnsOf γ.gs γ.lvl) tx c T (bktEnts m) (some p) ∗ "HI" ∷ I i ∗
      "#Hcur" ∷ rdAt plain tx γ (bktEnts m) i k vl ∗
      "%Hp" ∷ ⌜i ≤ (bktEnts m).length ∧ (i < (bktEnts m).length → p = i)⌝ : IProp GF)
    $$ [k v Ht Hc HI]
  · iexists 0, 0, k0, v0
    simp only [named]
    iframe; iframe #
    ipureintro; exact ⟨Nat.zero_le _, fun _ => trivial⟩
  wp_for IH
  ihave #Hentry : (curAt tx γ (bktEnts m) i k vl ∗
      ⌜plain = true → i < (bktEnts m).length → vl ≠ slice.nil⌝ : IProp GF) $$ []
  · unfold rdAt
    cases plain <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · iframe Hcur; ipureintro; simp
    icases Hcur with ⟨#Hca, %hv⟩
    iframe Hca
    ipureintro; exact fun _ => hv
  icases Hentry with ⟨#Hat, %hnn⟩
  cleanup_bool_decide
  by_cases hkn : k = slice.nil
  · simp only [hkn, _root_.decide_true, Bool.not_true, intoVal_eq_iff, Bool.false_eq_true,
      _root_.decide_false, ↓reduceIte]
    wp_auto
    ihave %Hle := curAt_nil tx γ (bktEnts m) i vl $$ Hat
    have hi : i = (bktEnts m).length := Nat.le_antisymm Hp.1 Hle
    iapply HΦ
    iframe
    ileft
    rw [← hi]
    iframe
    ipureintro; rfl
  · simp only [hkn, _root_.decide_false, Bool.not_false, _root_.decide_true, ↓reduceIte]
    ihave %Hlt := curAt_end tx γ (bktEnts m) i k vl hkn $$ Hat
    have hp := Hp.2 Hlt
    subst hp
    wp_auto
    wp_apply Hfn $$ %p %k %vl [Ht HI] as %err ⟨Ht, HIE⟩
    · isplitr
      · ipureintro; exact Hlt
      cases plain <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iframe HI Hat Ht
      iframe HI Hat Ht
      ipureintro; exact hnn rfl Hlt
    try wp_auto
    cases err with
    | ok ie =>
      icases HIE with (⟨%He, -⟩ | ⟨%He, HE⟩)
      · cases He
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      iright
      iexists p
      iframe
      ipureintro; exact ⟨He, Hlt⟩
    | nil =>
      icases HIE with (⟨-, HI⟩ | ⟨%He, -⟩)
      rotate_left
      · exact absurd rfl He
      wp_auto
      wp_for_post
      wp_apply hnx c p $$ [Ht Hc] as %k' %v' ⟨Ht, Hc, #Hcur'⟩
      · iframe
      try wp_auto
      iframe
      iexists p + 1, (if p + 1 < (bktEnts m).length then p + 1 else p), k', v'
      simp only [named]
      iframe; iframe #
      ipureintro
      refine ⟨Hlt, fun h => ?_⟩
      simp [h]

theorem Bucket.ForEach.wp_proof
    (hcur : Bucket.Cursor.spec (GF := GF) (hG := hG))
    (hfst : Cursor.First.spec (GF := GF) (hG := hG))
    (hnx : Cursor.Next.spec (GF := GF) (hG := hG)) :
    Bucket.ForEach.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q T b n m fn I E
  exact Bucket.ForEach.wp_proofWith false tx γ q T b n m fn I E
    (hcur tx γ q T b n m)
    (fun c => hfst tx c γ q T (bktEnts m) none)
    (fun c p => hnx tx c γ q T (bktEnts m) (some p))

end proof

end bbolt
end EtcdGrove
end Perennial

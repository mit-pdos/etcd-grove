/- The pinned ForEach implementation for one entry removed by its visitor.
This is a property of the concrete cursor loop. The general ForEach API
still requires a visitor that preserves the bucket. -/
module

public import Spec.go_etcd_io.bbolt.Bucket__ForEach
import Proof.go_etcd_io.bbolt.Read.Ents
import Proof.go_etcd_io.bbolt.NextSoleLinked
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.bbolt

open Fs Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

/- The client proves that the base bucket also has at most one entry
from membership and the strict order on enumerated keys. -/
theorem soleEntry_mem (m : BktData) (e : BoltEnt) : e ∈ bktEnts m ↔ m !! e.1 = some e.2 :=
  Ents.mem_bktEnts m e

theorem soleEntry_ordered (m : BktData) :
    (bktEnts m).Pairwise (fun a b => go.GoStringLt a.1 b.1) := Ents.bktEnts_sorted m

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.bbolt.Assumptions]

/-- The visitor receives the key and value slices of the sole entry along
with the live writer. Its deletion keeps the bucket's generation. The move
after that deletion ends the walk and returns the visitor's postcondition. -/
theorem Bucket.ForEach.wp_proofSole (tx : Loc) (γ : BoltName) (T : TxView)
    (b : Loc) (n : GoString) (m : BktData) (e : BoltEnt) (fn : GoFunc) (P Q : IProp GF)
    (hrw : T.rw = true) (hm : T.cur !! n = some m) (he : bktEnts m = [e])
    (hs : (bktEnts ((T.base !! n).getD ∅)).length ≤ 1) :
    {{ boltTx tx γ 1 T ∗ boltBkt tx γ b n (T.gen n) ∗ P ∗
        □ ∀ (k v : GoSlice),
          {{ P ∗ boltTx tx γ 1 T ∗ ⌜k ≠ slice.nil⌝ ∗ txBytes tx γ k e.1 ∗ txBytes tx γ v e.2 }}
            (App (App (Val #fn) (Val #k)) (Val #v))
          {{ RET #GoInterface.nil; boltTx tx γ 1 (T.setBkt n (m.delete e.1)) ∗ Q }} }}
      (App (Val (b @!! go.GoType.PointerType Bucket.ty @!! go!"ForEach")) (Val #fn))
    {{ RET #GoInterface.nil; boltTx tx γ 1 (T.setBkt n (m.delete e.1)) ∗ Q }} := by
  wp_start as ⟨Ht, #Hb, HP, #Hfn⟩
  ihave #Hbtx : b.[Bucket, go!"tx"] ↦□ tx $$ []
  · unfold boltBkt boltBktDef; icases Hb with ⟨%r, -, #H, -⟩; iexact H
  iunfold boltTx at Ht
  ihave Ht := (boltTxDef_wtxWQ _ _ tx 1 T hrw).1 $$ Ht
  icases Ht with ⟨%K, %r, %cv, %X, %HK, #Hfull, #Hvo, Hv, Hw, Hst, %Hf⟩
  icases wtxWQ_db_acc K tx r true 1 X $$ Hw with ⟨Hdb, %Hnn, Hcl⟩
  wp_auto
  simp only [decide_eq_false Hnn]
  wp_auto
  ihave Hw := Hcl $$ Hdb
  ihave Ht : boltTx tx γ 1 T $$ [Hw Hv Hst]
  · unfold boltTx
    iapply (boltTxDef_wtxWQ _ _ tx 1 T hrw).2
    iexists K, r, cv, X
    iframe Hw Hv Hst Hfull Hvo %HK %Hf
  wp_apply Bucket.wp_Cursor tx γ 1 T b n m $$ [$Ht $Hb] as %c ⟨Ht, Hc⟩
  · ipureintro; exact hm
  try wp_auto
  wp_apply Cursor.wp_First tx c γ 1 T (bktEnts m) none $$ [$Ht $Hc] as %k0 %v0 ⟨Ht, Hc, #Hcur⟩
  try wp_auto
  rw [he]
  unfold curAt
  simp only [List.getElem?_cons_zero]
  icases Hcur with ⟨%hk, #Hk, #Hv⟩
  ihave IH : (∃ (k vl : GoSlice), "k" ∷ k_ptr ↦ k ∗ "v" ∷ v_ptr ↦ vl ∗
      "Hphase" ∷ ((⌜k = k0 ∧ vl = v0⌝ ∗ P ∗ boltTx tx γ 1 T ∗ boltCur tx γ c T [e] (some 0)) ∨
        (⌜k = slice.nil⌝ ∗ boltTx tx γ 1 (T.setBkt n (m.delete e.1)) ∗ Q)) : IProp GF)
    $$ [k v HP Ht Hc]
  · iexists k0, v0
    simp only [named]
    iframe k v
    ileft
    iframe HP Ht Hc
    ipureintro; constructor <;> trivial
  wp_for IH
  cleanup_bool_decide
  icases Hphase with (⟨%hkv, HP, Ht, Hc⟩ | ⟨%hkn, Ht, HQ⟩)
  · obtain ⟨rfl, rfl⟩ := hkv
    simp only [hk, _root_.decide_false, Bool.not_false, _root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply Hfn $$ %k %vl [$HP $Ht $Hk $Hv] as ⟨Ht, HQ⟩
    · ipureintro; exact hk
    wp_for_post
    wp_apply Cursor.Next.wp_proofSole tx c γ 1 T n m e hrw hm he hs $$ [$Ht $Hc] as Ht
    try wp_auto
    iframe
    iexists slice.nil, slice.nil
    simp only [named]
    iframe k v
    iright
    iframe Ht HQ
  · simp only [hkn, _root_.decide_true, Bool.not_true, intoVal_eq_iff, Bool.false_eq_true,
      _root_.decide_false, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe Ht HQ

end Perennial.EtcdGrove.bbolt

/-
**A read transaction's entries fit bbolt's entry bound**: the `…Def` law of `Api.lean`'s
`boltTx_fit`. Every entry of a bucket of a reader's view is element `i` of a leaf page of the
bucket (its inline page, or a leaf of its tree); the committed tree's `rootShape` (`treeOK`, which
`fileHolds` and every commit keep) gives that element a non-empty key and `entryBytesFit` of its
sizes, whose second conjunct is `ksize + vsize ≤ bboltEntryMax`; the page's `leafWF` makes the key
and value read the element's whole sizes.
-/
module

public import Proof.go_etcd_io.bbolt.Inv.TxSize
public import Proof.go_etcd_io.bbolt.Read.GetFacts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

namespace TxFit

section pure
variable [GooseExts]

/-- An entry of a leaf of a top-level bucket of a well-formed view has a non-empty key, and its
key and value together are within `bboltEntryMax` (`rootShape`, with the leaf's `leafWF`). -/
theorem rd_top_fit (v : View) (hv : viewWF v) (n : GoString) (bv : List w8)
    (hn : (n, bv) ∈ treeEntries v.pages v.root) (pg : List w8) (hpg : pg ∈ bktLeaves v.pages bv)
    (i : Nat) (hi : i < pageCount pg) :
    0 < (leafKey pg i).length ∧
      (leafKey pg i).length + (leafValue pg i).length ≤ bboltEntryMax := by
  have hok := rBktOK_of v hv bv (Or.inr ⟨n, hn⟩)
  obtain ⟨C, hokC, hvC⟩ := hv
  have hpv : v.pages = C.pages := by rw [← hvC]; rfl
  have hrv : v.root = C.root := by rw [← hvC]; rfl
  unfold rBktOK rTree at hok
  rw [hpv] at hok hpg
  rw [hpv, hrv] at hn
  obtain ⟨⟨hw, -, hk, -⟩, -, -, -, hshape, -⟩ := hokC
  unfold treeEntries treeLeaves at hn
  obtain ⟨rpg, hrpg, hent⟩ := List.mem_flatMap.mp hn
  obtain ⟨rid, -, -, hro, hrpid, hrfl, -, -⟩ :=
    leavesF_page C.pages C.hwm _ _ _ _ hw hk rpg hrpg
  unfold leafEnts at hent
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hent
  rw [List.mem_range] at hj
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  have hsh := (hshape rid rpg hro hrpid hrfl j hj).2.2.2 pg
  have hbl : bktLeafPg C.pages (leafValue rpg j) pg ∧ leafWF pg pg.length := by
    obtain ⟨-, ht, hkk⟩ := hok
    unfold bktLeaves at hpg
    by_cases h0 : inBucketRoot (leafValue rpg j) = 0
    · rw [if_pos h0, List.mem_singleton] at hpg
      rcases ht with ⟨-, -, -, hl⟩ | ⟨h0', -⟩
      · subst hpg; exact ⟨Or.inl ⟨h0, rfl⟩, hl⟩
      · exact absurd h0 h0'
    · rw [if_neg h0] at hpg
      rcases ht with ⟨h0', _⟩ | ⟨_, hwm, htw⟩
      · exact absurd h0' h0
      obtain ⟨id', lo', hi', ho, hpid, hfl, hpt, -⟩ :=
        leavesF_page C.pages hwm _ _ _ _ htw (hkk h0) pg hpg
      refine ⟨Or.inr ⟨h0, id', ho, hpid, hfl⟩, ?_⟩
      cases hpt with
      | leaf _ _ _ hlw _ => exact hlw
      | branch _ _ hf _ _ => rw [hfl] at hf; simp [branchPageFlag, leafPageFlag] at hf
  obtain ⟨-, hk0, hfit⟩ := hsh hbl.1 i hi
  have hb := (hbl.2.2.2.1 i hi).1
  have hkl : (leafKey pg i).length = leafKsize pg i := by
    unfold leafKey bytesAt; simp only [List.length_take, List.length_drop]; omega
  have hvl : (leafValue pg i).length = leafVsize pg i := by
    unfold leafValue bytesAt; simp only [List.length_take, List.length_drop]; omega
  rw [hkl, hvl]
  exact ⟨hk0, hfit.2.1⟩

/-- **Every entry of a bucket of a well-formed view** has a non-empty key, and its key and value
together are within `bboltEntryMax`. -/
theorem View.data_ent_fit (v : View) (hv : viewWF v) :
    ∀ (n : GoString) (m : BktData) (k x : GoString), v.data.lookup n = some m →
      m.lookup k = some x → 0 < k.length ∧ k.length + x.length ≤ bboltEntryMax := by
  intro n m k x hm hx
  unfold View.data at hm
  have hmem := TxSize.ofList_lookup_mem _ _ _ hm
  obtain ⟨⟨n0, bv⟩, he, heq⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨-, rfl⟩ := heq
  unfold bktOfPage at hx
  have hkx := TxSize.ofList_lookup_mem _ _ _ hx
  unfold bktEntries at hkx
  obtain ⟨pg, hpg, hent⟩ := List.mem_flatMap.1 hkx
  unfold leafEnts at hent
  obtain ⟨i, hi, hie⟩ := List.mem_map.1 hent
  rw [List.mem_range] at hi
  simp only [Prod.mk.injEq] at hie
  obtain ⟨rfl, rfl⟩ := hie
  exact rd_top_fit v hv n0 bv he pg hpg i hi

/-- **The name of a top-level bucket of a well-formed view** is non-empty and within `maxKeySize`
(`rootShape`'s bound of the root leaf element holding it, with the page's `leafWF`). -/
theorem rd_top_name (v : View) (hv : viewWF v) (n : GoString) (bv : List w8)
    (hn : (n, bv) ∈ treeEntries v.pages v.root) :
    0 < n.length ∧ n.length ≤ maxKeySize := by
  obtain ⟨C, hokC, hvC⟩ := hv
  have hpv : v.pages = C.pages := by rw [← hvC]; rfl
  have hrv : v.root = C.root := by rw [← hvC]; rfl
  rw [hpv, hrv] at hn
  obtain ⟨⟨hw, -, hk, -⟩, -, -, -, hshape, -⟩ := hokC
  unfold treeEntries treeLeaves at hn
  obtain ⟨rpg, hrpg, hent⟩ := List.mem_flatMap.mp hn
  obtain ⟨rid, -, -, hro, hrpid, hrfl, hpt, -⟩ :=
    leavesF_page C.pages C.hwm _ _ _ _ hw hk rpg hrpg
  unfold leafEnts at hent
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hent
  rw [List.mem_range] at hj
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have hsh := (hshape rid rpg hro hrpid hrfl j hj).2.1
  have hlw : leafWF rpg rpg.length := by
    cases hpt with
    | leaf _ _ _ hlw _ => exact hlw
    | branch _ _ hf _ _ => rw [hrfl] at hf; simp [branchPageFlag, leafPageFlag] at hf
  have hb := (hlw.2.2.1 j hj).1
  have hkl : (leafKey rpg j).length = leafKsize rpg j := by
    unfold leafKey bytesAt; simp only [List.length_take, List.length_drop]; omega
  rw [hkl]
  exact hsh

/-- **Every bucket name of a well-formed view** is non-empty and within `maxKeySize`. -/
theorem View.data_names (v : View) (hv : viewWF v) :
    ∀ (n : GoString) (m : BktData), v.data.lookup n = some m →
      0 < n.length ∧ n.length ≤ maxKeySize := by
  intro n m hm
  unfold View.data at hm
  have hmem := TxSize.ofList_lookup_mem _ _ _ hm
  obtain ⟨⟨n0, bv⟩, he, heq⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, -⟩ := heq
  exact rd_top_name v hv n0 bv he

end pure

end TxFit

section tx
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **`boltTx_fit`'s definition-level law**: every entry of a bucket of a read transaction's
snapshot has a non-empty key and fits `bboltEntryMax` (`TxFit.View.data_ent_fit`, over the
reader's well-formed view). -/
theorem boltTxDef_fit_ro (B : BNs) (N : Namespace) (tx : Loc) (q : Qp) (D : Data) :
    boltTxDef (GF := GF) B N tx q (TxView.ro D) ⊢
      ⌜∀ (n : GoString) (m : BktData) (k x : GoString), D.lookup n = some m →
        m.lookup k = some x → 0 < k.length ∧ k.length + x.length ≤ bboltEntryMax⌝ := by
  unfold boltTxDef
  rw [ite_eq_right_iff.mpr (by simp [TxView.ro])]
  unfold rdTx rtxFrac
  iintro ⟨%db', ⟨%db, %p, %sp, %t0, %r, %c, %v, %mv, %k, -, -, -, -, -,
    ⟨%t, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hf⟩, -⟩, -⟩
  ipureintro
  have hT : TxView.ro D = TxView.ro v.data := Hf.1
  have hD : D = v.data := by
    have := congrArg TxView.cur hT; simpa [TxView.ro] using this
  rw [hD]
  exact TxFit.View.data_ent_fit v Hf.2.1

open Iris.ProofMode in
/-- **`boltTx_names`' definition-level law**: every bucket name of a read transaction's snapshot is
non-empty and within `maxKeySize` (`TxFit.View.data_names`, over the reader's well-formed view). -/
theorem boltTxDef_names_ro (B : BNs) (N : Namespace) (tx : Loc) (q : Qp) (D : Data) :
    boltTxDef (GF := GF) B N tx q (TxView.ro D) ⊢
      ⌜∀ (n : GoString) (m : BktData), D.lookup n = some m →
        0 < n.length ∧ n.length ≤ maxKeySize⌝ := by
  unfold boltTxDef
  rw [ite_eq_right_iff.mpr (by simp [TxView.ro])]
  unfold rdTx rtxFrac
  iintro ⟨%db', ⟨%db, %p, %sp, %t0, %r, %c, %v, %mv, %k, -, -, -, -, -,
    ⟨%t, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hf⟩, -⟩, -⟩
  ipureintro
  have hT : TxView.ro D = TxView.ro v.data := Hf.1
  have hD : D = v.data := by
    have := congrArg TxView.cur hT; simpa [TxView.ro] using this
  rw [hD]
  exact TxFit.View.data_names v Hf.2.1

end tx

end bbolt
end EtcdGrove
end Perennial

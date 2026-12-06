/-
The public reader cursor triples' (U6h, `notes/bbolt-proof-plan.md`) frame: a reader's
`boltTx`/`boltCur` opened into the internal specs' resources (`rdTxK`, the cursor's bucket `rBktP`,
its stack, `rCurPos`) with the bucket's facts (`rBktOK`, its entries the cursor's `es`, plain), and
closed at a new position (`rdCur_open`); a reader's key/value result as the public `curAt`
(`rKV_curAt`, `rCurKV_curAt`).
-/
module

public import Proof.go_etcd_io.bbolt.Read.Pub
public import Proof.go_etcd_io.bbolt.Read.GetFacts
public import Proof.go_etcd_io.bbolt.Read.CurPos
public import Proof.go_etcd_io.bbolt.Commit.CheckSplit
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

section pubR
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance rBktP_discard_persistent_pubR (v : View) (tx b : Loc) (bv : List w8) (ibp pp : Loc) :
    Persistent (rBktP (GF := GF) v tx b DFrac.discard bv ibp pp) := by
  unfold rBktP locOwn; infer_instance

open Ents in
/-- A list of entries with distinct keys, sorted as `bktEnts` sorts, is strictly sorted. -/
theorem mergeSort_esSorted (L : List BoltEnt) (hn0 : (L.map Prod.fst).Nodup) :
    esSorted (L.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))) := by
  unfold esSorted
  have hn : ((L.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))).map Prod.fst).Nodup :=
    (((List.mergeSort_perm L _).map Prod.fst).nodup_iff).2 hn0
  have hle : (L.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))).Pairwise
      (fun a b => (!decide (go.GoStringLt b.1 a.1)) = true) := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at *
      intro h3
      rcases Classical.em (go.GoStringLt b.1 a.1) with h | h
      · exact h1 h
      · rcases Classical.em (go.GoStringLt c.1 b.1) with h' | h'
        · exact h2 h'
        · have e1 := Classical.byContradiction fun hne : ¬ (a.1 = b.1 ∨ go.GoStringLt a.1 b.1) => by
            exact hne (by
              rcases Classical.em (go.GoStringLt a.1 b.1) with h4 | h4
              · exact Or.inr h4
              · exact Or.inl (go.goStringLt_eq_of_not_lt h4 h))
          rcases e1 with e1 | e1
          · rw [e1] at h3; exact h2 h3
          · exact h2 (go.goStringLt_trans h3 e1)
    · intro a b
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Bool.or_eq_true]
      rcases Classical.em (go.GoStringLt b.1 a.1) with h | h
      · right; exact go.goStringLt_asymm h
      · left; exact h
  rw [List.Nodup, List.pairwise_map] at hn
  refine (hle.and hn).imp (fun ⟨h1, h2⟩ => ?_)
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
  rcases Classical.em (go.GoStringLt _ _) with h | h
  · exact h
  · exact absurd (go.goStringLt_eq_of_not_lt h h1) h2

open Ents in
/-- `rootCurEnts` is strictly sorted. -/
theorem rootCurEnts_sorted (D : Data) : esSorted (rootCurEnts D) := by
  unfold rootCurEnts
  apply mergeSort_esSorted
  rw [List.map_map]
  exact GMap.toList_keys_nodup D

/-- The members of `rootCurEnts D`: each bucket name of `D`, with the empty value. -/
theorem mem_rootCurEnts (D : Data) (e : BoltEnt) :
    e ∈ rootCurEnts D ↔ e.2 = [] ∧ ∃ m, D !! e.1 = some m := by
  unfold rootCurEnts
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨k, m⟩, hm, rfl⟩
    exact ⟨rfl, m, (GMap.mem_toList D k m).1 hm⟩
  · rintro ⟨h2, m, hm⟩
    refine ⟨(e.1, m), (GMap.mem_toList D e.1 m).2 hm, ?_⟩
    obtain ⟨e1, e2⟩ := e
    simp only at h2 ⊢
    rw [h2]

open Ents TreeEnts in
/-- **A reader's root entries in order** (`Tx.Cursor`'s `es`): the root's leaves' entries, each with
the empty value. -/
theorem rd_rootCurEnts (v : View) (hv : viewWF v) :
    rootCurEnts v.data = (bktEntries v.pages (rootVal v)).map (fun e => (e.1, ([] : GoString))) := by
  have hlv := bktLeaves_rootVal v hv
  have hbe : bktEntries v.pages (rootVal v) = treeEntries v.pages v.root := by
    unfold bktEntries treeEntries; rw [hlv]
  rw [hbe]
  obtain ⟨C, hok, hvC⟩ := hv
  have hpv : v.pages = C.pages := by rw [← hvC]; rfl
  have hrv : v.root = C.root := by rw [← hvC]; rfl
  have hsorted : esSorted (treeEntries C.pages C.root) :=
    leavesF_sorted C hok _ _ _ _ hok.1.2.2.1
  rw [← hpv, ← hrv] at hsorted
  have hnd : ((treeEntries v.pages v.root).map fun e => (e.1, bktOfPage v.pages e.2)).Pairwise
      (fun a b => a.1 ≠ b.1) := by
    rw [List.pairwise_map]
    exact hsorted.imp (fun hab heq => by rw [heq] at hab; exact go.goStringLt_irrefl _ hab)
  apply sorted_ext _ _ (rootCurEnts_sorted _)
  · unfold esSorted; rw [List.pairwise_map]; exact hsorted
  intro x
  rw [mem_rootCurEnts]
  constructor
  · rintro ⟨hx2, m, hm⟩
    unfold View.data at hm
    obtain ⟨y, hy, hye⟩ := List.mem_map.1 ((ofList_lookup_iff _ hnd x.1 m).1 hm)
    refine List.mem_map.2 ⟨y, hy, ?_⟩
    obtain ⟨x1, x2⟩ := x
    simp only [Prod.mk.injEq] at hye hx2 ⊢
    exact ⟨hye.1, hx2.symm⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    refine ⟨rfl, bktOfPage v.pages y.2, ?_⟩
    unfold View.data
    exact (ofList_lookup_iff _ hnd y.1 _).2 (List.mem_map.2 ⟨y, hy, rfl⟩)

open TreeEnts in
/-- **The root's leaves hold buckets only** (`rootShape`): every element's flags are
`bucketLeafFlag`. -/
theorem rd_root_flagged (v : View) (hv : viewWF v) (pg : List w8)
    (hpg : pg ∈ bktLeaves v.pages (rootVal v)) (i : Nat) (hi : i < pageCount pg) :
    leafFlags pg i % 2 = 1 := by
  rw [bktLeaves_rootVal v hv] at hpg
  obtain ⟨C, hokC, hvC⟩ := hv
  have hpv : v.pages = C.pages := by rw [← hvC]; rfl
  have hrv : v.root = C.root := by rw [← hvC]; rfl
  rw [hpv, hrv] at hpg
  obtain ⟨⟨hw, -, hk, -⟩, -, -, -, hshape, -⟩ := hokC
  unfold treeLeaves at hpg
  obtain ⟨rid, -, -, hro, hrpid, hrfl, -, -⟩ := leavesF_page C.pages C.hwm _ _ _ _ hw hk pg hpg
  have := (hshape rid pg hro hrpid hrfl i hi).1
  unfold bucketLeafFlag at this
  exact this

/-- The root's page is never `0` (not inline). -/
theorem rootVal_ne (v : View) (hv : viewWF v) : inBucketRoot (rootVal v) ≠ 0 := by
  intro h
  have := bktLeaves_rootVal v hv
  obtain ⟨C, hok, hvC⟩ := hv
  have hrv : v.root = C.root := by rw [← hvC]; rfl
  obtain ⟨⟨hw, -⟩, -⟩ := hok
  have hr0 : C.root ≠ 0 := by cases hw with | page _ _ h2 _ _ _ _ _ => omega
  have hlt : C.root < 2 ^ 64 := by
    cases hw with
    | page _ pg _ _ hpg hid _ _ => rw [← hid]; unfold pageId; exact BitVec.isLt _
  rw [inBucketRoot_rootVal, hrv, Nat.mod_eq_of_lt hlt] at h
  exact hr0 h

/-- **The facts of a reader cursor's bucket**: well-formed (`rBktOK`), and either its entries the
cursor's `es`, plain (a top-level bucket holds no nested bucket), or (the root, B3) its entries the
cursor's `es` with empty values, all bucket entries. -/
def rdCurFacts (v : View) (bv : List w8) (es : List BoltEnt) : Prop :=
  viewWF v ∧ rBktOK v bv ∧
    ((es = bktEntries v.pages bv ∧
      ∀ pg ∈ bktLeaves v.pages bv, ∀ i < pageCount pg, leafFlags pg i % 2 = 0) ∨
     (es = (bktEntries v.pages bv).map (fun e => (e.1, ([] : GoString))) ∧
      ∀ pg ∈ bktLeaves v.pages bv, ∀ i < pageCount pg, leafFlags pg i % 2 = 1))

/-- A reader cursor's entries are as many as its positions. -/
theorem rdCurFacts_len (v : View) (bv : List w8) (es : List BoltEnt) (hf : rdCurFacts v bv es) :
    es.length = (rEnts v bv).length := by
  obtain ⟨-, -, hm⟩ := hf
  rcases hm with ⟨hes, -⟩ | ⟨hes, -⟩
  · rw [hes, rEnts_length]
  · rw [hes, List.length_map, rEnts_length]

/-- A reader cursor's search index is its bucket's entries' (the keys are the same). -/
theorem rdCurFacts_seekIdx (v : View) (bv : List w8) (es : List BoltEnt) (kb : GoString)
    (hf : rdCurFacts v bv es) : seekIdx es kb = seekIdx (bktEntries v.pages bv) kb := by
  obtain ⟨-, -, hm⟩ := hf
  rcases hm with ⟨hes, -⟩ | ⟨hes, -⟩
  · rw [hes]
  · rw [hes]; unfold seekIdx; rw [List.takeWhile_map, List.length_map]; rfl

/-- A non-inline bucket's page field is nil. -/
theorem rBktP_pp (v : View) (tx b : Loc) (dq : DFrac) (bv : List w8) (ibp pp : Loc)
    (h : inBucketRoot bv ≠ 0) :
    rBktP (GF := GF) v tx b dq bv ibp pp ⊢ rBktP v tx b dq bv ibp pp ∗ ⌜pp = null⌝ := by
  unfold rBktP
  simp only [h, ↓reduceIte]
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, %Hpp⟩
  isplitl [H1 H2 H3 H4 H5 H6 H7]
  · iframe; ipureintro; exact Hpp
  · ipureintro; exact Hpp

/-- **A reader's transaction and cursor, opened** (the public reader cursor triples' frame): the
reader's `rdTxK` (at `qk`), the cursor's bucket at `dq` and stack at `rCurPos … pos`, the
registration and view (for `curAt`); closed at any new position of the same bucket. A bucket's
cursor: `rdTxK` whole and the handle's persistent bucket; the root's (B3): half of `rdTxK` and
half of its root bucket (`rdTxK_root_split`). -/
theorem rdCur_open (B : BNs) (N : Namespace) (tx c : Loc) (q : Qp) (T : TxView)
    (es : List BoltEnt) (pos : Option Nat) (hro : T.rw = false) :
    boltTxDef (GF := GF) B N tx q T ∗ boltCurDef B tx c T es pos ⊢
    ∃ (K : BC) (v : View) (r : TxReg) (b : Loc) (stk : GoSlice) (els : List elemRef)
      (bv : List w8) (ibp pp : Loc) (qk : Qp) (dq : DFrac),
      rdTxK K tx .loan qk T v ∗ rBktP v tx b dq bv ibp pp ∗ c ↦ Cursor.mk b stk ∗
      stk ↦* els ∗ ownSliceCap elemRef stk (DFrac.own 1) ∗ reg tx B r ∗ viewOf r v ∗
      ⌜r.rw = false ∧ rdCurFacts v bv es ∧ rCurPos v bv pp els pos⌝ ∗
      (∀ (stk' : GoSlice) (els' : List elemRef) (pos' : Option Nat),
        rdTxK K tx .loan qk T v -∗ rBktP v tx b dq bv ibp pp -∗ c ↦ Cursor.mk b stk' -∗
        stk' ↦* els' -∗ ownSliceCap elemRef stk' (DFrac.own 1) -∗ ⌜rCurPos v bv pp els' pos'⌝ -∗
        boltTxDef B N tx q T ∗ boltCurDef B tx c T es pos') := by
  iintro ⟨Ht, Hc⟩
  ihave Ht := (boltTx_rdTx B N tx q T hro).1 $$ Ht
  icases Ht with ⟨%db, Hr, #Hdb⟩
  ihave Hr := (rdTx_rdTxK B N tx .loan q T).1 $$ Hr
  icases Hr with ⟨%K, %v, %HK, Hk⟩
  icases (persistent_entails_left (rdTxK_view _ tx .loan q T v)) $$ Hk with ⟨Hk, %Hvw⟩
  icases rdTxK_cur_acc _ tx .loan q T v $$ Hk with ⟨%r0, -, #Hreg0, #Hvo, %Hro, Hst, Hkb⟩
  ihave Hk := Hkb $$ Hst
  obtain ⟨hKB, hKN⟩ := HK
  rw [hKB]
  obtain ⟨hT, hvwf⟩ := Hvw
  unfold boltCurDef
  icases Hc with (Hc | Hc)
  · unfold boltCurBktDef
    icases Hc with ⟨%r, %b, %n, %g, %stk, %els, %v', #Hreg, Hh, Hc, Hs, Hcap, #Hvo', %Hes, Hbr⟩
    iunfold reg at Hreg Hreg0
    icases Hreg with ⟨#Hreg, #Hreg_x⟩
    icases Hreg0 with ⟨#Hreg0, -⟩
    icombine Hreg Hreg0 gives %hr
    obtain ⟨-, rfl⟩ := hr
    simp only [Hro, Bool.false_eq_true, ite_false]
    iunfold handleFrag at Hh
    isimp only [Hro, Bool.false_eq_true, ↓reduceIte] at Hh
    icases Hh with %Hg
    icases Hbr with ⟨%bv, %ibp, %pp, #Hrb, %Hbe, %Hpos⟩
    ihave %Hvv := viewOfRdAgree_holds r v v' Hro $$ [Hvo Hvo']
    · iframe #
    subst Hvv
    obtain ⟨m, hm⟩ : ∃ m, v.data !! n = some m := by
      cases h : v.data !! n with
      | none => exact absurd h (rd_root_lookup_some v hvwf n bv Hbe)
      | some m => exact ⟨m, rfl⟩
    obtain ⟨hn, -, -⟩ := rd_bkt_data v hvwf n bv m Hbe hm
    have hes : es = bktEntries v.pages bv := by
      rw [Hes.1, hT, ← rd_bktEnts v hvwf n bv m Hbe hm]
      show bktEnts ((v.data !! n).getD ∅) = bktEnts m
      rw [hm]; rfl
    iexists K, v, r, b, stk, els, bv, ibp, pp, q, DFrac.discard
    unfold reg
    iframe; iframe #
    isplitr
    · ipureintro
      exact ⟨Hro, ⟨hvwf, rBktOK_of v hvwf bv (Or.inr ⟨n, hn⟩), Or.inl ⟨hes,
        fun pg hpg i hi => rd_top_plain v hvwf n bv hn pg hpg i hi⟩⟩, Hpos⟩
    iintro %stk' %els' %pos' Hk - Hc Hs Hcap %Hpos'
    isplitl [Hk]
    · iapply (boltTx_rdTx B N tx q T hro).2
      iexists db; iframe #
      iapply (rdTx_rdTxK B N tx .loan q T).2
      iexists K, v; iframe
      ipureintro; exact ⟨hKB, hKN⟩
    ileft
    iexists r, b, n, g, stk', els', v
    unfold handleFrag
    simp only [Hro, Bool.false_eq_true, ite_false]
    iframe; iframe #
    isplitr
    · ipureintro; exact Hg
    isplitr
    · ipureintro; exact Hes
    ipureintro; exact ⟨Hbe, Hpos'⟩
  · unfold boltCurRootDef
    icases Hc with ⟨%r, %stk, %els, %v', #Hreg, Hc, Hs, Hcap, #Hvo', %Hes, Hbr⟩
    iunfold reg at Hreg Hreg0
    icases Hreg with ⟨#Hreg, #Hreg_x⟩
    icases Hreg0 with ⟨#Hreg0, -⟩
    icombine Hreg Hreg0 gives %hr
    obtain ⟨-, rfl⟩ := hr
    isimp only [Hro, Bool.false_eq_true, ↓reduceIte] at Hbr
    icases Hbr with %Hpos
    ihave %Hvv := viewOfRdAgree_holds r v v' Hro $$ [Hvo Hvo']
    · iframe #
    subst Hvv
    icases rdTxK_root_split K tx .loan q T v $$ Hk with ⟨%ibp, %pp, Hk, Hb, Hrcl⟩
    icases rBktP_pp v tx _ _ _ ibp pp (rootVal_ne v hvwf) $$ Hb with ⟨Hb, %Hpp⟩
    subst Hpp
    have hes : es = (bktEntries v.pages (rootVal v)).map (fun e => (e.1, ([] : GoString))) := by
      rw [Hes, hT, ← rd_rootCurEnts v hvwf]; rfl
    iexists K, v, r, (txRoot (GF := GF) tx), stk, els, (rootVal v), ibp, null, q.half,
      DFrac.own q.half
    unfold reg
    iframe; iframe #
    isplitr
    · ipureintro
      exact ⟨Hro, ⟨hvwf, rBktOK_of v hvwf _ (Or.inl rfl), Or.inr ⟨hes, rd_root_flagged v hvwf⟩⟩,
        Hpos⟩
    iintro %stk' %els' %pos' Hk Hb Hc Hs Hcap %Hpos'
    ihave Hk := Hrcl $$ Hk Hb
    isplitl [Hk]
    · iapply (boltTx_rdTx B N tx q T hro).2
      iexists db; iframe #
      iapply (rdTx_rdTxK B N tx .loan q T).2
      iexists K, v; iframe
      ipureintro; exact ⟨hKB, hKN⟩
    iright
    iexists r, stk', els', v
    simp only [Hro, Bool.false_eq_true, ite_false]
    iframe; iframe #
    ipureintro; exact ⟨Hes, Hpos'⟩

/-- **A reader's entry as the public `curAt`**: the entry at a cursor position `i` (the leaf
element `(pg, idx)` of `rEnts`), read by `keyValue`, is the bucket's entry `i` (its key non-nil,
key and value live while `tx` is). -/
theorem rKV_curAt (γ : BoltName) (tx : Loc) (r : TxReg) (v : View) (bv : List w8)
    (es : List BoltEnt) (i : Nat) (pg : List w8) (idx : Nat) (k vl : GoSlice) (fl : w32)
    (hes : es = bktEntries v.pages bv) (hget : (rEnts v bv)[i]? = some (pg, idx)) :
    reg tx (bnsOf γ.gs) r ∗ viewOf r v ∗ rKV (GF := GF) v pg idx k vl fl ⊢
      curAt tx γ es i k vl ∗ ⌜fl = (leafElem pg idx).flags'⌝ := by
  have hidx : idx < pageCount pg := by
    unfold rEnts at hget
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
    have hm : (pg, idx) ∈ (bktLeaves v.pages bv).flatMap lEnts := heq ▸ List.getElem_mem hlt
    obtain ⟨pg', -, hm'⟩ := List.mem_flatMap.mp hm
    unfold lEnts at hm'
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hm'
    simp only [Prod.mk.injEq] at hje
    obtain ⟨rfl, rfl⟩ := hje
    exact List.mem_range.mp hj
  have hes' : es[i]? = some (leafKey pg idx, leafValue pg idx) := by
    rw [hes]; exact rEnts_get v bv i pg idx hget
  unfold curAt txBytes txBytesDef rKV
  rw [hes']; simp only [hidx, ite_true]
  iintro ⟨#Hreg, #Hvo, ⟨%ks, %vs, ⟨%hk, %hks, %hvs, %hfl⟩, #Hks, #Hvs⟩⟩
  isplitl
  · isplitr
    · ipureintro; exact hk
    isplitr
    · cases ks with
      | stale => exact absurd rfl hks
      | own d => unfold srcOwn; ileft; iexact Hks
      | view =>
        unfold srcOwn
        icases Hks with %Hin
        iright; iexists r, v; iframe #; ipureintro; exact Hin
    · cases vs with
      | stale => exact absurd rfl hvs
      | own d => unfold srcOwn; ileft; iexact Hvs
      | view =>
        unfold srcOwn
        icases Hvs with %Hin
        iright; iexists r, v; iframe #; ipureintro; exact Hin
  · ipureintro; exact hfl

/-- An entry of `rEnts` is an entry of one of the bucket's leaves. -/
theorem rEnts_mem (v : View) (bv : List w8) (i : Nat) (pg : List w8) (idx : Nat)
    (hget : (rEnts v bv)[i]? = some (pg, idx)) :
    pg ∈ bktLeaves v.pages bv ∧ idx < pageCount pg := by
  unfold rEnts at hget
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
  have hm : (pg, idx) ∈ (bktLeaves v.pages bv).flatMap lEnts := heq ▸ List.getElem_mem hlt
  obtain ⟨pg', hpg', hm'⟩ := List.mem_flatMap.mp hm
  unfold lEnts at hm'
  obtain ⟨j, hj, hje⟩ := List.mem_map.mp hm'
  simp only [Prod.mk.injEq] at hje
  obtain ⟨rfl, rfl⟩ := hje
  exact ⟨hpg', List.mem_range.mp hj⟩

/-- `fl &&& 1 = 0` is the flags' low bit clear. -/
theorem w32_and_one (f : w32) : f &&& W32 1 = W32 0 ↔ f.toNat % 2 = 0 := by
  rw [BitVec.toNat_eq]; simp [BitVec.toNat_and, Nat.and_one_is_mod]

/-- **A reader's entry as the public result**: the entry at a cursor position `i` (the leaf
element `(pg, idx)` of `rEnts`), read by `keyValue`, is the cursor's entry `i`: with its value when
its flags are plain (a bucket's), with nil (the empty value) when they are a bucket's (the root's:
`First`/`Next`/... return `k, nil`). -/
theorem rKV_pub (γ : BoltName) (tx : Loc) (r : TxReg) (v : View) (bv : List w8)
    (es : List BoltEnt) (i : Nat) (pg : List w8) (idx : Nat) (k vl : GoSlice) (fl : w32)
    (hf : rdCurFacts v bv es) (hget : (rEnts v bv)[i]? = some (pg, idx)) :
    reg tx (bnsOf γ.gs) r ∗ viewOf r v ∗ rKV (GF := GF) v pg idx k vl fl ⊢
      curAt tx γ es i k (if fl &&& W32 1 = W32 0 then vl else slice.nil) := by
  obtain ⟨-, -, hm⟩ := hf
  obtain ⟨hpgm, hidx⟩ := rEnts_mem v bv i pg idx hget
  rcases hm with ⟨hes, hplain⟩ | ⟨hes, hflg⟩
  · iintro H
    icases rKV_curAt γ tx r v bv es i pg idx k vl fl hes hget $$ H with ⟨Hc, %Hfl⟩
    have h0 : fl &&& W32 1 = W32 0 := by
      apply (w32_and_one fl).2
      have := hplain pg hpgm idx hidx
      unfold leafFlags at this; rw [Hfl]; exact this
    rw [if_pos h0]; iexact Hc
  · have hes' : es[i]? = some (leafKey pg idx, ([] : GoString)) := by
      rw [hes, List.getElem?_map, rEnts_get v bv i pg idx hget]; rfl
    unfold rKV curAt txBytes txBytesDef
    rw [hes']; simp only [hidx, ite_true]
    iintro ⟨#Hreg, #Hvo, ⟨%ks, %vs, ⟨%hk, %hks, %hvs, %hfl⟩, #Hks, -⟩⟩
    have h1 : ¬ fl &&& W32 1 = W32 0 := by
      rw [w32_and_one]
      have := hflg pg hpgm idx hidx
      unfold leafFlags at this; rw [hfl]; omega
    rw [if_neg h1]
    isplitr
    · ipureintro; exact hk
    isplitr
    · cases ks with
      | stale => exact absurd rfl hks
      | own d => unfold srcOwn; ileft; iexact Hks
      | view =>
        unfold srcOwn
        icases Hks with %Hin
        iright; iexists r, v; iframe #; ipureintro; exact Hin
    · ileft; iapply (ownSlice_nil (V := w8) (GF := GF) DFrac.discard)

/-- **A reader cursor's move result as the public `curAt`** (`rCurKV` at `s`): the entry `s` of
the cursor's `es` (nil, nil past the end; `rKV_pub`'s value), and where the stack is. -/
theorem rCurKV_pub (γ : BoltName) (tx : Loc) (r : TxReg) (v : View) (bv : List w8) (pp : Loc)
    (els : List elemRef) (s : Nat) (k vl : GoSlice) (fl : w32) (es : List BoltEnt)
    (hf : rdCurFacts v bv es) :
    reg tx (bnsOf γ.gs) r ∗ viewOf r v ∗ rCurKV (GF := GF) v bv pp els s k vl fl ⊢
      curAt tx γ es s k (if fl &&& W32 1 = W32 0 then vl else slice.nil) ∗
      ⌜rPosAt v bv pp els s (s + 1) ∨ (s = (rEnts v bv).length ∧ ∃ i, rPosAt v bv pp els i s)⌝ := by
  have hlen := rdCurFacts_len v bv es hf
  unfold rCurKV
  iintro ⟨#Hreg, #Hvo, (⟨%pg, %idx, ⟨%Hp, -, %Hget⟩, Hkv⟩ | %H)⟩
  · ihave Hc := rKV_pub γ tx r v bv es s pg idx k vl fl hf Hget $$ [Hkv]
    · iframe #; iexact Hkv
    iframe Hc
    ipureintro; exact Or.inl Hp
  · obtain ⟨hs, rfl, rfl, rfl, i, hi⟩ := H
    have hnone : es[s]? = none := by
      rw [List.getElem?_eq_none_iff, hlen, hs]; exact Nat.le_refl _
    rw [if_pos (show (W32 0 : w32) &&& W32 1 = W32 0 by decide)]
    unfold curAt
    rw [hnone]
    ipureintro
    exact ⟨⟨rfl, rfl⟩, Or.inr ⟨hs, i, hi⟩⟩

/-- Past the end, `curAt` is nil, nil at every position. -/
theorem curAt_past (γ : BoltName) (tx : Loc) (es : List BoltEnt) (i j : Nat) (k vl : GoSlice)
    (hi : es.length ≤ i) (hj : es.length ≤ j) :
    curAt (GF := GF) tx γ es i k vl ⊢ curAt tx γ es j k vl := by
  unfold curAt
  rw [List.getElem?_eq_none hi, List.getElem?_eq_none hj]

end pubR

end bbolt
end EtcdGrove
end Perennial

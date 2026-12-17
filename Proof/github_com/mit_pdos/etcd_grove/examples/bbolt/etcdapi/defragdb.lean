/-
Lean-first (no Rocq counterpart).

The proof of `defragdb` (W5). `tmpdb`'s first `Begin(true)` starts at its data (`boltTx_base`: `∅`);
`odb`'s `Begin(false)` reads the caller's own share (`defrag_readAU`; on its error arm the update is
committed back, `defrag_readAU_self`). `odb`'s transaction is split in halves: one for the cursor,
`Tx.Bucket` and `ForEach` (and the keys `Put` reads, `txBytes_acc`), the other the pool the values are
lent to `tmpdb`'s transaction from (`dfgPool`: `txBytes_lend`, given back by `putLoan_done` once that
transaction is done, at each commit), whole again for the deferred `rollback`. The root cursor walks
`rootCurEnts D`, `dumpA D`'s names (as `hashRead`); the outer invariant: `tmpdb`'s transaction holds
`stateOfA` of the first `j` buckets of `dumpA D` (so the `j`-th name is new: `CreateBucketIfNotExists`
adds it empty), `ForEach`'s: the first `i` entries of the `j`-th; a commit inside the visitor commits
that, and the next `Begin(true)` starts at it, so `Tx.Bucket(next)` finds the bucket. `dataFits D`
excludes `CreateBucketIfNotExists`'s and `Put`'s errors. At the end `stateOfA (dumpA D) = D`.
`tmpdb`'s writer right (`boltWr γt 1 false`, R4-A) goes to each `Begin(true)` and comes back from its
`Commit`/`rollback` (`dfg_wr_back`: the share given back is the whole one the writer began with, `txWr_agree`);
both invariants keep the live writer's `txWr ttx γt 1`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.defragdb
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas
public import Spec.go_etcd_io.bbolt.DB__Begin
public import Spec.go_etcd_io.bbolt.Tx__Cursor
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Spec.go_etcd_io.bbolt.Tx__CreateBucketIfNotExists
public import Spec.go_etcd_io.bbolt.Tx__Commit
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next
public import Spec.go_etcd_io.bbolt.Bucket__ForEach
public import Spec.go_etcd_io.bbolt.Bucket__Put

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- A bucket of the dump is one of the data's, with its entries (`hashRead`'s). -/
private theorem dfg_dumpA_get (D : Data) (j : Nat) (p : GoString × List BoltEnt)
    (h : (dumpA D)[j]? = some p) : ∃ m, D !! p.1 = some m ∧ p.2 = bktEnts m := by
  rw [dumpA_eq, List.getElem?_map] at h
  cases hs : (sortedEnts D)[j]? with
  | none => rw [hs] at h; cases h
  | some e =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨e.2, (mem_sortedEnts D e).1 (List.mem_of_getElem? hs), rfl⟩

/-- The root's entries are the dump's names, each with the empty value (`hashRead`'s). -/
private theorem dfg_rootCurEnts_dumpA (D : Data) :
    bbolt.rootCurEnts D = (dumpA D).map (fun p => (p.1, ([] : GoString))) := by
  rw [dumpA_eq, List.map_map]
  unfold bbolt.rootCurEnts sortedEnts
  rw [← List.map_mergeSort (r := fun a b => !decide (go.GoStringLt b.1 a.1))
    (fun _ _ _ _ => rfl)]
  rfl

private theorem dfg_stateOfA_snoc (l : List (GoString × List BoltEnt)) (x : GoString × List BoltEnt) :
    stateOfA (l ++ [x]) = GMap.insert x.1 (bktOfA x.2) (stateOfA l) := by
  unfold stateOfA; rw [List.foldl_append]; rfl

private theorem dfg_bktOfA_snoc (l : List BoltEnt) (e : BoltEnt) :
    bktOfA (l ++ [e]) = GMap.insert e.1 e.2 (bktOfA l) := by
  unfold bktOfA; rw [List.foldl_append]; rfl

private theorem dfg_dumpA_nodup (D : Data) : ((dumpA D).map Prod.fst).Nodup := by
  rw [dumpA_eq, List.map_map]
  have hnd : ((sortedEnts D).map Prod.fst).Nodup :=
    (((List.mergeSort_perm D.toList _).map Prod.fst).nodup_iff).2 (GMap.toList_keys_nodup D)
  exact hnd

/-- The `j`-th name of the dump is none of the first `j`'s. -/
private theorem dfg_take_lookup_none (D : Data) (j : Nat) (p : GoString × List BoltEnt)
    (h : (dumpA D)[j]? = some p) : stateOfA ((dumpA D).take j) !! p.1 = none := by
  unfold stateOfA
  rw [foldl_insert_lookup_nmem bktOfA p.1 _ ∅ ?_]
  · rfl
  intro hmem
  have hnd := dfg_dumpA_nodup D
  have hlt : j < (dumpA D).length := (List.getElem?_eq_some_iff.1 h).1
  have hsplit : (dumpA D).map Prod.fst =
      ((dumpA D).take j).map Prod.fst ++ ((dumpA D).drop j).map Prod.fst := by
    rw [← List.map_append, List.take_append_drop]
  rw [hsplit] at hnd
  have hdrop : p.1 ∈ ((dumpA D).drop j).map Prod.fst := by
    rw [List.drop_eq_getElem_cons hlt]
    have : (dumpA D)[j] = p := (List.getElem?_eq_some_iff.1 h).2
    rw [this]
    exact List.mem_cons_self
  exact (List.nodup_append.1 hnd).2.2 _ hmem _ hdrop rfl

/-- Every entry of a bucket of `D` fits bbolt's limits. -/
private theorem dfg_fits_ent (D : Data) (hf : dataFits D) (n : GoString) (m : BktData)
    (hm : D !! n = some m) (i : Nat) (e : BoltEnt) (he : (bktEnts m)[i]? = some e) :
    0 < e.1.length ∧ e.1.length ≤ bbolt.maxKeySize ∧ e.1.length + e.2.length ≤ bbolt.bboltEntryMax := by
  have hmem : m !! e.1 = some e.2 := by
    rw [bktEnts_eq_sortedEnts] at he
    exact (mem_sortedEnts m e).1 (List.mem_of_getElem? he)
  exact (hf n m hm).2.2 e.1 e.2 hmem

private theorem dfg_lookup_snoc (pre : List (GoString × List BoltEnt)) (n : GoString) (l : List BoltEnt) :
    stateOfA (pre ++ [(n, l)]) !! n = some (bktOfA l) := by
  rw [dfg_stateOfA_snoc]; exact GMap.lookup_insert _ _ _

private theorem dfg_cur_put (pre : List (GoString × List BoltEnt)) (n : GoString) (l : List BoltEnt)
    (e : BoltEnt) :
    GMap.insert n (GMap.insert e.1 e.2 (bktOfA l)) (stateOfA (pre ++ [(n, l)])) =
      stateOfA (pre ++ [(n, l ++ [e])]) := by
  rw [dfg_stateOfA_snoc, dfg_stateOfA_snoc, dfg_bktOfA_snoc]
  exact GMap.insert_insert _ _ _ _

private theorem dfg_cur_create (pre : List (GoString × List BoltEnt)) (n : GoString) :
    GMap.insert n (∅ : BktData) (stateOfA pre) = stateOfA (pre ++ [(n, [])]) := by
  rw [dfg_stateOfA_snoc]; rfl

/-- The read update of a holder of a share of the committed data: it reads its own share. -/
private theorem defrag_readAU [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (γ : bbolt.BoltName) (q : Qp) (D : Data) (ν : Nat) :
    bbolt.boltStateV (GF := GF) γ q D ν ⊢
      AU <{ ∃∃ (q' : Qp) (D' : Data) (ν' : Nat), bbolt.boltStateV γ q' D' ν' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltStateV γ q' D' ν',
           COMM (fun p : Data × Nat => iprop(⌜p = (D, ν)⌝ ∗ bbolt.boltStateV γ q D ν)) (D', ν') }> := by
  iintro H
  iauintro
  unfold atomic_acc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists q, D, ν
  iframe H
  isplit
  · iintro H; imod Hcl with -; imodintro; iexact H
  · iintro H; imod Hcl with -; imodintro; iframe H; ipureintro; rfl

/-- A read update committed by its holder (`Begin(false)`'s error arm). -/
private theorem defrag_readAU_self [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (γ : bbolt.BoltName) (Q : Data × Nat → IProp GF) :
    bbolt.ncAUd false (fun Q' => iprop(AU <{ ∃∃ (q' : Qp) (D' : Data) (ν' : Nat),
        bbolt.boltStateV (GF := GF) γ q' D' ν' }> @ ⊤ \ ↑γ.ns, ∅
        <{ bbolt.boltStateV γ q' D' ν', COMM Q' (D', ν') }>)) Q ⊢ |={⊤}=> ∃ Dν, Q Dν := by
  iintro H
  dsimp only [bbolt.ncAUd]
  ihave Hacc := aupd_aacc $$ H
  ihave Hacc := atomic_acc_mask_weaken (Eo2 := ⊤) CoPset.subseteq_top $$ Hacc
  irevert Hacc
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iintro Hacc
  imod Hacc with ⟨%q, %D, %ν, Hs, Hcl⟩
  icases Hcl with ⟨-, Hcl⟩
  imod Hcl $$ Hs with HQ
  imodintro
  iexists (D, ν)
  iexact HQ

/-- The share of `odb`'s read transaction `tx` set aside for the loans of `Put`'s values to `tmpdb`'s
transaction `t`: a fraction `p` of `tx` on hand, and the rest of the half back once `t` is done. -/
private def dfgPool [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (γ : bbolt.BoltName)
    (T : bbolt.TxView) (t : Loc) : IProp GF :=
  iprop(∃ p : Qp, bbolt.boltTx tx γ p T ∗
    (bbolt.txDone t -∗ bbolt.boltTx tx γ p T ={⊤}=∗ bbolt.boltTx tx γ (1 : Qp).half T))

private theorem dfgPool_new [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : bbolt.TxView) (t : Loc) :
    bbolt.boltTx (GF := GF) tx γ (1 : Qp).half T ⊢ dfgPool tx γ T t := by
  iintro H
  unfold dfgPool
  iexists (1 : Qp).half
  iframe H
  iintro - H
  imodintro
  iexact H

private theorem dfgPool_done [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : bbolt.TxView) (t : Loc) :
    bbolt.txDone (GF := GF) t ∗ dfgPool tx γ T t ⊢ |={⊤}=> bbolt.boltTx tx γ (1 : Qp).half T := by
  unfold dfgPool
  iintro ⟨#Hd, %p, H, W⟩
  iapply W $$ Hd H

private theorem dfgPool_lend [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc)
    (γ γt : bbolt.BoltName) (T : bbolt.TxView) (t : Loc) (v : GoSlice) (vb : GoString) :
    bbolt.txBytes (GF := GF) tx γ v vb ∗ dfgPool tx γ T t ⊢
      ∃ dq : DFrac, v ↦*{dq} vb ∗ (bbolt.putLoan t γt v dq vb -∗ dfgPool tx γ T t) := by
  unfold dfgPool
  iintro ⟨#Hb, %p, H, W⟩
  ihave L := bbolt.txBytes_lend (GF := GF) tx γ p T v vb $$ [Hb H]
  · iframe Hb H
  icases L with ⟨%dq, Hs, Hh, Hw⟩
  iexists dq
  iframe Hs
  iintro Hloan
  iexists p.half
  iframe Hh
  iintro #Hd Hh2
  imod bbolt.putLoan_done ⊤ t γt v dq vb CoPset.subseteq_top $$ [Hd Hloan] with Hs
  · iframe Hd Hloan
  ihave Hh1 := Hw $$ Hs
  ihave Hfull : bbolt.boltTx tx γ p T $$ [Hh1 Hh2]
  · have h := ((bbolt.boltTx_fractional (GF := GF) tx γ T).fractional p.half p.half).2
    rw [Qp.half_add_half] at h
    iapply h
    iframe Hh1 Hh2
  iapply W $$ Hd Hfull

private theorem dfg_tx_split [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc)
    (γ : bbolt.BoltName) (T : bbolt.TxView) :
    bbolt.boltTx (GF := GF) tx γ 1 T ⊣⊢ bbolt.boltTx tx γ (1 : Qp).half T ∗ bbolt.boltTx tx γ (1 : Qp).half T := by
  have h := (bbolt.boltTx_fractional (GF := GF) tx γ T).fractional (1 : Qp).half (1 : Qp).half
  rwa [Qp.half_add_half] at h

/-- A writer's share given back by its `Commit` (its mapping flag forgotten), against the whole share it began with. -/
private theorem dfg_wr_backM [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (γ : bbolt.BoltName) (e : GoInterface) :
    ⊢ bbolt.txWr (GF := GF) tx γ 1 -∗
      (∃ q m, bbolt.txWr tx γ q ∗ bbolt.boltWrM γ q false m ∗ ⌜e = GoInterface.nil → q = 1 → m = true⌝) -∗
      bbolt.boltWr γ 1 false := by
  iintro #Hw ⟨%q, %m, #Hw', Hb, -⟩
  ihave %hq := bbolt.txWr_agree tx γ 1 q $$ [Hw Hw']
  · iframe Hw Hw'
  subst hq
  iapply bbolt.boltWrM_boltWr; iexact Hb

/-- A writer's share given back by its `Commit`/`rollback`, against the whole share it began with. -/
private theorem dfg_wr_back [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (γ : bbolt.BoltName) :
    ⊢ bbolt.txWr (GF := GF) tx γ 1 -∗ (∃ q, bbolt.txWr tx γ q ∗ bbolt.boltWr γ q false) -∗ bbolt.boltWr γ 1 false := by
  iintro #Hw ⟨%q, #Hw', Hb⟩
  ihave %hq := bbolt.txWr_agree tx γ 1 q $$ [Hw Hw']
  · iframe Hw Hw'
  subst hq
  iexact Hb

theorem defragdb.wp_proof
    (hBegin : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.DB.Begin.spec (GF := GF) (hG := hG))
    (hCursor : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Cursor.spec (GF := GF) (hG := hG))
    (hFirst : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.First.spec (GF := GF) (hG := hG))
    (hNext : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.Next.spec (GF := GF) (hG := hG))
    (hBucket : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (hCreate : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.CreateBucketIfNotExists.spec (GF := GF) (hG := hG))
    (hFE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.ForEach.spec (GF := GF) (hG := hG))
    (hPut : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Put.spec (GF := GF) (hG := hG))
    (hCommit : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Commit.spec (GF := GF) (hG := hG))
    (wp_rollback : rollback.spec (GF := GF) (hG := hG)) :
    defragdb.spec (GF := GF) (hG := hG) := by
  intro _ _ _ odb tmpdb γo γt q D ν limit hfits
  wp_start as ⟨#Hio, Ho, Hlvl, #Hit, Ht, Hwr⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  -- the writer right without its mapping flag, no closer token lent
  have hB1 := hBegin false tmpdb γt true (fun _ => iprop(emp)) 1 false false false
  simp only [↓reduceIte, Bool.false_eq_true] at hB1
  rw [← bbolt.boltWr_eq_M] at hB1
  wp_apply hB1 $$ [$Hit Hwr] as %tmptx %err Hb
  · iframe Hwr
  icases Hb with (⟨%Herr, #Httdb, %D0, Htt, #Htw, -⟩ | ⟨⟨%Herr, %Hnull⟩, -, Hwr, -, -⟩)
  rotate_left
  · -- the first `Begin(true)` failed
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try wp_auto
    iapply HΦ
    iframe Ho Hlvl Hwr
    iright
    isplitr; · ipureintro; exact Herr
    iexists ∅
    iexact Ht
  subst Herr
  try wp_auto
  ihave Hau := defrag_readAU γo q D ν $$ Ho
  have hB2 := hBegin false odb γo false (fun p : Data × Nat => iprop(⌜p = (D, ν)⌝ ∗ bbolt.boltStateV γo q D ν)) 1 false false false
  wp_apply hB2 $$ [Hlvl Hau] as %tx %err Hb
  · iframe Hio
    isimp only [Bool.false_eq_true, ↓reduceIte]
    iframe Hlvl Hau
  icases Hb with (⟨%Herr, #Htxdb, %Dr, Htx⟩ | ⟨⟨%Herr, %Hnull⟩, -, Hback⟩)
  rotate_left
  · -- `Begin(false)` failed
    obtain ⟨ei, rfl⟩ : ∃ ei, err = GoInterface.ok ei := by
      cases err with
      | nil => exact absurd rfl Herr
      | ok ei => exact ⟨ei, rfl⟩
    try isimp only [Bool.false_eq_true, ↓reduceIte] at Hback
    icases Hback with ⟨Hlvl, Hau⟩
    iapply fupd_wp
    imod defrag_readAU_self γo _ $$ Hau with ⟨%Dν, %hDν, Ho⟩
    imodintro
    try wp_auto
    wp_apply wp_rollback tmptx γt (bbolt.TxView.wr D0) $$ [$Htt] as ⟨-, Hrb⟩
    ihave Hwr := dfg_wr_back tmptx γt $$ Htw Hrb
    try wp_auto
    iapply HΦ
    iframe Ho Hlvl Hwr
    iright
    isplitr; · ipureintro; exact Herr
    iexists ∅
    iexact Ht
  subst Herr
  try isimp only [Bool.false_eq_true, ↓reduceIte] at Htx
  icases Htx with ⟨Htx, %ν', ⟨%hDν, Ho⟩, -⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj hDν
  try wp_auto
  icases (dfg_tx_split tx γo (bbolt.TxView.ro Dr)).1 $$ Htx with ⟨Htx, Hpl⟩
  ihave Hpool := dfgPool_new tx γo (bbolt.TxView.ro Dr) tmptx $$ Hpl
  wp_apply hCursor $$ [$Htx] as %c ⟨Htx, Hcur⟩
  try wp_auto
  wp_apply hFirst $$ [$Htx $Hcur] as %k0 %v0 ⟨Htx, Hcur, #Hat⟩
  try wp_auto
  icases persistent_entails_right (bbolt.boltTx_base tmptx γt 1 1 (bbolt.TxView.wr D0) ∅) $$ [Htt Ht]
    with ⟨%Hb0, Htt, Ht⟩
  · iframe Htt Ht
  have hD0 : D0 = ∅ := Hb0 rfl
  subst hD0
  have hlen : (bbolt.rootCurEnts Dr).length = (dumpA Dr).length := by
    rw [dfg_rootCurEnts_dumpA, List.length_map]
  ihave HI : (∃ (j p : Nat) (np : Loc) (ck cv : GoSlice) (ttx : Loc) (cnt : w64) (Tt : bbolt.TxView)
      (Dc : Data),
      "Hitn" ∷ «$iter_next_ptr» ↦ np ∗ "next" ∷ np ↦ ck ∗
      "tmptx" ∷ tmptx_ptr ↦ ttx ∗ "count" ∷ count_ptr ↦ cnt ∗
      "Hcur" ∷ bbolt.boltCur tx γo c (bbolt.TxView.ro Dr) (bbolt.rootCurEnts Dr) (some p) ∗
      "#Hcj" ∷ bbolt.curAt tx γo (bbolt.rootCurEnts Dr) j ck cv ∗
      "%Hj" ∷ ⌜j < (bbolt.rootCurEnts Dr).length → p = j⌝ ∗
      "Ht" ∷ bbolt.boltState γt 1 Dc ∗ "Htt" ∷ bbolt.boltTx ttx γt 1 Tt ∗ "#Htw" ∷ bbolt.txWr ttx γt 1 ∗
      "%HTt" ∷ ⌜Tt.rw = true ∧ Tt.base = Dc ∧ Tt.cur = stateOfA ((dumpA Dr).take j)⌝ ∗
      "Hpool" ∷ dfgPool tx γo (bbolt.TxView.ro Dr) ttx : IProp GF)
      $$ [«$iter_next» next tmptx count Hcur Hat Ht Htt Hpool]
  · iexists 0, 0, next_ptr, k0, v0, tmptx, W64 0, bbolt.TxView.wr ∅, ∅
    iframe
    iframe #
    ipureintro
    exact ⟨fun _ => rfl, rfl, rfl, rfl⟩
  iclear Hat
  wp_for HI
  cases he : (bbolt.rootCurEnts Dr)[j]? with
  | none =>
    unfold bbolt.curAt
    rw [he]
    icases Hcj with %Hnil
    obtain ⟨rfl, rfl⟩ := Hnil
    simp only [Bool.not_true, ↓reduceIte, _root_.decide_true]
    cleanup_bool_decide
    try wp_auto
    have hj : (dumpA Dr).length ≤ j := by
      rw [← hlen]; exact List.getElem?_eq_none_iff.1 he
    obtain ⟨hrw, hbase, hcur⟩ := HTt
    rw [List.take_of_length_le hj, stateOfA_dumpA] at hcur
    wp_apply (hCommit false ttx γt Tt (fun _ => bbolt.boltState γt 1 Tt.cur) (bbolt.boltState γt 1 Dc))
      $$ [Htt Ht] as %err ⟨#Hdone, -, Hwb, Hr⟩
    · iframe Htt
      isplitr; · ipureintro; exact hrw
      iframe Ht
      iintro Ht
      dsimp only [bbolt.ncAUd]
      rw [hbase]
      iapply bbolt.boltState_commit_au γt Dc Tt.cur $$ Ht
    iapply fupd_wp
    imod dfgPool_done tx γo (bbolt.TxView.ro Dr) ttx $$ [Hdone Hpool] with Hpl
    · iframe Hdone Hpool
    ihave Htx := (dfg_tx_split tx γo (bbolt.TxView.ro Dr)).2 $$ [Htx Hpl]
    · iframe Htx Hpl
    imodintro
    try wp_auto
    wp_apply wp_rollback tx γo (bbolt.TxView.ro Dr) $$ [$Htx] as ⟨-, Hlvl⟩
    ihave Hwr := dfg_wr_backM ttx γt $$ Htw Hwb
    try wp_auto
    iapply HΦ
    iframe Ho Hlvl Hwr
    rw [hcur]
    icases Hr with (⟨%He, %ν2, HQ, -⟩ | ⟨%He, (⟨%ν2, HQ⟩ | HR)⟩)
    · ileft; iframe HQ; ipureintro; exact He
    · iright; isplitr; · ipureintro; exact He
      iexists Dr; iexact HQ
    · iright; isplitr; · ipureintro; exact He
      iexists Dc; iexact HR
  | some e =>
    unfold bbolt.curAt
    rw [he]
    icases Hcj with ⟨%Hnn, #Hek, #Hev⟩
    rw [_root_.decide_eq_false Hnn]
    simp only [Bool.not_false, ↓reduceIte, _root_.decide_true]
    try wp_auto
    -- the `j`-th bucket of the dump
    have hlt : j < (bbolt.rootCurEnts Dr).length := (List.getElem?_eq_some_iff.1 he).1
    obtain ⟨pd, hpd⟩ : ∃ pd, (dumpA Dr)[j]? = some pd :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hlt)⟩
    have hepd : e.1 = pd.1 := by
      have h2 := he
      rw [dfg_rootCurEnts_dumpA, List.getElem?_map, hpd] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      rw [← h2]
    obtain ⟨m, hm, hpm⟩ := dfg_dumpA_get Dr j pd hpd
    rw [← hepd] at hm
    have hnone := dfg_take_lookup_none Dr j pd hpd
    rw [← hepd] at hnone
    have hfn := hfits e.1 m hm
    have hB := hBucket tx γo (1 : Qp).half (bbolt.TxView.ro Dr) ck e.1 (DFrac.own 1) true
    simp only [↓reduceIte] at hB
    wp_apply hB $$ [$Htx $Hek] as %b ⟨Htx, -, Hb⟩
    · ipureintro; intro h; cases h
    icases Hb with (⟨%Hnone, -⟩ | ⟨⟨%-, %Hbnn⟩, #Hb⟩)
    · exfalso
      rw [Hnone] at hm; cases hm
    try wp_auto
    rw [_root_.decide_eq_false Hbnn]
    try wp_auto
    obtain ⟨hrw, hbase, hcur⟩ := HTt
    icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq, Hck, Hckw⟩
    · iframe Hek Htx
    wp_apply hCreate ttx γt Tt ck e.1 dq $$ [$Htt $Hck] as %tb %cerr ⟨Hck, Hc⟩
    · ipureintro; exact ⟨hrw, hfn.2.1⟩
    ihave Htx := Hckw $$ Hck
    have h0 : e.1.length ≠ 0 := by have := hfn.1; omega
    have hl0 : Tt.cur.lookup e.1 = none := by rw [hcur]; exact hnone
    isimp only [h0, hl0, ↓reduceIte] at Hc
    icases Hc with ⟨%Hce, #Htb, Htt⟩
    subst Hce
    try wp_auto
    icases bbolt.boltTx_fill ttx tb γt (Tt.setBkt e.1 ∅) e.1 _ hrw $$ [Htt Htb] with ⟨%f, Hf, Hfw⟩
    · iframe Htt Htb
    try wp_auto
    ispecialize Hfw $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf
    try wp_auto
    wp_apply (hFE tx γo (1 : Qp).half (bbolt.TxView.ro Dr) b e.1 m _
      (fun i => iprop(∃ (ttx : Loc) (tb : Loc) (cnt : w64) (Tt : bbolt.TxView) (Dc : Data),
        "tmptx" ∷ tmptx_ptr ↦ ttx ∗ "tmpb" ∷ tmpb_ptr ↦ tb ∗ "count" ∷ count_ptr ↦ cnt ∗
        "next" ∷ np ↦ ck ∗ "limit" ∷ limit_ptr ↦ limit ∗ "tmpdb" ∷ tmpdb_ptr ↦ tmpdb ∗
        "Ht" ∷ bbolt.boltState γt 1 Dc ∗ "Htt" ∷ bbolt.boltTx ttx γt 1 Tt ∗ "#Htw" ∷ bbolt.txWr ttx γt 1 ∗
        "#Htb" ∷ bbolt.boltBkt ttx γt tb e.1 (Tt.gen e.1) ∗
        "%HTt" ∷ ⌜Tt.rw = true ∧ Tt.base = Dc ∧
          Tt.cur = stateOfA ((dumpA Dr).take j ++ [(e.1, (bktEnts m).take i)])⌝ ∗
        "Hpool" ∷ dfgPool tx γo (bbolt.TxView.ro Dr) ttx))
      (fun _ _ => iprop(bbolt.boltWr γt 1 false ∗ ∃ Dt : Data, bbolt.boltState γt 1 Dt ∗
        bbolt.boltTx tx γo (1 : Qp).half (bbolt.TxView.ro Dr))))
      $$ [$Htx tmptx tmpb count next limit tmpdb Ht Hfw Hpool] as %ferr ⟨Htx, Hr⟩
    · isplitr
      · rw [show (bbolt.TxView.ro Dr).gen e.1 = 0 from rfl]; iexact Hb
      isplitr; · ipureintro; exact hm
      isplitl
      · iexists ttx, tb, cnt, Tt.setBkt e.1 ∅, Dc
        rw [show (Tt.setBkt e.1 ∅).gen = Tt.gen from rfl]
        iframe
        iframe Htb Htw
        ipureintro
        refine ⟨hrw, hbase, ?_⟩
        show GMap.insert e.1 (∅ : BktData) Tt.cur = _
        rw [hcur, List.take_zero]
        exact dfg_cur_create _ _
      iintro !> %i %k %v
      wp_start as ⟨%Hi, HI2, #Hat2, Htx⟩
      icases HI2 with ⟨%ttx1, %tb1, %cnt1, %Tt1, %Dc1, HI2⟩
      iNamed HI2
      obtain ⟨e', he'⟩ : ∃ e', (bktEnts m)[i]? = some e' := ⟨_, List.getElem?_eq_getElem Hi⟩
      have hfe := dfg_fits_ent Dr hfits e.1 m hm i e' he'
      unfold bbolt.curAt
      rw [he']
      icases Hat2 with ⟨%Hknn, #Hk, #Hv⟩
      try wp_auto
      wp_if_destruct
      · -- more than `limit` entries: commit and begin again
        obtain ⟨hrw1, hbase1, hcur1⟩ := HTt
        wp_apply (hCommit false ttx1 γt Tt1 (fun _ => bbolt.boltState γt 1 Tt1.cur) (bbolt.boltState γt 1 Dc1))
          $$ [Htt Ht] as %cerr ⟨#Hdone, -, Hwb, Hr⟩
        · iframe Htt
          isplitr; · ipureintro; exact hrw1
          iframe Ht
          iintro Ht
          dsimp only [bbolt.ncAUd]
          rw [hbase1]
          iapply bbolt.boltState_commit_au γt Dc1 Tt1.cur $$ Ht
        iapply fupd_wp
        imod dfgPool_done tx γo (bbolt.TxView.ro Dr) ttx1 $$ [Hdone Hpool] with Hpl
        · iframe Hdone Hpool
        ihave Hwr := dfg_wr_backM ttx1 γt $$ Htw Hwb
        imodintro
        icases Hr with (⟨%Hce, %ν2, Ht, -⟩ | ⟨%Hce, Hst⟩)
        rotate_left
        · -- the commit failed
          obtain ⟨ei, rfl⟩ : ∃ ei, cerr = GoInterface.ok ei := by
            cases cerr with
            | nil => exact absurd rfl Hce
            | ok ei => exact ⟨ei, rfl⟩
          try wp_auto
          iapply HΦ
          iframe Htx
          iright
          isplitr; · ipureintro; exact Hce
          iframe Hwr
          icases Hst with (⟨%ν2, Ht⟩ | Ht)
          · iexists _; iframe
          · iexists _; iframe
        subst Hce
        try wp_auto
        wp_apply hB1 $$ [$Hit $Hwr] as %ntx %berr Hbg
        icases Hbg with (⟨%Hbe, #Hntdb, %D2, Hntt, #Hntw, -⟩ | ⟨⟨%Hbe, %Hnull⟩, -, Hwr, -, -⟩)
        rotate_left
        · -- the `Begin` failed
          obtain ⟨ei, rfl⟩ : ∃ ei, berr = GoInterface.ok ei := by
            cases berr with
            | nil => exact absurd rfl Hbe
            | ok ei => exact ⟨ei, rfl⟩
          try wp_auto
          iapply HΦ
          iframe Htx
          iright
          isplitr; · ipureintro; exact Hbe
          iframe Hwr
          iexists _; iframe
        subst Hbe
        try wp_auto
        icases persistent_entails_right (bbolt.boltTx_base ntx γt 1 1 (bbolt.TxView.wr D2) Tt1.cur)
          $$ [Hntt Ht] with ⟨%Hb2, Hntt, Ht⟩
        · iframe Hntt Ht
        have hD2 : D2 = Tt1.cur := Hb2 rfl
        icases bbolt.txBytes_acc tx γo _ _ ck e.1 $$ [Hek Htx] with ⟨%dq2, Hck, Hckw⟩
        · iframe Hek Htx
        have hB3 := hBucket ntx γt 1 (bbolt.TxView.wr D2) ck e.1 dq2 false
        simp only [Bool.false_eq_true, ↓reduceIte] at hB3
        wp_apply hB3 $$ [$Hntt $Hck] as %b2 ⟨Hntt, Hck, Hbk2⟩
        · ipureintro; intro _; trivial
        ihave Htx := Hckw $$ Hck
        icases Hbk2 with (⟨%Hnone2, -⟩ | ⟨⟨%-, %Hb2nn⟩, #Hbk2⟩)
        · exfalso
          have h' : D2 !! e.1 = none := Hnone2
          rw [hD2, hcur1, dfg_lookup_snoc] at h'
          cases h'
        try wp_auto
        icases bbolt.boltTx_fill ntx b2 γt (bbolt.TxView.wr D2) e.1 _ rfl $$ [Hntt Hbk2] with ⟨%f2, Hf2, Hfw2⟩
        · iframe Hntt Hbk2
        try wp_auto
        ispecialize Hfw2 $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf2
        try wp_auto
        ihave Hpool := dfgPool_new tx γo (bbolt.TxView.ro Dr) ntx $$ Hpl
        iclear Htb
        ihave #Htb : bbolt.boltBkt ntx γt b2 e.1 ((bbolt.TxView.wr D2).gen e.1) $$ []
        · rw [show (bbolt.TxView.wr D2).gen e.1 = 0 from rfl]; iexact Hbk2
        have hrw2 : (bbolt.TxView.wr D2).rw = true := rfl
        have hbase2 : (bbolt.TxView.wr D2).base = Tt1.cur := hD2
        have hcur2 : (bbolt.TxView.wr D2).cur =
            stateOfA ((dumpA Dr).take j ++ [(e.1, (bktEnts m).take i)]) := by
          show D2 = _; rw [hD2, hcur1]
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk, Hks, Hkw⟩
        · iframe Hk Htx
        icases dfgPool_lend tx γo γt (bbolt.TxView.ro Dr) ntx v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
        · iframe Hv Hpool
        wp_apply (hPut ntx γt (bbolt.TxView.wr D2) b2 e.1 (bktOfA ((bktEnts m).take i)) k v e'.1 e'.2 dk dv)
          $$ [$Hfw2 $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
        · isplitr; · iexact Htb
          ipureintro; refine ⟨hrw2, ?_⟩; rw [hcur2]; exact dfg_lookup_snoc _ _ _
        ihave Htx := Hkw $$ Hks
        have hc : ¬(e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
            bbolt.bboltEntryMax < e'.1.length + e'.2.length) := by
          rcases hfe with ⟨h1, h2, h3⟩; omega
        isimp only [hc, ↓reduceIte] at Hpr
        icases Hpr with ⟨%Hpe, Hloan, Htt⟩
        ihave Hpool := Hpw $$ Hloan
        subst Hpe
        try wp_auto
        iapply HΦ
        iframe Htx
        ileft
        isplitr; · ipureintro; rfl
        iexists ntx, b2, W64 0, (bbolt.TxView.wr D2).setBkt e.1 (GMap.insert e'.1 e'.2 (bktOfA ((bktEnts m).take i))), Tt1.cur
        rw [show ((bbolt.TxView.wr D2).setBkt e.1 (GMap.insert e'.1 e'.2 (bktOfA ((bktEnts m).take i)))).gen = (bbolt.TxView.wr D2).gen from rfl]
        iframe
        iframe Htb Hntw
        ipureintro
        refine ⟨hrw2, hbase2, ?_⟩
        show GMap.insert e.1 (GMap.insert e'.1 e'.2 (bktOfA ((bktEnts m).take i))) (bbolt.TxView.wr D2).cur = _
        rw [hcur2, List.take_add_one, he']
        simp only [Option.toList_some]
        exact dfg_cur_put _ _ _ _
      · -- no commit
        obtain ⟨hrw2, hbase2, hcur2⟩ := HTt
        icases bbolt.txBytes_acc tx γo _ _ k e'.1 $$ [Hk Htx] with ⟨%dk, Hks, Hkw⟩
        · iframe Hk Htx
        icases dfgPool_lend tx γo γt (bbolt.TxView.ro Dr) ttx1 v e'.2 $$ [Hv Hpool] with ⟨%dv, Hvs, Hpw⟩
        · iframe Hv Hpool
        wp_apply (hPut ttx1 γt (Tt1) tb1 e.1 (bktOfA ((bktEnts m).take i)) k v e'.1 e'.2 dk dv)
          $$ [$Htt $Hks $Hvs] as %perr ⟨Hks, Hpr⟩
        · isplitr; · iexact Htb
          ipureintro; refine ⟨hrw2, ?_⟩; rw [hcur2]; exact dfg_lookup_snoc _ _ _
        ihave Htx := Hkw $$ Hks
        have hc : ¬(e'.1.length = 0 ∨ bbolt.maxKeySize < e'.1.length ∨
            bbolt.bboltEntryMax < e'.1.length + e'.2.length) := by
          rcases hfe with ⟨h1, h2, h3⟩; omega
        isimp only [hc, ↓reduceIte] at Hpr
        icases Hpr with ⟨%Hpe, Hloan, Htt⟩
        ihave Hpool := Hpw $$ Hloan
        subst Hpe
        try wp_auto
        iapply HΦ
        iframe Htx
        ileft
        isplitr; · ipureintro; rfl
        iexists ttx1, tb1, (cnt1 + W64 1), (Tt1).setBkt e.1 (GMap.insert e'.1 e'.2 (bktOfA ((bktEnts m).take i))), Dc1
        rw [show ((Tt1).setBkt e.1 (GMap.insert e'.1 e'.2 (bktOfA ((bktEnts m).take i)))).gen = (Tt1).gen from rfl]
        iframe
        iframe Htb Htw
        ipureintro
        refine ⟨hrw2, hbase2, ?_⟩
        show GMap.insert e.1 (GMap.insert e'.1 e'.2 (bktOfA ((bktEnts m).take i))) (Tt1).cur = _
        rw [hcur2, List.take_add_one, he']
        simp only [Option.toList_some]
        exact dfg_cur_put _ _ _ _
    icases Hr with (⟨%Hfe, HI3⟩ | ⟨%i, ⟨%Hfe, -⟩, Hwr, %Dt, Ht, Hpl⟩)
    rotate_left
    · -- a `Commit` or `Begin` of `tmpdb` failed in the visitor
      obtain ⟨ei, rfl⟩ : ∃ ei, ferr = GoInterface.ok ei := by
        cases ferr with
        | nil => exact absurd rfl Hfe
        | ok ei => exact ⟨ei, rfl⟩
      try wp_auto
      wp_for_post
      ihave Htx := (dfg_tx_split tx γo (bbolt.TxView.ro Dr)).2 $$ [Htx Hpl]
      · iframe Htx Hpl
      wp_apply wp_rollback tx γo (bbolt.TxView.ro Dr) $$ [$Htx] as ⟨-, Hlvl⟩
      try wp_auto
      iapply HΦ
      iframe Ho Hlvl Hwr
      iright
      isplitr; · ipureintro; exact Hfe
      iexists Dt; iexact Ht
    subst Hfe
    icases HI3 with ⟨%ttx', %tb', %cnt', %Tt', %Dc', HI3⟩
    iNamed HI3
    try wp_auto
    wp_for_post
    have hp := Hj hlt
    subst hp
    wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat3⟩
    iframe
    iexists p + 1, (if p + 1 < (bbolt.rootCurEnts Dr).length then p + 1 else p), next_ptr, ck2, cv2,
      ttx', cnt', Tt', Dc'
    iframe
    iframe Htw
    isplitl []; · iunfold bbolt.curAt at Hat3; iexact Hat3
    ipureintro
    obtain ⟨h1, h2, h3⟩ := HTt
    refine ⟨fun h => by rw [ite_eq_left h], h1, h2, ?_⟩
    rw [h3, List.take_length, List.take_add_one, hpd]
    simp only [Option.toList_some]
    have hpd' : pd = (e.1, bktEnts m) := by
      rw [hepd, ← hpm]
    rw [hpd']

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

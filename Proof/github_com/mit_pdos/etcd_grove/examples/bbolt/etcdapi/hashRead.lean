/-
Lean-first (no Rocq counterpart).

The proof of `hashRead`: the root cursor (`Tx.Cursor`, B3) from `First`, by `Next`, over
`rootCurEnts T.cur`, which is `dumpA T.cur` with every bucket's entries replaced by the empty value
(`rootCurEnts_dumpA`); at the `j`-th name, `Tx.Bucket` (on the transaction's own slice, `byTx`) finds
the bucket (every name of `dumpA` is one of `T.cur`'s, `dumpA_get`), so the panic is unreachable, and
`forEach` reads its entries. The invariant: the slice holds the first `j` buckets of `dumpA T.cur`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashRead
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.forEach
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas
public import Spec.go_etcd_io.bbolt.Tx__Cursor
public import Spec.go_etcd_io.bbolt.Tx__Bucket
public import Spec.go_etcd_io.bbolt.Cursor__First
public import Spec.go_etcd_io.bbolt.Cursor__Next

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

/-- The root's entries are the dump's names, each with the empty value. -/
private theorem rootCurEnts_dumpA (D : Data) :
    bbolt.rootCurEnts D = (dumpA D).map (fun p => (p.1, ([] : GoString))) := by
  rw [dumpA_eq, List.map_map]
  unfold bbolt.rootCurEnts sortedEnts
  rw [← List.map_mergeSort (r := fun a b => !decide (go.GoStringLt b.1 a.1))
    (fun _ _ _ _ => rfl)]
  rfl

/-- A bucket of the dump is one of the data's, with its entries. -/
private theorem dumpA_get (D : Data) (j : Nat) (p : GoString × List BoltEnt)
    (h : (dumpA D)[j]? = some p) : ∃ m, D !! p.1 = some m ∧ p.2 = bktEnts m := by
  rw [dumpA_eq, List.getElem?_map] at h
  cases hs : (sortedEnts D)[j]? with
  | none => rw [hs] at h; cases h
  | some e =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨e.2, (mem_sortedEnts D e).1 (List.mem_of_getElem? hs), rfl⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem hashRead.wp_proof
    (hCursor : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Cursor.spec (GF := GF) (hG := hG))
    (hFirst : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.First.spec (GF := GF) (hG := hG))
    (hNext : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Cursor.Next.spec (GF := GF) (hG := hG))
    (hBucket : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Bucket.spec (GF := GF) (hG := hG))
    (wp_forEach : forEach.spec (GF := GF) (hG := hG)) :
    hashRead.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q T
  wp_start as ⟨Htx, %Hrw⟩
  try wp_auto
  wp_apply hCursor $$ [$Htx] as %c ⟨Htx, Hcur⟩
  try wp_auto
  wp_apply hFirst $$ [$Htx $Hcur] as %k0 %v0 ⟨Htx, Hcur, #Hat⟩
  try wp_auto
  have hlen : (bbolt.rootCurEnts T.cur).length = (dumpA T.cur).length := by
    rw [rootCurEnts_dumpA, List.length_map]
  ihave HI : (∃ (j p : Nat) (ck cv bsl : GoSlice) (acc : List EBkt),
      "next" ∷ next_ptr ↦ ck ∗ "bs" ∷ bs_ptr ↦ bsl ∗
      "Hacc" ∷ bsl ↦* acc ∗ "Hcap" ∷ ownSliceCap EBkt bsl (DFrac.own 1) ∗
      "Hbks" ∷ ([∗list] b;e ∈ acc;(dumpA T.cur).take j, bktOwn (DFrac.own 1) b e) ∗
      "Hcur" ∷ bbolt.boltCur tx γ c T (bbolt.rootCurEnts T.cur) (some p) ∗
      "#Hat" ∷ bbolt.curAt tx γ (bbolt.rootCurEnts T.cur) j ck cv ∗
      "%Hj" ∷ ⌜j < (bbolt.rootCurEnts T.cur).length → p = j⌝ : IProp GF)
      $$ [next bs Hcur Hat]
  · iexists 0, 0, k0, v0, _, []
    iframe
    iframe #
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    rw [List.take_zero]
    isplitl; · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro
    exact fun _ => rfl
  wp_for HI
  cases he : (bbolt.rootCurEnts T.cur)[j]? with
  | none =>
    unfold bbolt.curAt
    rw [he]
    icases Hat with %Hnil
    obtain ⟨rfl, rfl⟩ := Hnil
    simp only [Bool.not_true, ↓reduceIte, decide_true]
    cleanup_bool_decide
    try wp_auto
    have hj : (dumpA T.cur).length ≤ j := by
      rw [← hlen]; exact List.getElem?_eq_none_iff.1 he
    rw [List.take_of_length_le hj]
    iapply HΦ
    isplitl [Htx]; · iexact Htx
    unfold dumpOwn
    iexists acc
    iframe
  | some e =>
    unfold bbolt.curAt
    rw [he]
    icases Hat with ⟨%Hnn, #Hek, #Hev⟩
    rw [_root_.decide_eq_false Hnn]
    simp only [Bool.not_false, ↓reduceIte, decide_true]
    try wp_auto
    -- the `j`-th bucket of the dump
    have hlt : j < (bbolt.rootCurEnts T.cur).length := (List.getElem?_eq_some_iff.1 he).1
    obtain ⟨pd, hpd⟩ : ∃ pd, (dumpA T.cur)[j]? = some pd :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hlt)⟩
    have hepd : e.1 = pd.1 := by
      have h2 := he
      rw [rootCurEnts_dumpA, List.getElem?_map, hpd] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      rw [← h2]
    obtain ⟨m, hm, hpm⟩ := dumpA_get T.cur j pd hpd
    rw [← hepd] at hm
    have hB := hBucket tx γ q T ck e.1 (DFrac.own 1) true
    simp only [↓reduceIte] at hB
    wp_apply hB $$ [$Htx $Hek] as %b ⟨Htx, -, Hb⟩
    · ipureintro; exact Hrw
    icases Hb with (⟨%Hnone, -⟩ | ⟨⟨%-, %Hbnn⟩, #Hb⟩)
    · exfalso; rw [Hnone] at hm; cases hm
    try wp_auto
    rw [_root_.decide_eq_false Hbnn]
    try wp_auto
    wp_apply (wp_txStr tx γ q T ck e.1) $$ [$Hek $Htx] as Htx
    wp_apply wp_forEach tx γ q T b e.1 m $$ [$Htx $Hb] as %psl ⟨Htx, Hpsl⟩
    · ipureintro; exact hm
    try wp_auto
    wp_apply wp_slice_literal (V := EBkt) [{ Name' := e.1, Pairs' := psl }]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hacc $Hcap $Hsl2] as %bsl' ⟨Hacc, Hcap, -⟩
    try wp_auto
    wp_for_post
    have hp := Hj hlt
    subst hp
    wp_apply hNext $$ [$Htx $Hcur] as %ck2 %cv2 ⟨Htx, Hcur, #Hat2⟩
    iframe
    iexists p + 1, (if p + 1 < (bbolt.rootCurEnts T.cur).length then p + 1 else p), ck2, cv2, bsl',
      acc ++ [{ Name' := e.1, Pairs' := psl }]
    iframe
    rw [List.take_add_one, hpd]
    simp only [Option.toList_some]
    isplitl [Hbks Hpsl]
    · iapply BigSepL2.bigSepL2_snoc.2
      iframe
      unfold bktOwn
      isplitr
      · ipureintro; exact hepd
      rw [hpm]
      iexact Hpsl
    isplitl []; · iunfold bbolt.curAt at Hat2; iexact Hat2
    ipureintro
    exact fun h => by rw [ite_eq_left h]

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

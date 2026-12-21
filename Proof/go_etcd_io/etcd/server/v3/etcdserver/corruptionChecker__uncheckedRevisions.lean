/-
`(*corruptionChecker).uncheckedRevisions()` (`corrupt.go:417-434`, the fork's a6650bcb1: `slices.SortFunc` over
`cmp.Compare`): its spec over `Hashes()`'s (`hasherHashOk`), `cmp.Compare`'s and Perennial's `slices.SortFunc`
(#99 boot10, 2026-12-20). Lean-first. The returned prefix's revisions are above the last checked one (the loop's
cut-off), which the checker's `latestP` keeps nonnegative; the sort's order is not used.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.corruptionChecker__uncheckedRevisions
public import Spec.cmp.Compare
public import Perennial.Proof.slices.Link
public import Perennial.Proof.sync.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KvHashSliceBound

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver CorruptionCheck


section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The order `uncheckedRevisions` sorts by: newest first. -/
def unchecked.revGt (a b : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) : Prop :=
  sint.Z b.Revision' < sint.Z a.Revision'

theorem unchecked.revGt_swo : _root_.Perennial.slices.StrictWeakOrder unchecked.revGt where
  strict_weak_order_irrefl _ := by unfold unchecked.revGt; omega
  strict_weak_order_trans _ _ _ h1 h2 := by unfold unchecked.revGt at *; omega
  strict_weak_order_equiv :=
    ⟨fun _ => by unfold unchecked.revGt; omega,
     fun h => by unfold unchecked.revGt at *; omega,
     fun h1 h2 => by unfold unchecked.revGt at *; omega⟩

theorem unchecked.w64_succ (j : Nat) : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word

theorem unchecked.cut_succ (ys : List go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (last : w64) (j : Nat) (x : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash)
    (hcut : ∀ m y, m < j → ys[m]? = some y → sint.Z last < sint.Z y.Revision')
    (hx : ys[j]? = some x) (hgt : ¬ sint.Z x.Revision' ≤ sint.Z last) :
    ∀ m y, m < j + 1 → ys[m]? = some y → sint.Z last < sint.Z y.Revision' := by
  intro m y hm hy
  by_cases hmj : m < j
  · exact hcut m y hmj hy
  · have : m = j := by omega
    subst this
    rw [hx] at hy
    cases hy
    omega

theorem unchecked.pos_take (ys : List go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (last : w64) (j : Nat) (h0 : 0 ≤ sint.Z last)
    (hcut : ∀ m y, m < j → ys[m]? = some y → sint.Z last < sint.Z y.Revision') :
    ∀ h ∈ ys.take j, 0 < sint.Z h.Revision' := by
  intro h hm
  obtain ⟨m, hm', hmx⟩ := List.getElem_of_mem hm
  simp only [List.length_take] at hm'
  have hmj : m < j := by omega
  have := hcut m h hmj (by rw [← hmx, List.getElem_take]; exact List.getElem?_eq_getElem _)
  omega

theorem corruptionChecker.uncheckedRevisions.wp_proof
    (hCompare : cmp.Compare.spec (GF := GF) (hG := hG)) :
    corruptionChecker.uncheckedRevisions.spec (GF := GF) (hG := hG) := by
  intro V cm hz
  wp_start
  icases Hpre with ⟨#Hck, #Hhash, Hrd, Htok⟩
  ihave #Hck' := Hck
  iunfold CorruptionCheck.checkerOk at Hck'
  icases Hck' with ⟨%lg, #Hlg, #Hlgok, #Hhz, #Hguard⟩
  ihave #Hhash' := Hhash
  iunfold CorruptionCheck.hasherHashOk at Hhash'
  icases Hhash' with ⟨#Hagree, %ty, %v, %Hhzeq, #HMid, #HRT, #HHBR, #HHs⟩
  subst Hhzeq
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pslices : isPkgInit (PROP := IProp GF) pkg_id.slices $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply (sync.RWMutex.wp_RLock _ (CorruptionCheck.latestP cm)) $$ [Hrd] as ⟨Hrl, HP⟩
  · iframe
  iunfold CorruptionCheck.latestP at HP
  icases HP with ⟨%last, Hlast, %Hlast0⟩
  (try wp_auto)
  wp_apply (sync.RWMutex.wp_RUnlock _ (CorruptionCheck.latestP cm)) $$ [Hrl Hlast] as Hrd
  · iframe Hrl
    inext
    iunfold CorruptionCheck.latestP
    iexists last
    iframe
    ipureintro; exact Hlast0
  (try wp_auto)
  wp_apply HHs $$ Htok as %sl ⟨Htok, %hs, Hsl, #Hhs⟩
  (try wp_auto)
  wp_func_lits
  (try wp_auto)
  ihave %Hb := kvHashSlice_length_lt sl hs $$ Hsl
  wp_apply (_root_.Perennial.slices.wp_SortFunc unchecked.revGt sl _ hs unchecked.revGt_swo)
    $$ [$Hsl] as %ys ⟨Hsl, %Hperm, -⟩
  · isplitr
    · ipureintro; simp only [maxAddr] at Hb; omega
    unfold _root_.Perennial.slices.cmpImplements
    iintro %a %b
    iintro !> %Φ' _ HΦ'
    wp_auto
    wp_apply hCompare as %r %Hr
    (try wp_auto)
    iapply HΦ'
    ipureintro
    unfold unchecked.revGt
    subst Hr
    by_cases h1 : sint.Z b.Revision' < sint.Z a.Revision'
    · simp only [h1, ↓reduceIte, _root_.iff_true]; word
    · by_cases h2 : sint.Z a.Revision' < sint.Z b.Revision'
      · simp only [h1, h2, ↓reduceIte, _root_.iff_false]; word
      · simp only [h1, h2, ↓reduceIte, _root_.iff_false]; word
  ihave #Hys := (BigSepL.bigSepL_perm (Φ := fun (h : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) =>
      iprop(□ V.H h.Revision' h.CompactRevision' h.Hash')) Hperm).1 $$ Hhs
  (try wp_auto)
  have hlen : ys.length = hs.length := Hperm.length_eq.symm
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  rename_i ki_ptr
  irename : (ki_ptr ↦ (_ : w64) : IProp GF) => ki
  ihave Hinv : (∃ (j : Nat) (k : w64) (h0 : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (r0 : GoSlice),
      "i" ∷ i_ptr ↦ W64 j ∗ "ki" ∷ ki_ptr ↦ k ∗ "hash" ∷ hash_ptr ↦ h0 ∗ "res0" ∷ «$res0_ptr» ↦ r0 ∗
      "Hsl" ∷ sl ↦* ys ∗ "last" ∷ lastRevisionChecked_ptr ↦ last ∗ "hashes" ∷ hashes_ptr ↦ sl ∗
      "HΦ" ∷ (▷ ∀ (sl' : GoSlice), (checkerReader cm ∗ V.Tok ∗
        ∃ hs' : List go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash, sl' ↦* hs' ∗
          ([∗list] h ∈ hs', □ V.H h.Revision' h.CompactRevision' h.Hash') ∗
          ⌜∀ h ∈ hs', 0 < sint.Z h.Revision'⌝) -∗ Φ #sl') ∗ "Hrd" ∷ checkerReader cm ∗ "Htok" ∷ V.Tok ∗
      "%Hj" ∷ ⌜j ≤ ys.length ∧ ∀ m x, m < j → ys[m]? = some x → sint.Z last < sint.Z x.Revision'⌝ : IProp GF)
      $$ [i ki hash «$res0» Hsl lastRevisionChecked hashes HΦ Hrd Htok]
  · iexists 0, _, _, _
    iframe
    ipureintro; exact ⟨by omega, fun m x hm => by omega⟩
  wp_for Hinv
  obtain ⟨hjl, hcut⟩ := Hj
  have hlb : (ys.length : Int) < 2 ^ 47 := by rw [hlen]; simpa [maxAddr] using Hb
  by_cases hj : j < ys.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    try wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, ys[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash.ty) sl
      (sint.Z (W64 (j : Int))) ys (DFrac.own 1) x h0) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [hsj]; exact hx
    try wp_auto
    by_cases hgt : sint.Z x.Revision' ≤ sint.Z last
    · -- `return hashes[:j]`
      -- the revisions before `j` are above `last`
      simp only [decide_eq_true hgt]
      (try wp_auto)
      ihave %Hwf := ownSlice_wf $$ Hsl
      have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (j : Int)) ∧
          sint.Z (W64 (j : Int)) ≤ sint.Z sl.cap := ⟨by word, by word, by have := Hwf.2; word⟩
      simp only [hb, and_self, ↓reduceIte]
      (try wp_auto)
      iapply wp_for_post_return
      (try wp_auto)
      have htk : subslice (sint.nat (W64 0)) (sint.nat (W64 (j : Int))) ys = ys.take j := by
        have e0 : sint.nat (W64 0) = 0 := by word
        have ej : sint.nat (W64 (j : Int)) = j := by word
        rw [e0, ej]; simp [subslice]
      have hsp := (ownSlice_slice (GF := GF) (V := go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) (W64 0) (W64 (j : Int)) sl (DFrac.own 1) ys ⟨by word, by word, by word⟩).1
      rw [htk] at hsp
      icases hsp $$ Hsl with ⟨-, Hsub, -⟩
      ihave #Hys2 : [∗list] y ∈ (ys.take j ++ ys.drop j), iprop(□ V.H y.Revision' y.CompactRevision' y.Hash') $$ []
      · rw [List.take_append_drop]; iexact Hys
      icases (BigSepL.bigSepL_append (Φ := fun _ (y : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) =>
          iprop(□ V.H y.Revision' y.CompactRevision' y.Hash'))).1 $$ Hys2 with ⟨#Hpre, -⟩
      iapply HΦ
      iframe Hrd Htok
      iexists (ys.take j)
      iframe Hsub Hpre
      ipureintro
      exact unchecked.pos_take ys last j Hlast0 hcut
    · -- the next hash
      simp only [decide_eq_false hgt]
      (try wp_auto)
      iapply wp_for_post_do
      (try wp_auto)
      have hw := unchecked.w64_succ j
      rw [hw]
      iexists (j + 1), _, _, _
      iframe
      ipureintro
      exact ⟨by omega, unchecked.cut_succ ys last j x hcut hx hgt⟩
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjy : j = ys.length := by omega
    try wp_auto
    iapply HΦ
    iframe Hrd Htok
    iexists ys
    iframe Hsl Hys
    ipureintro
    have hp := unchecked.pos_take ys last j Hlast0 hcut
    rw [hjy, List.take_length] at hp
    exact hp

end proof

end EtcdGrove
end Perennial

end

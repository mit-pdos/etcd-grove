/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/types/parse.lean`: after `j` entries, `s` is the text of the rest and
the map holds each name's URLs among the first `j`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.parse
public import Perennial.Spec.strings.IndexAny
public import Perennial.Spec.strings.Index
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)
open Iris Iris.BI Iris.ProofMode Iris.Std

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

/-- The names' slices, with the room `append` takes. -/
def types.parseSlices (es : List (GoString × GoString)) (M : GMap GoString GoSlice) : IProp GF :=
  iprop([∗map] n ↦ sl ∈ M, sl ↦* types.urlsAt es n ∗ ownSliceCap GoString sl (DFrac.own 1))

/-- Adding an entry: its name's slice comes out (nil for a new name), and goes back with the entry's URL. -/
theorem types.parseSlices_step (es : List (GoString × GoString)) (e : GoString × GoString) (M : GMap GoString GoSlice)
    (hdom : ∀ n, (M.lookup n).isSome ↔ n ∈ es.map (·.1)) :
    types.parseSlices (GF := GF) (hG := hG) es M ⊢ iprop(
      ((M.lookup e.1).getD (zero_val GoSlice) ↦* types.urlsAt es e.1 ∗
        ownSliceCap GoString ((M.lookup e.1).getD (zero_val GoSlice)) (DFrac.own 1)) ∗
      ∀ sl : GoSlice, sl ↦* types.urlsAt es e.1 ++ [e.2] -∗ ownSliceCap GoString sl (DFrac.own 1) -∗
        types.parseSlices (GF := GF) (hG := hG) (es ++ [e]) (M.insert e.1 sl)) := by
  have hrest : iprop([∗map] n ↦ sl ∈ Iris.Std.PartialMap.delete M e.1, sl ↦* types.urlsAt es n ∗
        ownSliceCap GoString sl (DFrac.own 1)) ⊢
      iprop(∀ sl : GoSlice, sl ↦* types.urlsAt es e.1 ++ [e.2] -∗ ownSliceCap GoString sl (DFrac.own 1) -∗
        types.parseSlices (GF := GF) (hG := hG) (es ++ [e]) (M.insert e.1 sl)) := by
    iintro Hr %sl Hsl Hcap
    unfold types.parseSlices
    iapply (BigSepM.bigSepM_insert_delete (M := GMap GoString) (m := M) (i := e.1) (x := sl)
      (Φ := fun n sl => iprop(sl ↦* types.urlsAt (es ++ [e]) n ∗ ownSliceCap GoString sl (DFrac.own 1)))).2
    isplitl [Hsl Hcap]
    · rw [types.urlsAt_append, if_pos rfl]
      iframe
    iapply (BigSepM.bigSepM_mono (M := GMap GoString) (m := Iris.Std.PartialMap.delete M e.1) ?_) $$ Hr
    intro n sl' hn
    have hne : e.1 ≠ n := by
      rintro rfl
      rw [Iris.Std.LawfulPartialMap.get?_delete_eq rfl] at hn
      cases hn
    rw [types.urlsAt_append, if_neg hne]
  cases hM : M.lookup e.1 with
  | some v =>
    unfold types.parseSlices
    refine (BigSepM.bigSepM_delete (M := GMap GoString) (m := M) (i := e.1) (x := v) hM).1.trans ?_
    exact sep_mono_right hrest
  | none =>
    have h0 : types.urlsAt es e.1 = [] := types.urlsAt_none es _ (by rw [← hdom, hM]; simp)
    have hdel : ∀ {n v}, Iris.Std.PartialMap.get? (Iris.Std.PartialMap.delete M e.1) n = some v →
        Iris.Std.PartialMap.get? M n = some v := by
      intro n v hv
      by_cases hn : e.1 = n
      · subst hn; rw [Iris.Std.LawfulPartialMap.get?_delete_eq rfl] at hv; cases hv
      · rwa [Iris.Std.LawfulPartialMap.get?_delete_ne hn] at hv
    iintro H
    isplitr
    · rw [h0]
      simp only [Option.getD_none, show (zero_val GoSlice) = slice.nil from rfl]
      isplitr
      · iapply (ownSlice_nil (V := GoString) (DFrac.own 1))
      · iapply (ownSliceCap_nil (V := GoString))
    iapply hrest
    unfold types.parseSlices
    iapply (BigSepM.bigSepM_insert_delete (M := GMap GoString) (m := M) (i := e.1) (x := zero_val GoSlice)
      (Φ := fun n sl => iprop(sl ↦* types.urlsAt es n ∗ ownSliceCap GoString sl (DFrac.own 1)))).1.trans sep_elim_right
    iapply (BigSepM.bigSepM_insert (M := GMap GoString) (m := M) (i := e.1) (x := zero_val GoSlice)
      (Φ := fun n sl => iprop(sl ↦* types.urlsAt es n ∗ ownSliceCap GoString sl (DFrac.own 1))) hM).2
    iframe H
    rw [h0, show (zero_val GoSlice) = slice.nil from rfl]
    isplitr
    · iapply (ownSlice_nil (V := GoString) (DFrac.own 1))
    · iapply (ownSliceCap_nil (V := GoString))

theorem types.parse.wp_proof
    (hIndexAny : strings.IndexAny.spec (GF := GF) (hG := hG))
    (hIndex : strings.Index.spec (GF := GF) (hG := hG)) :
    types.parse.spec (GF := GF) (hG := hG) := by
  intro es Hok Hlen
  wp_start
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoSlice)) as %mp Hmap
  ihave HI : (∃ (j : Nat) (M : GMap GoString GoSlice),
      "s" ∷ s_ptr ↦ types.clusterStr (es.drop j) ∗ "Hmap" ∷ mp ↦$ M ∗
      "Hsls" ∷ types.parseSlices (es.take j) M ∗
      "%Hj" ∷ ⌜j ≤ es.length ∧ (types.clusterStr (es.drop j)).length < 2 ^ 63 ∧ ∀ n, (M.lookup n).isSome ↔ n ∈ (es.take j).map (·.1)⌝ : IProp GF)
    $$ [s Hmap]
  · iexists 0, ∅
    iframe
    isplitl
    · unfold types.parseSlices
      iapply BigSepM.bigSepM_empty.2; itrivial
    ipureintro
    exact ⟨by omega, Hlen, fun n => by simp⟩
  wp_for HI
  obtain ⟨Hjl, Hbd, Hdom⟩ := Hj
  by_cases hj : j < es.length
  · obtain ⟨e, he⟩ : ∃ e, es[j]? = some e := ⟨_, List.getElem?_eq_getElem hj⟩
    have heok : types.entryOk e := Hok e (List.mem_of_getElem? he)
    have hdrop : es.drop j = e :: es.drop (j + 1) := by
      have := List.drop_eq_getElem_cons hj
      rw [List.getElem?_eq_getElem hj] at he
      rw [this, Option.some.inj he]
    have hne : types.clusterStr (es.drop j) ≠ ([] : GoString) := by
      rw [hdrop]; exact types.clusterStr_ne_nil _ _
    simp only [decide_eq_false hne, Bool.not_false, _root_.decide_true, ↓reduceIte]
    wp_auto
    -- the entry, and the rest of the text
    wp_apply hIndexAny _ _ $$ [$Hstr] as %i %hi
    have hv := hi (by decide)
    clear hi
    wp_join iprop("key" ∷ key_ptr ↦ types.entryStr e ∗ "s" ∷ s_ptr ↦ types.clusterStr (es.drop (j + 1)))
      with [key s i] as ⟨key, s⟩
    · cases hr : es.drop (j + 1) with
      | nil =>
        rw [hdrop, hr, types.clusterStr_single, types.commaIndex_single e heok] at hv
        subst hv
        exact absurd Hif (by decide)
      | cons f r =>
        rw [hdrop, hr, types.clusterStr_cons]
        rw [hdrop, hr, types.clusterStr_cons, types.commaIndex_cons e heok] at hv
        subst hv
        generalize hT : types.clusterStr (f :: r) = T
        have hlt : ((types.entryStr e ++ W8 44 :: T).length : Int) = (types.entryStr e).length + 1 + T.length := by
          simp only [List.length_append, List.length_cons]; omega
        have hle0 : sint.Z (W64 ((types.entryStr e).length : Int)) ≤ ((types.entryStr e ++ W8 44 :: T).length : Int) := by
          rw [hlt]; word
        rw [ite_eq_left (And.intro (by decide : 0 ≤ sint.Z (W64 0)) (And.intro Hif hle0))]
        wp_auto
        wp_apply wp_string_len as %hb
        have hb' : ((types.entryStr e ++ W8 44 :: T).length : Int) < 2 ^ 63 := by exact_mod_cast hb
        rw [hlt] at hb'
        have h1 : sint.nat (W64 ((types.entryStr e).length : Int)) = (types.entryStr e).length := by word
        have h2 : sint.nat (W64 ((types.entryStr e).length : Int) + W64 1) = (types.entryStr e).length + 1 := by word
        have h3 : sint.nat (W64 ((types.entryStr e ++ W8 44 :: T).length : Int)) = (types.entryStr e).length + 1 + T.length := by
          rw [hlt]; word
        rw [ite_eq_left (by rw [hlt]; word)]
        have hk : (types.entryStr e ++ W8 44 :: T).take (sint.nat (W64 ((types.entryStr e).length : Int))) = types.entryStr e := by
          rw [h1, List.take_left]
        have ht : ((types.entryStr e ++ W8 44 :: T).drop (sint.nat (W64 ((types.entryStr e).length : Int) + W64 1))).take
            (sint.nat (W64 ((types.entryStr e ++ W8 44 :: T).length : Int)) -
              sint.nat (W64 ((types.entryStr e).length : Int) + W64 1)) = T := by
          rw [h2, h3, Nat.add_sub_cancel_left, ← List.drop_drop, List.drop_left]
          simp
        simp only [Nat.sub_zero, List.drop_zero, hk, ht]
        wp_auto
        wp_join_done
    · cases hr : es.drop (j + 1) with
      | nil =>
        rw [hdrop, hr, types.clusterStr_single]
        iframe
      | cons f r =>
        rw [hdrop, hr, types.clusterStr_cons, types.commaIndex_cons e heok] at hv
        subst hv
        rw [hdrop, hr, types.clusterStr_cons, List.length_append, List.length_cons] at Hbd
        exact absurd (show sint.Z (W64 0) ≤ sint.Z (W64 ((types.entryStr e).length : Int)) by word) Hif
    simp only [decide_eq_false (types.entryStr_ne_nil e)]
    wp_auto
    wp_apply hIndex $$ [$Hstr] as %hlen
    rw [types.eqIndex e heok]
    have hbound := hlen (by decide)
    clear hlen
    have hel : (types.entryStr e).length = e.1.length + 1 + e.2.length := by
      simp only [types.entryStr, List.length_append, List.length_cons, List.length_nil]
    rw [hel] at hbound
    have hge : sint.Z (W64 0) ≤ sint.Z (W64 (e.1.length : Int)) := by word
    rw [decide_eq_true hge]
    wp_auto
    have hprefix : sint.nat (W64 (e.1.length : Int)) = e.1.length := by word
    have hle : sint.Z (W64 (e.1.length : Int)) ≤ ((types.entryStr e).length : Int) := by
      rw [hel]; word
    rw [ite_eq_left (And.intro (by decide : 0 ≤ sint.Z (W64 0)) (And.intro hge hle))]
    have hkey : (types.entryStr e).take (sint.nat (W64 (e.1.length : Int))) = e.1 := by
      rw [hprefix]; simp only [types.entryStr, List.append_assoc, List.take_left]
    simp only [Nat.sub_zero, List.drop_zero, hkey]
    wp_auto
    wp_apply wp_string_len as %_
    have hidx : sint.nat (W64 (e.1.length : Int) + W64 1) = e.1.length + 1 := by word
    have hsize : sint.nat (W64 ((types.entryStr e).length : Int)) = e.1.length + 1 + e.2.length := by
      rw [hel]; word
    rw [ite_eq_left (by rw [hel]; word)]
    have hval : ((types.entryStr e).drop (sint.nat (W64 (e.1.length : Int) + W64 1))).take
        (sint.nat (W64 ((types.entryStr e).length : Int)) - sint.nat (W64 (e.1.length : Int) + W64 1)) = e.2 := by
      rw [hidx, hsize, Nat.add_sub_cancel_left, types.entryStr, List.append_assoc, ← List.drop_drop, List.drop_left]
      simp
    simp only [hval]
    wp_auto
    wp_apply wp_map_lookup1 _ _ mp M e.1 (DFrac.own 1) $$ [$Hmap] as Hmap
    wp_apply wp_slice_literal (V := GoString) [e.2]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_auto
    have htk : es.take (j + 1) = es.take j ++ [e] := by rw [List.take_add_one, he]; rfl
    have hdom' : ∀ sl : GoSlice, ∀ n, ((M.insert e.1 sl).lookup n).isSome ↔ n ∈ (es.take (j + 1)).map (·.1) := by
      intro sl n
      rw [htk, List.map_append, List.mem_append, ← Hdom n]
      by_cases hn : e.1 = n
      · subst hn; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hn]; simp [Ne.symm hn]
    icases types.parseSlices_step (es.take j) e M Hdom $$ Hsls with ⟨⟨Hold, Hcap⟩, Hsls⟩
    wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [$Hold $Hcap $Hsl1] as %out ⟨Hout, Hcap, -⟩
    wp_apply wp_mapInsert (K := GoString) (V := GoSlice) _ mp M e.1 out $$ [$Hmap] as Hmap
    wp_for_post
    ihave Hsls := Hsls $$ Hout Hcap
    iframe
    iexists j + 1, _
    iframe Hmap
    rw [htk]
    iframe
    ipureintro
    refine ⟨by omega, ?_, by rw [← htk]; exact hdom' out⟩
    cases hr : es.drop (j + 1) with
    | nil => simp [types.clusterStr_nil]
    | cons f r =>
      rw [hdrop, hr, types.clusterStr_cons, List.length_append, List.length_cons] at Hbd
      omega
  · have hje : j = es.length := by omega
    subst hje
    have h0 : types.clusterStr (es.drop es.length) = ([] : GoString) := by rw [List.drop_length]; rfl
    simp only [decide_eq_true h0, Bool.not_true]
    rw [if_neg (by simp [false_neq_true]), if_pos (by simp)]
    wp_auto
    iapply HΦ
    rw [List.take_length] at Hdom
    rw [List.take_length]
    iframe Hmap
    isplitl
    · unfold types.parseSlices
      rw [BigSepM.bigSepM_sep_eq]
      icases Hsls with ⟨H, -⟩
      iexact H
    ipureintro; exact Hdom

end proof

end EtcdGrove
end Perennial

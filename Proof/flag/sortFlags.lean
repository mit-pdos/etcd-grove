/-
`sortFlags` (see its spec). The pointers are sorted by the names they point to, so the comparison is right only on
the pointers of the map (`slices.SortFunc.specOn`).
-/
module

public import Spec.flag.sortFlags
public import Proof.flag.Lemmas
public import Spec.slices.SortFuncOn
public import Perennial.Proof.strings.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.flag.Assumptions]

namespace flag

/-- The name under which the map holds the pointer `l`. -/
def ptrName (m : GMap GoString Loc) (l : Loc) : GoString :=
  open Classical in if h : ∃ n, m !! n = some l then h.choose else []

theorem ptrName_spec {m : GMap GoString Loc} {l : Loc} (h : ∃ n, m !! n = some l) :
    m !! ptrName m l = some l := by
  unfold ptrName; rw [dite_eq_left h]; exact h.choose_spec

/-- The pointer the map holds for `n`. -/
def ptrAt (m : GMap GoString Loc) (n : GoString) : Loc := (m !! n).getD null

theorem swo_ptrName (m : GMap GoString Loc) :
    _root_.Perennial.slices.StrictWeakOrder (fun a b => go.GoStringLt (ptrName m a) (ptrName m b)) where
  strict_weak_order_irrefl _ := go.goStringLt_irrefl _
  strict_weak_order_trans _ _ _ h1 h2 := go.goStringLt_trans h1 h2
  strict_weak_order_equiv := by
    have h := _root_.Perennial.slices.StrictWeakOrder_goStringLt.strict_weak_order_equiv
    exact ⟨fun _ => h.refl _, fun h1 => h.symm h1, fun h1 h2 => h.trans h1 h2⟩

/-- Sorted by the names the map gives, the pointers point to the flags in the order of `visitOrder`. -/
theorem sorted_visitOrder {m : GMap GoString Loc} {fls : List _root_.Perennial.flag.Flag} {keys : List GoString}
    {ls : List Loc}
    (Hnd : (fls.map (·.Name')).Nodup) (Hdom : ∀ n, (m !! n).isSome ↔ n ∈ fls.map (·.Name'))
    (Hname : ∀ n l, m !! n = some l → ptrName m l = n)
    (Hk : ∀ k, k ∈ keys ↔ (m !! k).isSome) (Hkn : keys.Nodup)
    (Hp : (keys.map (ptrAt m)).Perm ls)
    (Hs : ∀ (i j : Nat) (xi xj : Loc), ls[i]? = some xi → ls[j]? = some xj →
      i < j → ¬ go.GoStringLt (ptrName m xj) (ptrName m xi)) :
    ∃ fls', visitOrder fls' fls ∧ ls.length = fls'.length ∧
      ∀ (i : Nat) (l : Loc) (fl : _root_.Perennial.flag.Flag), ls[i]? = some l → fls'[i]? = some fl →
        fl ∈ fls ∧ m !! fl.Name' = some l := by
  let g : GoString → _root_.Perennial.flag.Flag := fun n => (fls.find? (fun fl => decide (fl.Name' = n))).getD (zero_val _)
  have hg : ∀ n, (m !! n).isSome → g n ∈ fls ∧ (g n).Name' = n := by
    intro n hn
    obtain ⟨x, hx, hxn⟩ := List.mem_map.1 ((Hdom n).1 hn)
    cases hc : fls.find? (fun fl => decide (fl.Name' = n)) with
    | none => exact absurd (List.find?_eq_none.1 hc x hx) (by simp [hxn])
    | some y =>
      simp only [g, hc, Option.getD_some]
      exact ⟨List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩
  have hgf : ∀ fl ∈ fls, g fl.Name' = fl := by
    intro fl hfl
    have h := hg fl.Name' ((Hdom _).2 (List.mem_map_of_mem hfl))
    have hu : ∀ (l : List _root_.Perennial.flag.Flag), (l.map (·.Name')).Nodup → ∀ a ∈ l, ∀ b ∈ l,
        a.Name' = b.Name' → a = b := by
      intro l
      induction l with
      | nil => intro _ a ha; cases ha
      | cons x xs ih =>
        intro hn a ha b hb e
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.1 ha with rfl | ha'
        · rcases List.mem_cons.1 hb with rfl | hb'
          · rfl
          · exact absurd (e ▸ List.mem_map_of_mem hb') hn.1
        · rcases List.mem_cons.1 hb with rfl | hb'
          · exact absurd (e ▸ List.mem_map_of_mem ha') hn.1
          · exact ih hn.2 a ha' b hb' e
    exact hu fls Hnd _ h.1 _ hfl h.2
  have hat : ∀ k ∈ keys, m !! k = some (ptrAt m k) := by
    intro k hk
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((Hk k).1 hk)
    simp only [ptrAt, hl, Option.getD_some]
  have hls : ∀ l ∈ ls, m !! ptrName m l = some l := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (Hp.mem_iff.2 hl)
    rw [Hname _ _ (hat k hk)]; exact hat k hk
  have hnk : (keys.map (ptrAt m)).map (ptrName m) = keys := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun k hk => Hname _ _ (hat k hk)).trans (List.map_id _)
  have hlsn : (ls.map (ptrName m)).Nodup := (Hp.map (ptrName m)).nodup_iff.1 (by rw [hnk]; exact Hkn)
  refine ⟨ls.map (fun l => g (ptrName m l)), ⟨?_, ?_⟩, by simp, ?_⟩
  · have h1 : (ls.map (fun l => g (ptrName m l))).Perm (keys.map g) := by
      have h := ((Hp.map (ptrName m)).map g).symm
      rw [hnk, List.map_map] at h
      exact h
    have h2 : (keys.map g).Perm ((fls.map (·.Name')).map g) :=
      ((List.perm_ext_iff_of_nodup Hkn Hnd).2 fun k => (Hk k).trans (Hdom k)).map g
    refine h1.trans (h2.trans ?_)
    rw [List.map_map]
    have h3 : fls.map (g ∘ (·.Name')) = fls :=
      (List.map_congr_left (g := id) fun fl hfl => hgf fl hfl).trans (List.map_id _)
    rw [h3]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have hmi := hls _ (List.getElem_mem hi)
    have hmj := hls _ (List.getElem_mem hj)
    rw [(hg _ (by rw [hmi]; rfl)).2, (hg _ (by rw [hmj]; rfl)).2]
    have hns := Hs i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
    rcases Classical.em (go.GoStringLt (ptrName m ls[i]) (ptrName m ls[j])) with h | h
    · exact h
    · exfalso
      have he := go.goStringLt_eq_of_not_lt h hns
      have := (List.pairwise_iff_getElem.1 hlsn) i j (by simpa using hi) (by simpa using hj) hij
      apply this
      rw [List.getElem_map, List.getElem_map, he]
  · intro i l fl hl hfl
    rw [List.getElem?_map, hl] at hfl
    obtain rfl := Option.some.inj hfl
    have hm := hls l (List.mem_of_getElem? hl)
    have h := hg _ (by rw [hm]; rfl)
    exact ⟨h.1, by rw [h.2]; exact hm⟩

end flag

theorem flag.sortFlags.wp_proof
    (wp_Compare : strings.Compare.spec (GF := GF) (hG := hG))
    (wp_SortFunc : slices.SortFunc.specOn (GF := GF) (hG := hG)) :
    flag.sortFlags.spec (GF := GF) (hG := hG) := by
  intro r m fls Hnd Hdom Hbound
  wp_start as ⟨Hm, #Hptrs⟩
  -- each pointer is held under the name of the flag it points to, and under no other
  ihave %Hname : ⌜∀ n l, m !! n = some l → flag.ptrName m l = n⌝ $$ []
  · iapply pure_forall.2
    iintro %n
    iapply pure_forall.2
    iintro %l
    iapply pure_forall.2
    iintro %hl
    have hl' := flag.ptrName_spec ⟨n, hl⟩
    ihave ⟨%fl, %hfl, #Hl⟩ := Hptrs $$ %_ %_ %hl
    ihave ⟨%fl', %hfl', #Hl'⟩ := Hptrs $$ %_ %_ %hl'
    unfold flag.isFlagPtr
    ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ Hl Hl'
    ipureintro
    rw [← hfl.2, ← hfl'.2, he]
  wp_auto
  wp_apply flag.wp_lenN $$ Hm as ⟨Hm, %Hsz⟩
  wp_apply wp_slice_make2 (V := Loc) $$ [] as %sl ⟨Hsl, -⟩
  · ipureintro; word
  wp_apply flag.wp_forRangeN (fun keys i => iprop(∃ (l0 : Loc), ⌜0 ≤ i⌝ ∗
      i_ptr ↦ W64 i ∗ f_ptr ↦ l0 ∗ result_ptr ↦ sl ∗
      sl ↦* ((keys.take i.toNat).map (flag.ptrAt m) ++ List.replicate (keys.length - i.toNat) (zero_val Loc)))) $$ Hm
  iintro %keys %hk
  obtain ⟨hk, hkl, hkn⟩ := hk
  have hszl : sint.nat (W64 (GMap.size m : Int)) = keys.length := by rw [hkl]; word
  isplitl [Hsl result i f]
  · iexists _
    iframe
    rw [hszl]
    isplitr
    · ipureintro; exact Int.le_refl _
    · simp only [Int.toNat_zero, List.take_zero, List.map_nil, List.nil_append, Nat.sub_zero]
      iexact Hsl
  isplitl []
  · imodintro
    iintro %i %key %v %hkv ⟨%l0, %hi0, i, f, result, Hsl⟩
    have hil : i.toNat < keys.length := (List.getElem?_eq_some_iff.1 hkv.1).1
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    have hsl : sint.Z sl.len = keys.length := by
      have := Hsll.1
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate] at this
      have hn : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
      omega
    have hiw : sint.Z (W64 i) = i := by word
    wp_auto
    rw [ite_eq_left (by rw [hiw, hsl]; omega)]
    wp_apply wp_store_slice_index (V := Loc) sl _ _ v $$ [Hsl] as Hsl
    · iframe Hsl
      ipureintro
      rw [hiw, Hsll.1]
      have hn : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
      omega
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists _
    have hv : v = flag.ptrAt m key := by simp only [flag.ptrAt, hkv.2, Option.getD_some]
    have hset : (List.map (flag.ptrAt m) (List.take i.toNat keys) ++
        List.replicate (keys.length - i.toNat) (zero_val Loc)).set (sint.Z (W64 i)).toNat v =
        List.map (flag.ptrAt m) (List.take (i + 1).toNat keys) ++
          List.replicate (keys.length - (i + 1).toNat) (zero_val Loc) := by
      have h1 : (i + 1).toNat = i.toNat + 1 := by omega
      have h2 : keys.length - i.toNat = (keys.length - (i.toNat + 1)) + 1 := by omega
      have h3 : (List.map (flag.ptrAt m) (List.take i.toNat keys)).length = i.toNat := by
        simp only [List.length_map, List.length_take]; omega
      rw [hiw, h1, List.take_add_one, hkv.1, h2, List.replicate_succ]
      rw [List.set_append_right _ _ (by omega), h3, Nat.sub_self, List.set_cons_zero, hv]
      simp
    rw [hset]
    have hip : W64 i + W64 1 = W64 (i + 1) := by word
    try rw [hip]
    iframe
    ipureintro; omega
  iintro ⟨%l0, -, i, f, result, Hsl⟩ Hm
  have hall : List.map (flag.ptrAt m) (List.take ((GMap.size m : Int)).toNat keys) ++
      List.replicate (keys.length - ((GMap.size m : Int)).toNat) (zero_val Loc) = keys.map (flag.ptrAt m) := by
    rw [Int.toNat_natCast, ← hkl, List.take_length, Nat.sub_self]; simp
  rw [hall]
  have hkf : keys.length = fls.length := by
    have h := (List.perm_ext_iff_of_nodup hkn Hnd).2 fun k => (hk k).trans (Hdom k)
    rw [h.length_eq, List.length_map]
  have hat : ∀ k ∈ keys, m !! k = some (flag.ptrAt m k) := by
    intro k hk'
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((hk k).1 hk')
    simp only [flag.ptrAt, hl, Option.getD_some]
  wp_auto
  wp_apply wp_SortFunc (fun l => ∃ n, m !! n = some l)
    (fun a b => go.GoStringLt (flag.ptrName m a) (flag.ptrName m b)) sl _ (keys.map (flag.ptrAt m))
    (flag.swo_ptrName m)
    (by intro l hl
        obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hl
        exact ⟨k, hat k hk'⟩) $$ [Hsl] as %ls ⟨Hsl, %Hperm, %Hsorted⟩
  · iframe Hsl
    isplitr
    · ipureintro; rw [List.length_map]; omega
    unfold slices.cmpImplementsOn
    iintro %x %y
    wp_start as %hxy
    obtain ⟨⟨nx, hx⟩, ⟨ny, hy⟩⟩ := hxy
    ihave ⟨%fx, %hfx, #Hx⟩ := Hptrs $$ %_ %_ %hx
    ihave ⟨%fy, %hfy, #Hy⟩ := Hptrs $$ %_ %_ %hy
    unfold flag.isFlagPtr
    iStructNamed Hx
    iStructNamed Hy
    wp_auto
    wp_apply wp_Compare
    iapply HΦ
    ipureintro
    rw [Hname _ _ hx, Hname _ _ hy, ← hfx.2, ← hfy.2]
    unfold strings.compareResult
    split
    · rename_i h; exact ⟨fun _ => h, fun _ => by decide⟩
    · rename_i h
      split
      · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩
      · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩
  obtain ⟨fls', hord, hlen, hidx⟩ := flag.sorted_visitOrder Hnd Hdom Hname hk hkn Hperm Hsorted
  iapply HΦ
  iframe Hm Hsl
  isplitr
  · ipureintro; exact ⟨hord, hlen⟩
  imodintro
  iintro %i %l %fl %h
  have h' := hidx i l fl h.1 h.2
  ihave ⟨%fl2, %hfl2, #Hl⟩ := Hptrs $$ %_ %_ %h'.2
  have he : fl2 = fl := by
    have hu := List.pairwise_iff_getElem.1 Hnd
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hfl2.1
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 h'.1
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · exact absurd (by rw [List.getElem_map, List.getElem_map]; exact hfl2.2) (hu a b (by simpa using ha) (by simpa using hb) hab)
    · subst hab; rfl
    · exact absurd (by rw [List.getElem_map, List.getElem_map]; exact hfl2.2.symm) (hu b a (by simpa using hb) (by simpa using ha) hab)
  subst he
  iexact Hl

end proof

end EtcdGrove
end Perennial

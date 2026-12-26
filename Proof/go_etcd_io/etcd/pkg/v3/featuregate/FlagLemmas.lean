/-
Pure facts of the feature gate's flag methods (`featureGate.Set`, `SetFromMap`, `String`, `KnownFeatures`;
p2-su-gate, 2026-12-24), over the definitions of `Defs.lean`: one step of each loop, and what `Enabled`
answers after `SetFromMap` (`gateValue_setGates`). Also the facts of `fmt` for a value of type `Feature` or
`prerelease`, strings with no methods. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.Defs
public import Proof.maps.CopyPrefix
public import Perennial.Proof.fmt.PureArgs
public import Perennial.Golang.Theory.TypeSet

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace featuregate

open Iris go_etcd_io.etcd.pkg.v3.featuregate

/-! ### Lists of lines -/

/-- `m`'s entries, listed by the keys `keys` (every key once), are `m.toList` in another order. -/
theorem toList_perm_keys {V T : Type} (m : GMap GoString V) (keys : List GoString)
    (f : GoString → V → Option T)
    (hmem : ∀ k, k ∈ keys ↔ (m !! k).isSome) (hnd : keys.Nodup) :
    (m.toList.filterMap fun kv => f kv.1 kv.2).Perm (keys.filterMap fun k => (m !! k).bind (f k)) := by
  have h : m.toList.Perm (keys.filterMap fun k => (m !! k).map (k, ·)) := by
    rw [List.perm_ext_iff_of_nodup]
    · rintro ⟨k, v⟩
      rw [GMap.mem_toList, List.mem_filterMap]
      constructor
      · intro hk
        exact ⟨k, (hmem k).2 (by rw [hk]; rfl), by rw [hk]; rfl⟩
      · rintro ⟨k', -, hk'⟩
        rw [Option.map_eq_some_iff] at hk'
        obtain ⟨v', h1, h2⟩ := hk'
        cases h2; exact h1
    · have := GMap.toList_keys_nodup m
      rw [List.Nodup, List.pairwise_map] at this
      exact this.imp fun h he => h (by rw [he])
    · rw [List.Nodup, List.pairwise_filterMap]
      refine List.Pairwise.imp ?_ hnd
      intro a b hab x hx y hy he
      rw [Option.map_eq_some_iff] at hx hy
      obtain ⟨v, -, rfl⟩ := hx
      obtain ⟨w, -, rfl⟩ := hy
      cases he; exact hab rfl
  have h2 := h.filterMap fun kv => f kv.1 kv.2
  rw [List.filterMap_filterMap] at h2
  refine h2.trans (List.Perm.of_eq ?_)
  congr 1
  funext k
  cases m !! k <;> rfl

theorem length_intercalate_cons (sep a : GoString) (l : List GoString) :
    (sep.intercalate (a :: l)).length = a.length + (l.map fun x => sep.length + x.length).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.intercalate_cons_of_ne_nil (by simp)]
    simp only [List.length_append, ih, List.map_cons, List.sum_cons]
    omega

/-- Joining a list in another order gives a string of the same length. -/
theorem length_intercalate_perm (sep : GoString) {l l' : List GoString} (h : l.Perm l') :
    (sep.intercalate l).length = (sep.intercalate l').length := by
  have hs := (h.map fun x => sep.length + x.length).sum_nat
  match l, l', h with
  | [], [], _ => rfl
  | [], b :: l', h => exact absurd h.symm (by simp)
  | a :: l, [], h => exact absurd h (by simp)
  | a :: l, b :: l', _ =>
    rw [length_intercalate_cons, length_intercalate_cons]
    simp only [List.map_cons, List.sum_cons] at hs
    omega

/-- A joined list has at least as many separators' bytes as items but one. -/
theorem length_le_intercalate (sep : GoString) (hsep : 0 < sep.length) (l : List GoString) :
    l.length ≤ (sep.intercalate l).length + 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [length_intercalate_cons]
    have : l.length ≤ (l.map fun x => sep.length + x.length).sum := by
      induction l with
      | nil => simp
      | cons b l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    simp only [List.length_cons]; omega

/-- An item is no longer than the joined list. -/
theorem length_mem_intercalate (sep : GoString) (l : List GoString) (x : GoString) (h : x ∈ l) :
    x.length ≤ (sep.intercalate l).length := by
  cases l with
  | nil => cases h
  | cons a l =>
    rw [length_intercalate_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have : x.length ≤ (l.map fun x => sep.length + x.length).sum := by
        induction l with
        | nil => cases h
        | cons b l ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 h with rfl | h
          · omega
          · have := ih (List.mem_cons_of_mem _ h) h; omega
      omega

/-- Two sorted versions of a list are the same. -/
theorem sortedOf_unique {l0 l l' : List GoString} (h : sortedOf l0 l) (h' : sortedOf l0 l') : l = l' := by
  have hp : ∀ {m : List GoString}, sortedOf l0 m → m.Pairwise go.GoStringLe := fun {m} hm =>
    List.pairwise_iff_getElem.2 fun i j hi hj hij =>
      hm.2 i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => go.goStringLe_antisymm h1 h2) (hp h) (hp h')
    (h.1.symm.trans h'.1)

open Classical in
/-- Every list has a sorted version. -/
theorem sortedOf_exists (l0 : List GoString) : ∃ l, sortedOf l0 l := by
  let le := fun a b : GoString => decide (go.GoStringLe a b)
  have h := List.pairwise_mergeSort (le := le)
    (fun a b c h1 h2 => decide_eq_true (go.goStringLe_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by
      rcases go.goStringLe_total a b with h | h
      · simp [le, h]
      · simp [le, h]) l0
  refine ⟨l0.mergeSort le, (List.mergeSort_perm l0 le).symm, ?_⟩
  intro i j x y hx hy hij
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  exact of_decide_eq_true (List.pairwise_iff_getElem.1 h i j hi hj hij)

/-! ### `Set`'s parsing -/

/-- `SplitN(s, "=", 2)` returns one piece or two. -/
theorem splitN_two (s : GoString) :
    (∃ a, _root_.Perennial.strings.splitN s go!"=" 2 = [a]) ∨
      ∃ a b, _root_.Perennial.strings.splitN s go!"=" 2 = [a, b] := by
  unfold _root_.Perennial.strings.splitN _root_.Perennial.strings.splitPieces
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  show (∃ a, _root_.Perennial.strings.cutAux go!"=" 0 1 s = [a]) ∨
    ∃ a b, _root_.Perennial.strings.cutAux go!"=" 0 1 s = [a, b]
  simp only [_root_.Perennial.strings.cutAux]
  split
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- A field of `Split(value, ",")` is no longer than `value`. -/
theorem split_field_length (value s : GoString) (h : s ∈ _root_.Perennial.strings.split value go!",") :
    s.length ≤ value.length := by
  have := length_mem_intercalate go!"," _ s h
  rwa [_root_.Perennial.strings.intercalate_split] at this

/-! ### `SetFromMap`'s loop -/

/-- **The text `String` returns is short** when the features set are among the names `ks`, each at most `B` bytes. -/
theorem gateLines_length_le (E : GMap GoString Bool) (ks : List GoString) (B : Nat)
    (hks : ∀ k, (E !! k).isSome → k ∈ ks) (hB : ∀ k ∈ ks, k.length ≤ B) :
    (go!",".intercalate (gateLines E)).length ≤ ks.length * (B + 7) := by
  have hmem : ∀ kv ∈ E.toList, kv.1 ∈ ks := fun kv h =>
    hks kv.1 (by rw [(GMap.mem_toList _ _ _).1 (show (kv.1, kv.2) ∈ E.toList from h)]; rfl)
  have hn : E.toList.length ≤ ks.length := by
    have h := (List.subperm_of_subset (GMap.toList_keys_nodup E) (l₂ := ks) fun k hk => by
      obtain ⟨kv, h, rfl⟩ := List.mem_map.1 hk
      exact hmem kv h).length_le
    rwa [List.length_map] at h
  have hsum : ∀ l : List GoString, (∀ x ∈ l, x.length ≤ B + 6) →
      (go!",".intercalate l).length ≤ l.length * (B + 7) := by
    intro l hl
    have h1 : ∀ l : List GoString, (∀ x ∈ l, x.length ≤ B + 6) →
        (l.map fun x => (go!",").length + x.length).sum ≤ l.length * (B + 7) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro h
        have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        have := h a List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, Nat.add_mul] at *
        omega
    cases l with
    | nil => simp
    | cons a l =>
      have h := h1 (a :: l) hl
      rw [length_intercalate_cons]
      simp only [List.map_cons, List.sum_cons] at h
      omega
  refine Nat.le_trans (hsum _ ?_) ?_
  · intro x hx
    obtain ⟨kv, h, rfl⟩ := List.mem_map.1 hx
    have := hB _ (hmem kv h)
    have : (boolStr kv.2).length ≤ 5 := by cases kv.2 <;> decide
    simp only [gateLine, List.length_append, List.length_cons, List.length_nil]
    omega
  · unfold gateLines
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ hn

section maps
variable [GooseExts]

theorem lookup_stageGates (K : GMap GoString FeatureSpec) (p : GoString) (b : Bool) (f : GoString) :
    stageGates K p b !! f = match K !! f with
      | some s => if s.PreRelease' = p then some b else none
      | none => none := by
  unfold stageGates
  rw [← GMap.fmap_eq, GMap.lookup_fmap', GMap.lookup_filter]
  cases K !! f with
  | none => rfl
  | some s => by_cases h : s.PreRelease' = p <;> simp [Option.filter, h]

theorem lookup_stageGatesOf (K : GMap GoString FeatureSpec) (p g : GoString) (M : GMap GoString Bool)
    (f : GoString) :
    stageGatesOf K p g M !! f = match K !! f with
      | some s => if s.PreRelease' = p then M !! g else none
      | none => none := by
  unfold stageGatesOf
  cases hM : M !! g with
  | none => cases K !! f <;> simp
  | some b => rw [lookup_stageGates]

theorem lookup_setGates (K : GMap GoString FeatureSpec) (E M : GMap GoString Bool) (f : GoString) :
    setGates K E M !! f = ((M !! f).or (E !! f)).or
      (match K !! f with
        | some s => if s.PreRelease' = go!"ALPHA" then M !! go!"AllAlpha" else
            if s.PreRelease' = go!"BETA" then M !! go!"AllBeta" else none
        | none => none) := by
  unfold setGates
  simp only [GMap.lookup_union, lookup_stageGatesOf]
  cases M !! f <;> cases E !! f <;> cases K !! f <;> simp
  next s =>
    by_cases h : s.PreRelease' = go!"ALPHA"
    · have h' : ¬ s.PreRelease' = go!"BETA" := by rw [h]; simp
      simp [h]
    · simp [h]

/-- `SetFromMap` sets registered features only. -/
theorem setGates_keys {K : GMap GoString FeatureSpec} {E M : GMap GoString Bool} (hok : setOk K M)
    (hE : ∀ k, (E !! k).isSome → (K !! k).isSome) (k : GoString) (h : (setGates K E M !! k).isSome) : (K !! k).isSome := by
  cases hK : K !! k with
  | some s => rfl
  | none =>
    rw [lookup_setGates, hK] at h
    cases hM : M !! k with
    | some v =>
      obtain ⟨s, hs, -⟩ := hok k v hM
      rw [hK] at hs; cases hs
    | none =>
      cases hE' : E !! k with
      | some v => have := hE k (by rw [hE']; rfl); rw [hK] at this; cases this
      | none => rw [hM, hE'] at h; cases h

theorem setGates_empty (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) : setGates K E ∅ = E := by
  apply GMap.map_eq; intro f
  rw [lookup_setGates]
  cases E !! f <;> cases K !! f <;> simp

/-- One iteration of `SetFromMap`'s loop, at a feature that is neither `AllAlpha` nor `AllBeta`. -/
theorem setGates_insert (K : GMap GoString FeatureSpec) (E M : GMap GoString Bool) (k : GoString) (v : Bool)
    (ha : k ≠ go!"AllAlpha") (hb : k ≠ go!"AllBeta") :
    setGates K E (<[k := v]> M) = <[k := v]> (setGates K E M) := by
  apply GMap.map_eq; intro f
  simp only [lookup_setGates, GMap.lookup_insert_eq_iff, ha, hb, ↓reduceIte]
  by_cases h : k = f <;> simp [h]

/-- One iteration, at `AllAlpha`, which sets the alpha features not set. -/
theorem setGates_insert_alpha (K : GMap GoString FeatureSpec) (E M : GMap GoString Bool) (v : Bool)
    (hM : M !! go!"AllAlpha" = none) :
    setGates K E (<[go!"AllAlpha" := v]> M) =
      <[go!"AllAlpha" := v]> (setGates K E M) ∪ stageGates K go!"ALPHA" v := by
  apply GMap.map_eq; intro f
  have hne : ¬ go!"AllAlpha" = go!"AllBeta" := by decide
  simp only [lookup_setGates, GMap.lookup_union, GMap.lookup_insert_eq_iff, lookup_stageGates, hne, hM,
    ↓reduceIte]
  by_cases h : go!"AllAlpha" = f
  · simp only [h, ↓reduceIte, Option.some_or]
  simp only [h, ↓reduceIte]
  cases M !! f <;> cases E !! f <;> cases K !! f <;>
    simp only [Option.some_or, Option.none_or, Option.or_none]
  next s =>
    by_cases h1 : s.PreRelease' = go!"ALPHA" <;> simp [h1]

/-- One iteration, at `AllBeta`, which sets the beta features not set. -/
theorem setGates_insert_beta (K : GMap GoString FeatureSpec) (E M : GMap GoString Bool) (v : Bool)
    (hM : M !! go!"AllBeta" = none) :
    setGates K E (<[go!"AllBeta" := v]> M) =
      <[go!"AllBeta" := v]> (setGates K E M) ∪ stageGates K go!"BETA" v := by
  apply GMap.map_eq; intro f
  have hne : ¬ go!"AllBeta" = go!"AllAlpha" := by decide
  simp only [lookup_setGates, GMap.lookup_union, GMap.lookup_insert_eq_iff, lookup_stageGates, hne, hM,
    ↓reduceIte]
  by_cases h : go!"AllBeta" = f
  · simp only [h, ↓reduceIte, Option.some_or]
  simp only [h, ↓reduceIte]
  cases M !! f <;> cases E !! f <;> cases K !! f <;>
    simp only [Option.some_or, Option.none_or, Option.or_none]
  next s =>
    by_cases h1 : s.PreRelease' = go!"ALPHA"
    · have h' : ¬ go!"ALPHA" = go!"BETA" := by decide
      simp only [h1, h', ↓reduceIte]
      cases M !! go!"AllAlpha" <;> rfl
    · by_cases h2 : s.PreRelease' = go!"BETA" <;> simp [h1, h2]

/-- One iteration of `setUnsetAlphaGates`' loop, at a feature of the stage `p` that is not set. -/
theorem stageGates_insert_unset (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) (p k : GoString)
    (s : FeatureSpec) (b : Bool) (hs : s.PreRelease' = p) (hE : E !! k = none) :
    E ∪ stageGates (<[k := s]> K) p b = <[k := b]> (E ∪ stageGates K p b) := by
  apply GMap.map_eq; intro f
  simp only [GMap.lookup_union, GMap.lookup_insert_eq_iff, lookup_stageGates]
  by_cases h : k = f
  · subst h; simp [hE, hs]
  · simp [h]

/-- One iteration, at a feature that is set. -/
theorem stageGates_insert_set (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) (p k : GoString)
    (s : FeatureSpec) (b : Bool) (hE : (E !! k).isSome) :
    E ∪ stageGates (<[k := s]> K) p b = E ∪ stageGates K p b := by
  apply GMap.map_eq; intro f
  simp only [GMap.lookup_union, GMap.lookup_insert_eq_iff, lookup_stageGates]
  by_cases h : k = f
  · subst h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hE
    simp [hx]
  · simp [h]

/-- One iteration, at a feature of another stage. -/
theorem stageGates_insert_other (K : GMap GoString FeatureSpec) (E : GMap GoString Bool) (p k : GoString)
    (s : FeatureSpec) (b : Bool) (hs : s.PreRelease' ≠ p) (hK : K !! k = none) :
    E ∪ stageGates (<[k := s]> K) p b = E ∪ stageGates K p b := by
  apply GMap.map_eq; intro f
  simp only [GMap.lookup_union, GMap.lookup_insert_eq_iff, lookup_stageGates]
  by_cases h : k = f
  · subst h; simp [hs, hK]
  · simp [h]

/-- **What `Enabled` answers after `SetFromMap(M)`**, `M` having neither `AllAlpha` nor `AllBeta`: `M`'s value
for a feature it has, and for the others what `Enabled` answered before. -/
theorem gateValue_setGates (K : GMap GoString FeatureSpec) (E M : GMap GoString Bool) (f : GoString)
    (ha : M !! go!"AllAlpha" = none) (hb : M !! go!"AllBeta" = none) :
    gateValue K (setGates K E M) f = (M !! f).getD (gateValue K E f) := by
  unfold gateValue
  rw [lookup_setGates, ha, hb]
  cases M !! f <;> cases E !! f <;> cases K !! f <;> simp

end maps

/-! ### `fmt`'s view of `Feature` and `prerelease` -/

section fmt
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.featuregate.Assumptions]

theorem feature_noMethodType : fmt.NoMethodType Feature.ty := by
  refine ⟨?_, by unfold Feature.ty; decide, by go_type_set, by go_type_set, by go_type_set⟩
  unfold fmt.SwitchType Feature.ty
  simp [go.bool, go.float32, go.float64, go.complex64, go.complex128, go.int, go.int8, go.int16, go.int32,
    go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.string, reflect.Value.ty]

theorem prerelease_noMethodType : fmt.NoMethodType prerelease.ty := by
  refine ⟨?_, by unfold prerelease.ty; decide, by go_type_set, by go_type_set, by go_type_set⟩
  unfold fmt.SwitchType prerelease.ty
  simp [go.bool, go.float32, go.float64, go.complex64, go.complex128, go.int, go.int8, go.int16, go.int32,
    go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.string, reflect.Value.ty]

theorem feature_strArg (k : GoString) : fmt.StrArg (interface.mkOk Feature.ty #k) k :=
  .named Feature.ty k feature_noMethodType

theorem prerelease_strArg (k : GoString) : fmt.StrArg (interface.mkOk prerelease.ty #k) k :=
  .named prerelease.ty k prerelease_noMethodType

theorem feature_argWf (k : GoString) : fmt.ArgWf (interface.mk Feature.ty #k) := by
  have hu : underlying Feature.ty = go.string := by rw [go.is_underlying]
  have hint : ¬ fmt.IsIntType Feature.ty := by
    unfold Feature.ty
    simp [fmt.IsIntType, go.int, go.int64, go.int32, go.int16, go.int8, go.uint,
      go.uint64, go.uint32, go.uint16, go.uint8]
  refine ⟨fun h => ⟨k, rfl⟩, fun h => ?_, Or.inr (Or.inr ⟨Or.inr ⟨hint, hu, ?_⟩, k, rfl⟩)⟩
  · exfalso
    rcases h with h | ⟨h, _⟩
    · exact hint h
    · rw [show underlying (interface.mk Feature.ty #k).ty = go.string from hu] at h
      simp [fmt.IsIntType, go.string, go.int, go.int64, go.int32, go.int16, go.int8, go.uint,
        go.uint64, go.uint32, go.uint16, go.uint8] at h
  · exact fmt.NoFmtMethods.of_methodSetIs_nil _

theorem bool_argWf (b : Bool) : fmt.ArgWf (interface.mk go.bool #b) := by
  have hu : underlying go.bool = go.bool := go.IsUnderlying.is_underlying
  refine ⟨fun h => by simp [go.bool, go.string] at h, fun h => ?_, Or.inl (Or.inr (Or.inl rfl))⟩
  exfalso
  simp only [fmt.IsIntArgType, hu] at h
  rcases h with h | ⟨h, _⟩ <;>
    simp [fmt.IsIntType, go.bool, go.int, go.int64, go.int32, go.int16, go.int8, go.uint,
      go.uint64, go.uint32, go.uint16, go.uint8] at h

end fmt

end featuregate
end EtcdGrove
end Perennial

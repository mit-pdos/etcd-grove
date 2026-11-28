/-
Proof of `Spec/.../mvcc/cohortsByRevision.lean` (etcd-io/etcd#22304). Lean-first.

The members not behind the compaction revision are collected (a range over the group's set), sorted
by `minRev` (`sort.Slice`, a trust-boundary axiom), and cut into cohorts (a range over the sorted
slice): a member at most `watchBatchMaxRevs` past the last cohort's `minRev` joins it, else it starts
a cohort of its own (a fresh group). Since the slice is sorted, a cohort's `minRev` (its first
member's) is at or below every later member's.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.cohortsByRevision
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newWatcherGroup
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watcherGroup__add
public import Spec.sort.Slice

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]


namespace mvcc

/-- Each watcher is in at most one of the cohorts `C`. -/
def CDisj (C : List Cohort) : Prop :=
  ∀ (i j : Nat) (ci cj : Cohort) (w : Loc), C[i]? = some ci → C[j]? = some cj →
    (ci.2.2 !! w).isSome → (cj.2.2 !! w).isSome → i = j

theorem cbr_get_snoc {α : Type} (C : List α) (x y : α) (i : Nat) (h : (C ++ [x])[i]? = some y) :
    (i < C.length ∧ C[i]? = some y) ∨ (i = C.length ∧ y = x) := by
  by_cases hi : i < C.length
  · left; rw [List.getElem?_append_left hi] at h; exact ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (by omega)] at h
    have hl : i - C.length < 1 := by
      have := (List.getElem?_eq_some_iff.1 h).1; simpa using this
    have e : i - C.length = 0 := by omega
    rw [e] at h; simp at h
    exact ⟨by omega, h.symm⟩

theorem cbr_disj_new (C : List Cohort) (c' : Cohort) (w : Loc) (hd : CDisj C)
    (hn : ∀ k ∈ C, k.2.2 !! w = none) (hc : ∀ w', (c'.2.2 !! w').isSome → w' = w) :
    CDisj (C ++ [c']) := by
  intro i j ci cj x hi hj hx hy
  rcases cbr_get_snoc C c' ci i hi with ⟨hi1, hi2⟩ | ⟨hi1, ei⟩ <;>
  rcases cbr_get_snoc C c' cj j hj with ⟨hj1, hj2⟩ | ⟨hj1, ej⟩
  · exact hd i j ci cj x hi2 hj2 hx hy
  · rw [ej] at hy
    have := hc x hy; subst this
    rw [hn ci (List.mem_of_getElem? hi2)] at hx; cases hx
  · rw [ei] at hx
    have := hc x hx; subst this
    rw [hn cj (List.mem_of_getElem? hj2)] at hy; cases hy
  · omega

theorem cbr_disj_join (C0 : List Cohort) (c c' : Cohort) (w : Loc) (hd : CDisj (C0 ++ [c]))
    (hn : ∀ k ∈ C0, k.2.2 !! w = none) (hc : ∀ w', w' ≠ w → c'.2.2 !! w' = c.2.2 !! w') :
    CDisj (C0 ++ [c']) := by
  intro i j ci cj x hi hj hx hy
  by_cases hxw : x = w
  · subst hxw
    rcases cbr_get_snoc C0 c' ci i hi with ⟨hi1, hi2⟩ | ⟨hi1, -⟩
    · rw [hn ci (List.mem_of_getElem? hi2)] at hx; cases hx
    rcases cbr_get_snoc C0 c' cj j hj with ⟨hj1, hj2⟩ | ⟨hj1, -⟩
    · rw [hn cj (List.mem_of_getElem? hj2)] at hy; cases hy
    omega
  · have lift : ∀ (k : Nat) (ck : Cohort), (C0 ++ [c'])[k]? = some ck → (ck.2.2 !! x).isSome →
        ∃ ck', (C0 ++ [c])[k]? = some ck' ∧ (ck'.2.2 !! x).isSome := by
      intro k ck hk hkx
      rcases cbr_get_snoc C0 c' ck k hk with ⟨h1, h2⟩ | ⟨h1, e⟩
      · exact ⟨ck, by rw [List.getElem?_append_left h1]; exact h2, hkx⟩
      · refine ⟨c, ?_, by rw [← hc x hxw, ← e]; exact hkx⟩
        rw [List.getElem?_append_right (by omega), h1]; simp
    obtain ⟨a, ha, hax⟩ := lift i ci hi hx
    obtain ⟨b, hb, hbx⟩ := lift j cj hj hy
    exact hd i j a b x ha hb hax hbx

/-- The sorted members: distinct, of `W`, at or past `cr` (with non-negative `minRev`s), all of
them, in `minRev` order. -/
structure CbrXs (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) (cr : w64) (xs : List Loc) :
    Prop where
  nd : xs.Nodup
  mem : ∀ w ∈ xs, (W !! w).isSome ∧ ∃ st, ST !! w = some st ∧ sint.Z cr ≤ sint.Z st.minRev ∧
    0 ≤ sint.Z st.minRev
  all : ∀ w r st, W !! w = some r → ST !! w = some st → sint.Z cr ≤ sint.Z st.minRev → w ∈ xs
  srt : ∀ (i j : Nat) (a b : Loc), xs[i]? = some a → xs[j]? = some b → i < j →
    mrOf ST a ≤ mrOf ST b

/-- The cutting loop's invariant, after the first `n` sorted members. -/
structure CbrInv (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) (cr : w64) (xs : List Loc)
    (n : Nat) (C : List Cohort) : Prop where
  sub : ∀ c ∈ C, ∀ w r, c.2.2 !! w = some r → W !! w = some r ∧ w ∈ xs.take n
  cov : ∀ j w, j < n → xs[j]? = some w → ∃ c ∈ C, c.2.2 !! w = W !! w
  disj : CDisj C
  bnd : ∀ c ∈ C, ∀ w st, (c.2.2 !! w).isSome → ST !! w = some st →
    sint.Z c.1 ≤ sint.Z st.minRev ∧ sint.Z st.minRev ≤ sint.Z c.1 + 1000
  lo : ∀ c ∈ C, 0 ≤ sint.Z c.1 ∧ sint.Z cr ≤ sint.Z c.1
  lb : ∀ c ∈ C, ∀ j y, n ≤ j → xs[j]? = some y → sint.Z c.1 ≤ mrOf ST y
  sz : ∀ c ∈ C, GMap.size c.2.2 ≤ n

theorem CbrInv.init (W : GMap Loc WatchRange) (ST : GMap Loc WatcherSt) (cr : w64) (xs : List Loc) :
    CbrInv W ST cr xs 0 [] :=
  ⟨by simp, fun _ _ h => by omega, fun i _ _ _ _ hi => by simp at hi, by simp, by simp, by simp,
    by simp⟩

theorem cbr_notin {W ST cr xs n C} (h : CbrInv W ST cr xs n C) (hx : CbrXs W ST cr xs) {w : Loc}
    (hw : xs[n]? = some w) : ∀ k ∈ C, k.2.2 !! w = none := by
  intro k hk
  cases e : k.2.2 !! w with
  | none => rfl
  | some r => exact absurd (h.sub k hk w r e).2 (not_mem_take_of_nodup hx.nd hw)

theorem CbrInv.new {W ST cr xs n C} (h : CbrInv W ST cr xs n C) (hx : CbrXs W ST cr xs) {w : Loc}
    {r : WatchRange} {st : WatcherSt} (hw : xs[n]? = some w) (hr : W !! w = some r)
    (hs : ST !! w = some st) (g : Loc) :
    CbrInv W ST cr xs (n + 1) (C ++ [(st.minRev, g, <[w := r]> (∅ : GMap Loc WatchRange))]) := by
  have hmem : w ∈ xs := List.mem_of_getElem? hw
  obtain ⟨-, st', hs', hcr, h0⟩ := hx.mem w hmem
  rw [hs] at hs'; cases hs'
  have hmr : mrOf ST w = sint.Z st.minRev := by unfold mrOf; rw [hs]
  have hnot := cbr_notin h hx hw
  refine ⟨fun c hc x r' hx' => ?_, fun j x hj hxj => ?_, ?_, fun c hc x st1 hx' hs1 => ?_,
    fun c hc => ?_, fun c hc j y hj hy => ?_, fun c hc => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨a, b⟩ := h.sub c hc x r' hx'
      exact ⟨a, (List.take_subset_take_left _ (by omega)) b⟩
    · simp at hc; subst hc
      simp only [GMap.lookup_insert_eq_iff, GMap.lookup_empty] at hx'
      split at hx'
      · rename_i e; subst e; cases hx'
        exact ⟨hr, by rw [mem_take_succ_iff hw]; exact Or.inr rfl⟩
      · cases hx'
  · by_cases hjn : j < n
    · obtain ⟨c, hc, hcx⟩ := h.cov j x hjn hxj
      exact ⟨c, List.mem_append_left _ hc, hcx⟩
    · have : j = n := by omega
      subst this; rw [hw] at hxj; cases hxj
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
        rw [hr]; exact GMap.lookup_insert _ _ _⟩
  · exact cbr_disj_new C _ w h.disj hnot (fun x hx' => by
      simp only [GMap.lookup_insert_eq_iff, GMap.lookup_empty] at hx'
      split at hx' <;> simp_all)
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.bnd c hc x st1 hx' hs1
    · simp at hc; subst hc
      simp only [GMap.lookup_insert_eq_iff, GMap.lookup_empty] at hx'
      split at hx'
      · rename_i e; subst e; rw [hs] at hs1; cases hs1; simp only; omega
      · cases hx'
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.lo c hc
    · simp at hc; subst hc; exact ⟨h0, hcr⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.lb c hc j y (by omega) hy
    · simp at hc; subst hc
      have := hx.srt n j w y hw hy (by omega)
      simp only; omega
  · rcases List.mem_append.1 hc with hc | hc
    · have := h.sz c hc; omega
    · simp at hc; subst hc
      simp only
      rw [GMap.map_size_insert_None _ _ _ (GMap.lookup_empty _), GMap.map_size_empty]; omega

theorem CbrInv.join {W ST cr xs n C0} {c : Cohort} (h : CbrInv W ST cr xs n (C0 ++ [c]))
    (hx : CbrXs W ST cr xs) {w : Loc} {r : WatchRange} {st : WatcherSt} (hw : xs[n]? = some w)
    (hr : W !! w = some r) (hs : ST !! w = some st)
    (hle : sint.Z st.minRev ≤ sint.Z c.1 + 1000) :
    CbrInv W ST cr xs (n + 1) (C0 ++ [(c.1, c.2.1, <[w := r]> c.2.2)]) := by
  have hnot := cbr_notin h hx hw
  have hcl : c ∈ C0 ++ [c] := List.mem_append_right _ (List.mem_singleton_self _)
  have hcw : c.2.2 !! w = none := hnot c hcl
  have hlb : sint.Z c.1 ≤ sint.Z st.minRev := by
    have := h.lb c hcl n w (Nat.le_refl _) hw
    unfold mrOf at this; rw [hs] at this; exact this
  refine ⟨fun c' hc x r' hx' => ?_, fun j x hj hxj => ?_, ?_, fun c' hc x st1 hx' hs1 => ?_,
    fun c' hc => ?_, fun c' hc j y hj hy => ?_, fun c' hc => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨a, b⟩ := h.sub c' (List.mem_append_left _ hc) x r' hx'
      exact ⟨a, (List.take_subset_take_left _ (by omega)) b⟩
    · simp at hc; subst hc
      simp only [GMap.lookup_insert_eq_iff] at hx'
      split at hx'
      · rename_i e; subst e; cases hx'
        exact ⟨hr, by rw [mem_take_succ_iff hw]; exact Or.inr rfl⟩
      · obtain ⟨a, b⟩ := h.sub c hcl x r' hx'
        exact ⟨a, (List.take_subset_take_left _ (by omega)) b⟩
  · by_cases hjn : j < n
    · obtain ⟨c', hc, hcx⟩ := h.cov j x hjn hxj
      have hxw : x ≠ w := by
        intro e; subst e
        exact not_mem_take_of_nodup hx.nd hw (List.mem_iff_getElem?.2 ⟨j, by
          rw [List.getElem?_take, ite_eq_left hjn]; exact hxj⟩)
      rcases List.mem_append.1 hc with hc | hc
      · exact ⟨c', List.mem_append_left _ hc, hcx⟩
      · simp at hc; subst hc
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        simp only [GMap.lookup_insert_eq_iff, Ne.symm hxw, ↓reduceIte]; exact hcx
    · have : j = n := by omega
      subst this; rw [hw] at hxj; cases hxj
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
        rw [hr]; exact GMap.lookup_insert _ _ _⟩
  · exact cbr_disj_join C0 c _ w h.disj (fun k hk => hnot k (List.mem_append_left _ hk))
      (fun x hxw => by simp only [GMap.lookup_insert_eq_iff, Ne.symm hxw, ↓reduceIte])
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.bnd c' (List.mem_append_left _ hc) x st1 hx' hs1
    · simp at hc; subst hc
      simp only [GMap.lookup_insert_eq_iff] at hx'
      split at hx'
      · rename_i e; subst e; rw [hs] at hs1; cases hs1; exact ⟨hlb, hle⟩
      · exact h.bnd c hcl x st1 hx' hs1
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.lo c' (List.mem_append_left _ hc)
    · simp at hc; subst hc; exact h.lo c hcl
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.lb c' (List.mem_append_left _ hc) j y (by omega) hy
    · simp at hc; subst hc; exact h.lb c hcl j y (by omega) hy
  · rcases List.mem_append.1 hc with hc | hc
    · have := h.sz c' (List.mem_append_left _ hc); omega
    · simp at hc; subst hc
      simp only
      rw [GMap.map_size_insert_None _ _ _ hcw]; have := h.sz c hcl; omega

theorem CbrInv.final {W ST cr xs C} (h : CbrInv W ST cr xs xs.length C) (hx : CbrXs W ST cr xs) :
    CohortsOk W ST cr 1000 C := by
  refine ⟨fun c hc w r hw => (h.sub c hc w r hw).1, fun w r st hw hs hcr => ?_, h.disj,
    fun c hc w st hw hs => ?_, h.lo⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (hx.all w r st hw hs hcr)
    obtain ⟨c, hc, hcw⟩ := h.cov j w (List.getElem?_eq_some_iff.1 hj).1 hj
    exact ⟨c, hc, by rw [hcw, hw]⟩
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨-, hm⟩ := h.sub c hc w r hr
    rw [List.take_length] at hm
    obtain ⟨-, st', hs', hcr, -⟩ := hx.mem w hm
    rw [hs] at hs'; cases hs'
    exact ⟨hcr, h.bnd c hc w st hw hs⟩

/-- The keys taken so far at or past `cr`. -/
def cbrKept (ST : GMap Loc WatcherSt) (cr : w64) (l : List Loc) : List Loc :=
  l.filter fun w => decide (sint.Z cr ≤ mrOf ST w)

theorem cbr_swo (ST : GMap Loc WatcherSt) :
    slices.StrictWeakOrder (fun a b => decide (mrOf ST a < mrOf ST b) = true) where
  strict_weak_order_irrefl _ := by simp
  strict_weak_order_trans _ _ _ h1 h2 := by simp at h1 h2 ⊢; omega
  strict_weak_order_equiv :=
    ⟨fun _ => by simp, fun h => by simp at h ⊢; omega, fun h1 h2 => by simp at h1 h2 ⊢; omega⟩

end mvcc

/-- The group's struct, lent (as `watcherGroup.chooseAll`'s proof). -/
theorem mvcc.cbr_struct (wg : Loc) (W : GMap Loc mvcc.WatchRange) (ws : GoMap) :
    mvcc.ownWatcherGroupAt (GF := GF) wg W ws ⊢
      ∃ v : watcherGroup, wg ↦ v ∗ ⌜v.watchers' = ws⌝ ∗ (wg ↦ v -∗ mvcc.ownWatcherGroupAt wg W ws) := by
  iintro H
  unfold mvcc.ownWatcherGroupAt
  icases H with ⟨%km, %t, %KM, %L, H⟩
  iNamed H
  iexists _
  iframe Hwg
  isplitr
  · ipureintro; rfl
  iintro Hwg
  iexists km, t, KM, L
  simp only [named]
  iframe Hwg Hws Hfixed Hkm Hivt Hranges
  ipureintro; exact HL

/-- The members' fixed fields, out of the group. -/
theorem mvcc.cbr_fixed (wg : Loc) (W : GMap Loc mvcc.WatchRange) (ws : GoMap) :
    mvcc.ownWatcherGroupAt (GF := GF) wg W ws ⊢
      mvcc.ownWatcherGroupAt wg W ws ∗ [∗map] w ↦ r ∈ W, ∃ fcs, mvcc.watcherFixed w r fcs := by
  iintro H
  unfold mvcc.ownWatcherGroupAt
  icases H with ⟨%km, %t, %KM, %L, H⟩
  iNamed H
  isplitl [Hwg Hws Hkm Hivt Hranges]
  · iexists km, t, KM, L
    simp only [named]
    iframe Hwg Hws Hfixed Hkm Hivt Hranges
    ipureintro; exact HL
  · iexact Hfixed

set_option maxHeartbeats 1000000 in
theorem mvcc.cohortsByRevision.wp_proof
    (hNWG : mvcc.newWatcherGroup.spec (GF := GF) (hG := hG))
    (hAdd : mvcc.watcherGroup.add.spec (GF := GF) (hG := hG))
    (hSort : sort.Slice.spec (GF := GF) (hG := hG)) :
    mvcc.cohortsByRevision.spec (GF := GF) (hG := hG) := by
  have hAddG := mvcc.watcherGroup.add.spec_group hAdd
  intro g W ST cr
  wp_start as ⟨Hg, HST, %Hdom, %Hnn, %HszW⟩
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases (mvcc.ownWatcherGroup_at g W 1).1 $$ Hg with ⟨%ws, Hg⟩
  icases mvcc.cbr_fixed g W ws $$ Hg with ⟨Hg, #Hfx⟩
  icases mvcc.cbr_struct g W ws $$ Hg with ⟨%v, Hwg, %Hv, Hgb⟩
  wp_auto
  ihave Hg := Hgb $$ Hwg
  icases mvcc.ownWatcherGroupAt_set g W ws 1 $$ Hg with ⟨Hws, Hrest⟩
  iunfold mvcc.ownWatcherSet at Hws
  rw [Hv]
  wp_apply wp_map_len_lt $$ Hws as ⟨Hws, %Hsz⟩
  wp_apply (wp_slice_make3 (V := Loc) (W64 0) (W64 (GMap.size (domSet W)))
    ⟨by decide, by word⟩) as %sl0 ⟨Hsl0, Hcap0, -⟩
  (try wp_auto)
  ihave Hg := Hrest $$ [Hws]
  · iunfold mvcc.ownWatcherSet; iexact Hws
  icases mvcc.cbr_struct g W ws $$ Hg with ⟨%v', Hwg, %Hv', Hgb⟩
  wp_auto
  ihave Hg := Hgb $$ Hwg
  icases mvcc.ownWatcherGroupAt_set g W ws 1 $$ Hg with ⟨Hws, Hrest⟩
  iunfold mvcc.ownWatcherSet at Hws
  rw [Hv']
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range_gen (K := Loc) (V := Unit)
    (fun (keys : List Loc) (i : Nat) (m' : GMap Loc Unit) => iprop(
      ∃ (sl : GoSlice) (wv : Loc),
      "sorted" ∷ sorted_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* mvcc.cbrKept ST cr (keys.take i) ∗
      "Hcap" ∷ ownSliceCap Loc sl (DFrac.own 1) ∗
      "HST" ∷ ([∗map] w ↦ st ∈ ST, mvcc.watcherOwn w st) ∗
      "w" ∷ w_ptr ↦ wv ∗ "compactionRev" ∷ compactionRev_ptr ↦ cr ∗ "%Hm" ∷ ⌜m' = domSet W⌝))
    _ _ _ ws (domSet W) (DFrac.own 1)) $$ Hws
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  have hkW : ∀ w, w ∈ keys ↔ (W !! w).isSome := by
    intro w; rw [Hkset w, GMap.domSet, GMap.lookup_fmap]; cases W !! w <;> simp
  isplitl [sorted Hsl0 Hcap0 HST w compactionRev]
  · iexists sl0, _
    simp only [named]
    iframe
  isplitr
  · imodintro
    iintro %i %key %u %m' ⟨%Hkey, %Hu⟩ HP Hws
    iNamed HP
    subst Hm
    have hk : key ∈ keys := List.mem_of_getElem? Hkey
    obtain ⟨st, hst⟩ : ∃ st, ST !! key = some st :=
      Option.isSome_iff_exists.1 (Hdom key ((hkW key).1 hk))
    have hmr : mvcc.mrOf ST key = sint.Z st.minRev := by unfold mvcc.mrOf; rw [hst]
    have htk : keys.take (i + 1) = keys.take i ++ [key] := by
      rw [List.take_add_one, Hkey]; rfl
    icases (BigSepM.bigSepM_lookup_acc (by rw [gmap_get?_eq]; exact hst)).1 $$ HST with ⟨Hw, HSTb⟩
    iunfold mvcc.watcherOwn at Hw
    icases Hw with ⟨Hmin, Hvic, Hcomp, Hres, Hch⟩
    wp_auto
    by_cases hlt : sint.Z st.minRev < sint.Z cr
    · rw [_root_.decide_eq_true hlt]
      wp_auto
      ihave HST := HSTb $$ [Hmin Hvic Hcomp Hres Hch]
      · iunfold mvcc.watcherOwn; iframe
      unfold forMapPostcondition
      ileft
      isplitr
      · ipureintro; rfl
      iexists _
      iframe Hws
      iexists sl, key
      simp only [named]
      have hkept : mvcc.cbrKept ST cr (keys.take (i + 1)) = mvcc.cbrKept ST cr (keys.take i) := by
        rw [htk]; unfold mvcc.cbrKept; rw [List.filter_append]
        simp [hmr]; omega
      rw [hkept]
      iframe
    · rw [_root_.decide_eq_false hlt]
      wp_auto
      wp_apply wp_slice_literal (V := Loc) [key]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      (try wp_auto)
      wp_apply wp_slice_append sl _ _ [key] (DFrac.own 1) $$ [$Hsl $Hcap $Hasl]
        as %sl' ⟨Hsl, Hcap, -⟩
      (try wp_auto)
      ihave HST := HSTb $$ [Hmin Hvic Hcomp Hres Hch]
      · iunfold mvcc.watcherOwn; iframe
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists _
      iframe Hws
      iexists sl', key
      simp only [named]
      have hkept : mvcc.cbrKept ST cr (keys.take (i + 1)) =
          mvcc.cbrKept ST cr (keys.take i) ++ [key] := by
        rw [htk]; unfold mvcc.cbrKept; rw [List.filter_append]
        simp [hmr]; omega
      rw [hkept]
      iframe
  isplitr
  · imodintro
    iintro %i %key %m' ⟨%Hkey, %Hnone⟩ HP
    iNamed HP
    exfalso
    subst Hm
    have hk : key ∈ keys := List.mem_of_getElem? Hkey
    have := (Hkset key).1 hk
    rw [Hnone] at this; cases this
  iintro %m' HP Hws
  iNamed HP
  subst Hm
  rw [List.take_length]
  ihave Hg := Hrest $$ [Hws]
  · iunfold mvcc.ownWatcherSet; iexact Hws
  ihave Hg := (mvcc.ownWatcherGroup_at g W 1).2 $$ [Hg]
  · iexists ws; iexact Hg
  have hxl : (mvcc.cbrKept ST cr keys).length ≤ 2 ^ 62 := by
    have h1 : (mvcc.cbrKept ST cr keys).length ≤ keys.length := List.length_filter_le _ _
    have h2 : GMap.size (domSet W) = GMap.size W := by
      rw [GMap.domSet]; exact GMap.map_size_fmap _ _
    omega
  -- the kept keys: of `W`, at or past `cr`
  have hkept : ∀ w ∈ mvcc.cbrKept ST cr keys, (W !! w).isSome ∧ ∃ st, ST !! w = some st ∧
      sint.Z cr ≤ sint.Z st.minRev ∧ 0 ≤ sint.Z st.minRev := by
    intro w hw
    unfold mvcc.cbrKept at hw
    obtain ⟨hk, hd⟩ := List.mem_filter.1 hw
    have hW := (hkW w).1 hk
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (Hdom w hW)
    refine ⟨hW, st, hst, ?_, Hnn w st hW hst⟩
    simp only [decide_eq_true_eq] at hd; unfold mvcc.mrOf at hd; rw [hst] at hd; exact hd
  wp_auto
  wp_apply (hSort sl (mvcc.cbrKept ST cr keys) _ iprop(sorted_ptr ↦ sl ∗
      [∗map] w ↦ st ∈ ST, mvcc.watcherOwn w st)
      (fun a b => decide (mvcc.mrOf ST a < mvcc.mrOf ST b)) (mvcc.cbr_swo ST))
    $$ [Hsl sorted HST] as %xs ⟨Hsl, ⟨sorted, HST⟩, %Hsorted⟩
  · iframe Hsl sorted HST
    isplitr
    · ipureintro; exact hxl
    imodintro
    iintro %ys %i %j %a %b %Φ' ⟨%Hperm, %Hi0, %Hj0, %Ha, %Hb⟩ Hys ⟨sorted, HST⟩ HΦ'
    ihave %Hysl := ownSlice_len _ _ _ $$ Hys
    have hia : sint.Z i < sint.Z sl.len := by
      have := (List.getElem?_eq_some_iff.1 Ha).1; rw [Hysl.1] at this; word
    have hjb : sint.Z j < sint.Z sl.len := by
      have := (List.getElem?_eq_some_iff.1 Hb).1; rw [Hysl.1] at this; word
    obtain ⟨-, sta, hsta, -, -⟩ := hkept a (Hperm.mem_iff.2 (List.mem_of_getElem? Ha))
    obtain ⟨-, stb, hstb, -, -⟩ := hkept b (Hperm.mem_iff.2 (List.mem_of_getElem? Hb))
    wp_auto
    have Hbi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi0, hia⟩
    simp only [Hbi, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z i) ys (DFrac.own 1) a Hi0 $$ [Hys] as Hys
    · iframe; ipureintro; exact Ha
    icases (BigSepM.bigSepM_lookup_acc (by rw [gmap_get?_eq]; exact hsta)).1 $$ HST with ⟨Hwa, HSTb⟩
    iunfold mvcc.watcherOwn at Hwa
    icases Hwa with ⟨Hmina, Hrest⟩
    wp_auto
    ihave HST := HSTb $$ [Hmina Hrest]
    · iunfold mvcc.watcherOwn; iframe
    have Hbj : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj0, hjb⟩
    simp only [Hbj, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z j) ys (DFrac.own 1) b Hj0 $$ [Hys] as Hys
    · iframe; ipureintro; exact Hb
    icases (BigSepM.bigSepM_lookup_acc (by rw [gmap_get?_eq]; exact hstb)).1 $$ HST with ⟨Hwb, HSTb⟩
    iunfold mvcc.watcherOwn at Hwb
    icases Hwb with ⟨Hminb, Hrest⟩
    wp_auto
    ihave HST := HSTb $$ [Hminb Hrest]
    · iunfold mvcc.watcherOwn; iframe
    have e : decide (mvcc.mrOf ST a < mvcc.mrOf ST b) = decide (sint.Z sta.minRev < sint.Z stb.minRev) := by
      unfold mvcc.mrOf; rw [hsta, hstb]
    rw [e]
    iapply HΦ' $$ Hys
    iframe
  -- the sorted members
  obtain ⟨Hperm, Hsrt⟩ := Hsorted
  have hX : mvcc.CbrXs W ST cr xs := by
    refine ⟨Hperm.nodup_iff.1 (List.Nodup.sublist List.filter_sublist Hknodup), fun w hw => hkept w (Hperm.mem_iff.2 hw),
      fun w r st hw hs hcr => Hperm.mem_iff.1 ?_, fun i j a b ha hb hij => ?_⟩
    · unfold mvcc.cbrKept
      refine List.mem_filter.2 ⟨(hkW w).2 (by rw [hw]; rfl), ?_⟩
      simp only [decide_eq_true_eq]; unfold mvcc.mrOf; rw [hs]; exact hcr
    · have := Hsrt i j a b ha hb hij
      simp only [decide_eq_false_iff_not] at this; omega
  have hxsl : xs.length ≤ 2 ^ 62 := Hperm.length_eq ▸ hxl
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HmaxW, -⟩
  ihave IH : iprop(∃ (n : w64) (cs : GoSlice) (C : List mvcc.Cohort) (wv : Loc),
      "i" ∷ i_ptr ↦ n ∗ "cohorts" ∷ cohorts_ptr ↦ cs ∗
      "Hcs" ∷ cs ↦* (C.map fun c => revCohort.mk c.1 c.2.1) ∗
      "Hccap" ∷ ownSliceCap revCohort cs (DFrac.own 1) ∗
      "Hgs" ∷ ([∗list] c ∈ C, mvcc.ownWatcherGroup c.2.1 c.2.2) ∗
      "w" ∷ w_ptr ↦ wv ∗ "Hsl" ∷ sl ↦* xs ∗
      "HST" ∷ ([∗map] w ↦ st ∈ ST, mvcc.watcherOwn w st) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ xs.length ∧ mvcc.CbrInv W ST cr xs (sint.nat n) C⌝)
    $$ [i cohorts w Hsl HST]
  · iexists W64 0, slice.nil, [], _
    simp only [named, List.map_nil]
    iframe
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    isplitl []
    · iapply BigSepL.bigSepL_nil_intro; iempintro
    ipureintro; exact ⟨by decide, by simp, mvcc.CbrInv.init W ST cr xs⟩
  wp_for IH
  wp_if_destruct
  · ihave %Hxl := ownSlice_len _ _ _ $$ Hsl
    have Hif' : sint.Z n < sint.Z sl.len := by simpa using Hif
    have Hlt : sint.nat n < xs.length := by rw [Hxl.1]; word
    obtain ⟨w0, Hw0⟩ : ∃ w0, xs[sint.nat n]? = some w0 := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, Hif'⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) xs (DFrac.own 1) w0 Hn.1 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact Hw0
    obtain ⟨hW0, st0, hst0, hcr0, h00⟩ := hX.mem w0 (List.mem_of_getElem? Hw0)
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hW0
    ihave %Hcsl := ownSlice_len _ _ _ $$ Hcs
    simp only [List.length_map] at Hcsl
    have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    icases (BigSepM.bigSepM_lookup_acc (m := W) (by rw [gmap_get?_eq]; exact hr0)).1 $$ Hfx
      with ⟨⟨%fcs0, #Hf0⟩, -⟩
    have hszC : ∀ c ∈ C, GMap.size c.2.2 + 1 < 2 ^ 63 := by
      intro c hc; have := Hn.2.2.sz c hc; have := Hn.2.1; omega
    (try wp_auto)
    wp_if_destruct
    · -- a cohort to join, maybe
      obtain ⟨C0, c, rfl⟩ : ∃ C0 c, C = C0 ++ [c] := by
        rcases List.eq_nil_or_concat C with h | ⟨C0, c, h⟩
        · exfalso; rw [h] at Hcsl; simp at Hcsl; word
        · exact ⟨C0, c, by rw [h, List.concat_eq_append]⟩
      try simp only [List.length_append, List.length_singleton] at Hcsl
      have hidx : sint.Z (cs.len - W64 1) = (C0.length : Int) := by word
      have hlast : (List.map (fun c => revCohort.mk c.1 c.2.1) (C0 ++ [c]))[(C0.length : Int).toNat]? =
          some (revCohort.mk c.1 c.2.1) := by simp
      have Hbl : 0 ≤ sint.Z (cs.len - W64 1) ∧ sint.Z (cs.len - W64 1) < sint.Z cs.len := by
        constructor <;> word
      icases ownSlice_elem_acc (sint.Z (cs.len - W64 1)) (revCohort.mk c.1 c.2.1) cs (DFrac.own 1) _
        (by word) (by rw [hidx]; exact hlast) $$ Hcs with ⟨Hel, Hcsb⟩
      icases (BigSepM.bigSepM_lookup_acc (by rw [gmap_get?_eq]; exact hst0)).1 $$ HST with ⟨Hw, HSTb⟩
      iunfold mvcc.watcherOwn at Hw
      icases Hw with ⟨Hmin, Hwr⟩
      wp_auto
      (try simp only [Hbl, _root_.and_self, ↓reduceIte])
      (try wp_auto)
      have hlb : sint.Z c.1 ≤ sint.Z st0.minRev := by
        have := Hn.2.2.lb c (List.mem_append_right _ (List.mem_singleton_self _)) _ w0
          (Nat.le_refl _) Hw0
        unfold mvcc.mrOf at this; rw [hst0] at this; exact this
      have hc0 := (Hn.2.2.lo c (List.mem_append_right _ (List.mem_singleton_self _))).1
      have hsub : sint.Z (st0.minRev - c.1) = sint.Z st0.minRev - sint.Z c.1 := by word
      by_cases hj : sint.Z st0.minRev - sint.Z c.1 ≤ 1000
      · rw [_root_.decide_eq_true (show sint.Z (st0.minRev - c.1) ≤ sint.Z (W64 1000) by
          rw [hsub]; exact hj)]
        wp_auto
        (try simp only [Hbl, _root_.and_self, ↓reduceIte])
        (try wp_auto)
        ihave Hcs := Hcsb $$ Hel
        rw [list_set_lookup_self _ _ _ (by rw [hidx]; exact hlast)]
        ihave HST := HSTb $$ [Hmin Hwr]
        · iunfold mvcc.watcherOwn; iframe
        icases (BigSepL.bigSepL_snoc (PROP := IProp GF)).1 $$ Hgs with ⟨Hgs, Hgc⟩
        have hcw : c.2.2 !! w0 = none :=
          mvcc.cbr_notin Hn.2.2 hX Hw0 c (List.mem_append_right _ (List.mem_singleton_self _))
        wp_apply (hAddG c.2.1 c.2.2 w0 r0 fcs0) $$ [$Hgc $Hf0] as Hgc
        · ipureintro
          exact ⟨hcw, hszC c (List.mem_append_right _ (List.mem_singleton_self _))⟩
        (try wp_auto)
        wp_for_post
        iframe HΦ «$res0» Hcap Hg
        have hmapeq : List.map (fun c => revCohort.mk c.1 c.2.1)
            (C0 ++ [(c.1, c.2.1, <[w0 := r0]> c.2.2)]) =
            List.map (fun c => revCohort.mk c.1 c.2.1) (C0 ++ [c]) := by simp
        iexists n + W64 1, cs, C0 ++ [(c.1, c.2.1, <[w0 := r0]> c.2.2)], w0
        simp only [named]
        rw [hmapeq]
        iframe i cohorts Hcs Hccap w Hsl HST
        isplitl [Hgs Hgc]
        · iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
          iframe Hgs Hgc
        ipureintro
        refine ⟨by word, by omega, ?_⟩
        rw [hn1]
        exact Hn.2.2.join hX Hw0 hr0 hst0 (by omega)
      · rw [_root_.decide_eq_false (show ¬ sint.Z (st0.minRev - c.1) ≤ sint.Z (W64 1000) by
          rw [hsub]; exact hj)]
        wp_auto
        (try simp only [Hbl, _root_.and_self, ↓reduceIte])
        (try wp_auto)
        ihave Hcs := Hcsb $$ Hel
        rw [list_set_lookup_self _ _ _ (by rw [hidx]; exact hlast)]
        ihave HST := HSTb $$ [Hmin Hwr]
        · iunfold mvcc.watcherOwn; iframe
        wp_apply hNWG as %gv Hgv
        (try wp_auto)
        ihave Hgn := Hgv $$ %g_ptr g
        wp_apply (hAddG g_ptr ∅ w0 r0 fcs0) $$ [$Hgn $Hf0] as Hgn
        · ipureintro; exact ⟨GMap.lookup_empty _, by rw [GMap.map_size_empty]; decide⟩
        (try wp_auto)
        icases (BigSepM.bigSepM_lookup_acc (by rw [gmap_get?_eq]; exact hst0)).1 $$ HST with ⟨Hw, HSTb⟩
        iunfold mvcc.watcherOwn at Hw
        icases Hw with ⟨Hmin, Hwr⟩
        wp_auto
        ihave HST := HSTb $$ [Hmin Hwr]
        · iunfold mvcc.watcherOwn; iframe
        wp_apply wp_slice_literal (V := revCohort) [revCohort.mk st0.minRev g_ptr]
        isplitr
        · ipureintro; rfl
        iintro %asl ⟨Hasl, -⟩
        (try wp_auto)
        wp_apply wp_slice_append cs _ _ [revCohort.mk st0.minRev g_ptr] (DFrac.own 1)
          $$ [$Hcs $Hccap $Hasl] as %cs' ⟨Hcs, Hccap, -⟩
        (try wp_auto)
        wp_for_post
        iframe HΦ «$res0» Hcap Hg
        have hmapeq : List.map (fun c => revCohort.mk c.1 c.2.1)
            ((C0 ++ [c]) ++ [(st0.minRev, g_ptr, <[w0 := r0]> (∅ : GMap Loc mvcc.WatchRange))]) =
            List.map (fun c => revCohort.mk c.1 c.2.1) (C0 ++ [c]) ++ [revCohort.mk st0.minRev g_ptr] := by simp
        iexists n + W64 1, cs', (C0 ++ [c]) ++ [(st0.minRev, g_ptr, <[w0 := r0]> (∅ : GMap Loc mvcc.WatchRange))], w0
        simp only [named]
        rw [hmapeq]
        iframe i cohorts Hcs Hccap w Hsl HST
        isplitl [Hgs Hgn]
        · iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
          iframe Hgs Hgn
        ipureintro
        refine ⟨by word, by omega, ?_⟩
        rw [hn1]
        exact Hn.2.2.new hX Hw0 hr0 hst0 g_ptr
    · -- no cohort yet
      have hC : C = [] := by
        have : C.length = 0 := by
          have h0 : ¬ sint.Z (W64 0) < sint.Z cs.len := by simpa using Hif
          have := Hcsl; word
        exact List.length_eq_zero_iff.1 this
      subst hC
      wp_apply hNWG as %gv Hgv
      (try wp_auto)
      ihave Hgn := Hgv $$ %g_ptr g
      wp_apply (hAddG g_ptr ∅ w0 r0 fcs0) $$ [$Hgn $Hf0] as Hgn
      · ipureintro; exact ⟨GMap.lookup_empty _, by rw [GMap.map_size_empty]; decide⟩
      (try wp_auto)
      icases (BigSepM.bigSepM_lookup_acc (by rw [gmap_get?_eq]; exact hst0)).1 $$ HST with ⟨Hw, HSTb⟩
      iunfold mvcc.watcherOwn at Hw
      icases Hw with ⟨Hmin, Hwr⟩
      wp_auto
      ihave HST := HSTb $$ [Hmin Hwr]
      · iunfold mvcc.watcherOwn; iframe
      wp_apply wp_slice_literal (V := revCohort) [revCohort.mk st0.minRev g_ptr]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      (try wp_auto)
      wp_apply wp_slice_append cs _ _ [revCohort.mk st0.minRev g_ptr] (DFrac.own 1)
        $$ [$Hcs $Hccap $Hasl] as %cs' ⟨Hcs, Hccap, -⟩
      (try wp_auto)
      wp_for_post
      iframe HΦ «$res0» Hcap Hg
      have hmapeq : List.map (fun c => revCohort.mk c.1 c.2.1)
          (([] : List mvcc.Cohort) ++ [(st0.minRev, g_ptr, <[w0 := r0]> (∅ : GMap Loc mvcc.WatchRange))]) =
          List.map (fun c => revCohort.mk c.1 c.2.1) ([] : List mvcc.Cohort) ++ [revCohort.mk st0.minRev g_ptr] := by simp
      iexists n + W64 1, cs', ([] : List mvcc.Cohort) ++ [(st0.minRev, g_ptr, <[w0 := r0]> (∅ : GMap Loc mvcc.WatchRange))], w0
      simp only [named]
      rw [hmapeq]
      iframe i cohorts Hcs Hccap w Hsl HST
      isplitl [Hgs Hgn]
      · iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
        iframe Hgs Hgn
      ipureintro
      refine ⟨by word, by omega, ?_⟩
      rw [hn1]
      exact Hn.2.2.new hX Hw0 hr0 hst0 g_ptr
  · ihave %Hxl := ownSlice_len _ _ _ $$ Hsl
    have hnl : sint.nat n = xs.length := by have := Hn.2.1; rw [Hxl.1] at this ⊢; word
    have hfin := Hn.2.2
    rw [hnl] at hfin
    iapply HΦ
    iframe Hg HST
    iexists C
    iframe Hcs Hgs
    ipureintro; exact hfin.final hX

end proof

end EtcdGrove
end Perennial

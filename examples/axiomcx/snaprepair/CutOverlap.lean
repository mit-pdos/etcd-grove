/-
**Overlapping calls on one name: the consistent-cut theorem from a weaker discipline** (2026-12-28; an experiment, imported
by nothing). Pure.

The shared mode asks that an entry writing a slot began after every earlier entry writing it took effect (`PerSlotSeq`,
a claim's `h.next ≤ s0`). A `link` that began before a rename away from its name, and took effect after it, breaks this.
The theorem needs the order only for a slot whose content the operation READS, and only a rename reads one: its source
(`SourceSeq`). `closed_cut` below has the conclusions of `Fs.closed_cut` unchanged.

* `link_overlaps_rename`: the overlapping log has `SourceSeq` and not `PerSlotSeq`.
* `sourceSeq_snoc_blind`: a create or a removal may be logged whatever overlapped it.
* `source_needed`: for a rename's source the order cannot be dropped: `slotAfter` is then wrong.

The proofs that used `PerSlotSeq` are copied from `TreeCutProof.lean` with the hypothesis replaced.
A `link(2)` is written `create` here (a name written blindly, a file no earlier tree names): the semantics has no operation
that gives a file a second name, and `TreeWf` says that each file has one.
-/
module

public import GooseLang.Ext.Fs.TreeCutProof

@[expose] public section

noncomputable section

namespace Perennial
namespace Fs
namespace Overlap

open Classical

/-- The slots whose content decides what an operation writes: a rename's source. -/
def reads : MetaOp → List Slot
  | .rename j b _ _ _ _ => [(j, b)]
  | _ => []

/-- An entry reading a slot began after every earlier entry writing it took effect. -/
def SourceSeq (log : List LogEntry) : Prop :=
  ∀ x y (ex ey : LogEntry), y < x → log[x]? = some ex → log[y]? = some ey →
    (∃ sl ∈ reads ex.op, sl ∈ ey.op.slots) → y < ex.start

theorem reads_slots {o : MetaOp} {sl : Slot} (h : sl ∈ reads o) : sl ∈ o.slots := by
  cases o <;> simp_all [reads, MetaOp.slots]

theorem sourceSeq_of_perSlot {log : List LogEntry} (h : PerSlotSeq log) : SourceSeq log :=
  fun x y ex ey hyx hx hy ⟨sl, h1, h2⟩ => h x y ex ey hyx hx hy ⟨sl, reads_slots h1, h2⟩

/-- Logging an operation keeps `SourceSeq` if what it reads was last written before its call began. -/
theorem sourceSeq_snoc {log : List LogEntry} (h : SourceSeq log) (o : MetaOp) (s : Nat)
    (hr : ∀ y (ey : LogEntry), log[y]? = some ey → (∃ sl ∈ reads o, sl ∈ ey.op.slots) → y < s) :
    SourceSeq (log ++ [⟨o, s⟩]) := by
  intro x y ex ey hyx hx hy hsl
  have hxl : x < (log ++ [(⟨o, s⟩ : LogEntry)]).length := (List.getElem?_eq_some_iff.1 hx).1
  simp only [List.length_append, List.length_singleton] at hxl
  rw [List.getElem?_append_left (by omega)] at hy
  rcases Nat.lt_or_ge x log.length with h1 | h1
  · rw [List.getElem?_append_left h1] at hx
    exact h x y ex ey hyx hx hy hsl
  · have hxe : x = log.length := by omega
    subst hxe
    simp at hx
    subst hx
    exact hr y ey hy hsl

/-- **A create or a removal needs nothing**: whatever overlapped its call. -/
theorem sourceSeq_snoc_blind {log : List LogEntry} (h : SourceSeq log) (o : MetaOp) (s : Nat) (ho : reads o = []) :
    SourceSeq (log ++ [⟨o, s⟩]) :=
  sourceSeq_snoc h o s (fun y ey _ ⟨sl, h1, _⟩ => by rw [ho] at h1; cases h1)

/-- What an operation writes depends only on what it reads, a rename's source being there. -/
theorem apply_agree_reads (o : MetaOp) (m1 m2 : Tree)
    (hs : ∀ sl ∈ reads o, m1.entry sl.1 sl.2 = m2.entry sl.1 sl.2)
    (hsrc : ∀ sl ∈ reads o, m2.entry sl.1 sl.2 ≠ none) (j : Ino) (b : GoString)
    (hw : o.Writes j b) : (o.apply m1).entry j b = (o.apply m2).entry j b := by
  cases o with
  | create j0 b0 i =>
    have h : (j, b) = (j0, b0) := by
      rcases hw with h | ⟨_, _, h⟩
      · simpa [MetaOp.slots] using h
      · cases h
    cases h; rw [entry_create, entry_create]; simp
  | mkdir j0 b0 J =>
    rw [entry_mkdir, entry_mkdir]
    rcases hw with h | ⟨_, _, h⟩
    · have h : (j, b) = (j0, b0) := by simpa [MetaOp.slots] using h
      cases h; simp
    · cases h; simp
  | remove j0 b0 n =>
    have h : (j, b) = (j0, b0) := by
      rcases hw with h | ⟨_, _, h⟩
      · simpa [MetaOp.slots] using h
      · cases h
    cases h; rw [entry_remove, entry_remove]; simp
  | rename j0 b0 j1 b1 n old =>
    have hw' : (j, b) = (j0, b0) ∨ (j, b) = (j1, b1) := by
      rcases hw with h | ⟨_, _, h⟩
      · simpa [MetaOp.slots] using h
      · cases h
    have h0 := hs (j0, b0) (by simp [reads])
    have h1 := hsrc (j0, b0) (by simp [reads])
    simp only at h0 h1
    rw [entry_rename, entry_rename, h0]
    cases hm : m2.entry j0 b0 with
    | none => exact absurd hm h1
    | some n' =>
      simp only
      split
      · rfl
      · rename_i q
        rcases hw' with h | h
        · cases h; simp
        · cases h; exact absurd ⟨rfl, rfl⟩ q

theorem mem_apply_congr_reads (o : MetaOp) (m1 m2 : Tree) (x : Ino) (hk : x ∈ m1 ↔ x ∈ m2)
    (hs : ∀ sl ∈ reads o, m1.entry sl.1 sl.2 = m2.entry sl.1 sl.2) :
    x ∈ o.apply m1 ↔ x ∈ o.apply m2 := by
  cases o with
  | rename j b j' b' n old =>
    have h0 := hs (j, b) (by simp [reads])
    simp only at h0
    simp only [MetaOp.apply]
    rw [h0]
    split
    · simp only [mem_upd, hk]
    · exact hk
  | create j b i => simp only [MetaOp.apply, mem_upd, hk]
  | mkdir j b J =>
    simp only [MetaOp.apply]
    by_cases hx : J = x
    · subst hx; rw [GMap.mem_iff, GMap.mem_iff]; simp
    · rw [GMap.mem_iff, GMap.mem_iff, GMap.lookup_insert_ne _ _ hx, GMap.lookup_insert_ne _ _ hx,
        ← GMap.mem_iff, ← GMap.mem_iff]
      simp only [mem_upd, hk]
  | remove j b n => simp only [MetaOp.apply, mem_upd, hk]

section cut
variable {T0 : Tree} {log : List LogEntry} {S : Nat → Prop} {s0 : Nat} {ρ : Ino → GoString}
  {R : List (GoString × Ino)}

/-- An earlier writer of a slot a kept entry writes is kept, if the entry reads the slot, is a directory operation, or is of
the legacy prefix. -/
theorem kept_writer (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0)
    (hc : Closed log S) {x y : Nat}
    {ex ey : LogEntry} (hx : log[x]? = some ex) (hy : log[y]? = some ey) (hSx : S x) (hyx : y < x)
    {sl : Slot} (hsl : sl ∈ ex.op.slots) (hr : sl ∈ reads ex.op ∨ ex.op.IsDirOp ∨ x < s0)
    (hw : ey.op.Writes sl.1 sl.2) : S y := by
  refine hc x y hSx ⟨hyx, ex, hx, ?_⟩
  rcases Nat.lt_or_ge y s0 with hys | hys
  · exact legacy_before hdx hy hys hyx hx
  · have htag : tagOf ρ ex = tagOf ρ ey := by
      rw [writer_tag hρ (by omega) hx (j := sl.1) (b := sl.2) (.inl hsl),
        writer_tag hρ hys hy (j := sl.1) (b := sl.2) hw]
    rcases hw with h | ⟨j0, b0, h⟩
    · rcases hr with hr | hr | hr
      · exact hps x y ex ey hyx hx hy ⟨sl, hr, h⟩
      · exact Nat.lt_of_not_le fun hle => ((hdx x ex hx).2 hr).1 y ey hle hyx hy htag.symm
      · omega
    · exact dirOp_before hdx hy (by rw [h]; trivial) hyx hx htag

/-- What a kept entry writes is, in the replay, what it wrote in the run; the slots it reads agree. -/
theorem kept_reads (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0) (hc : Closed log S) {x : Nat}
    {ex : LogEntry} (hx : log[x]? = some ex) (hSx : S x)
    (hA : ∀ j b, (replay (keptUpTo log S x) T0).entry j b = slotV T0 log S x j b)
    (sl : Slot) (hsl : sl ∈ ex.op.slots) (hr : sl ∈ reads ex.op ∨ ex.op.IsDirOp ∨ x < s0) :
    (replay (keptUpTo log S x) T0).entry sl.1 sl.2 = (prefTree T0 log x).entry sl.1 sl.2 := by
  have hxL : x < log.length := (List.getElem?_eq_some_iff.1 hx).1
  rw [hA]
  unfold slotV
  have hsp := lastW_spec log S sl.1 sl.2 x
  have hno : ∀ u, (∀ y, u ≤ y → y < x → ¬ KW log S y sl.1 sl.2) →
      ∀ y (e : LogEntry), u ≤ y → y < x → log[y]? = some e → ¬ e.op.Writes sl.1 sl.2 :=
    fun u hk y e h1 h2 he hw => hk y h1 h2 ⟨kept_writer hρ hps hdx hc hx he hSx h2 hsl hr hw, e, he, hw⟩
  revert hsp
  cases lastW log S x sl.1 sl.2 with
  | some w =>
    rintro ⟨hw1, -, hw3⟩
    exact (prefTree_frame T0 log x (by omega) (by omega)
      (hno (w + 1) (fun y h1 h2 => hw3 y (by omega) h2))).symm
  | none =>
    intro hk
    rw [← prefTree_zero T0 log]
    exact (prefTree_frame T0 log x (Nat.zero_le _) (by omega)
      (hno 0 (fun y _ h2 => hk y h2))).symm

theorem kept_apply (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0)
    (hv : LogValid T0 log s0) (hc : Closed log S) {x : Nat} {ex : LogEntry} (hx : log[x]? = some ex) (hSx : S x)
    (hA : ∀ j b, (replay (keptUpTo log S x) T0).entry j b = slotV T0 log S x j b)
    (j : Ino) (b : GoString) (hw : ex.op.Writes j b) :
    (ex.op.apply (replay (keptUpTo log S x) T0)).entry j b = (ex.op.apply (prefTree T0 log x)).entry j b := by
  by_cases hd : ex.op.IsDirOp ∨ x < s0
  · exact apply_agree _ _ _ (fun sl hsl => kept_reads hρ hps hdx hc hx hSx hA sl hsl (.inr hd)) j b hw
  · refine apply_agree_reads _ _ _ (fun sl hsl => kept_reads hρ hps hdx hc hx hSx hA sl (reads_slots hsl) (.inl hsl))
      (fun sl hsl => ?_) j b hw
    have hok := (hv x ex hx hd).1
    revert hok hsl
    cases ex.op with
    | rename j0 b0 j1 b1 n old =>
      intro hsl hok
      simp only [reads, List.mem_singleton] at hsl; subst hsl
      obtain ⟨-, -, hn, -⟩ := hok
      show (prefTree T0 log x).entry j0 b0 ≠ none
      rw [hn]; simp
    | _ => intro hsl; simp [reads] at hsl

theorem kept_entry (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0) (hv : LogValid T0 log s0)
    (hc : Closed log S) :
    ∀ t, t ≤ log.length → ∀ j b,
      (replay (keptUpTo log S t) T0).entry j b = slotV T0 log S t j b
  | 0, _, j, b => by simp [keptUpTo, replay, slotV, lastW]
  | t + 1, ht, j, b => by
    have ih := kept_entry hρ hps hdx hv hc t (by omega)
    obtain ⟨e, he⟩ : ∃ e, log[t]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [kept_succ T0 log S he]
    unfold slotV
    rw [lastW_succ]
    by_cases hS : S t
    · rw [if_pos hS]
      by_cases hw : e.op.Writes j b
      · rw [if_pos ⟨hS, e, he, hw⟩]
        show _ = (prefTree T0 log (t + 1)).entry j b
        rw [prefTree_succ T0 log he]
        exact kept_apply hρ hps hdx hv hc he hS ih j b hw
      · rw [if_neg (fun ⟨_, e', he', hw'⟩ => by rw [he] at he'; cases he'; exact hw hw'),
          apply_other _ _ _ _ hw, ih]; rfl
    · rw [if_neg hS, if_neg (fun h => hS h.1), ih]; rfl

theorem kept_slot_le (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0) (hv : LogValid T0 log s0) (hc : Closed log S) {t : Nat}
    (ht : t ≤ log.length) (j : Ino) (b : GoString) :
    ∃ g, g ≤ t ∧ (replay (keptUpTo log S t) T0).entry j b = (prefTree T0 log g).entry j b := by
  rw [kept_entry hρ hps hdx hv hc t ht]
  unfold slotV
  have hsp := lastW_spec log S j b t
  revert hsp
  cases lastW log S t j b with
  | some w => rintro ⟨hw1, -, -⟩; exact ⟨w + 1, by omega, rfl⟩
  | none => intro _; exact ⟨0, Nat.zero_le _, by rw [prefTree_zero]⟩

theorem kept_slot_r (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0) (hv : LogValid T0 log s0)
    (hc : Closed log S) {r : GoString} {a : Nat} (haL : a ≤ log.length) (has : s0 ≤ a)
    (ha : ∀ y (ey : LogEntry), y < a → log[y]? = some ey → (y < s0 ∨ tagOf ρ ey = r) → S y)
    (hb : ∀ z x (ez ex : LogEntry), a ≤ z → z ≤ x → S x → log[z]? = some ez → log[x]? = some ex →
      tagOf ρ ex = r → s0 ≤ z ∧ (tagOf ρ ez = r → ¬ ez.op.IsDirOp))
    (j : Ino) (b : GoString) (hj : ρ j = r) :
    ∃ g, a ≤ g ∧ g ≤ log.length ∧
      (∀ z (ez : LogEntry), a ≤ z → z < g → log[z]? = some ez →
        s0 ≤ z ∧ (tagOf ρ ez = r → ¬ ez.op.IsDirOp)) ∧
      (replay (keptUpTo log S log.length) T0).entry j b = (prefTree T0 log g).entry j b := by
  rw [kept_entry hρ hps hdx hv hc log.length (Nat.le_refl _)]
  unfold slotV
  have hsp := lastW_spec log S j b log.length
  have hkw : ∀ y (e : LogEntry), y < a → log[y]? = some e → e.op.Writes j b → KW log S y j b := by
    intro y e hy he hw
    refine ⟨ha y e hy he ?_, e, he, hw⟩
    rcases Nat.lt_or_ge y s0 with h | h
    · exact .inl h
    · exact .inr ((writer_tag hρ h he hw).trans hj)
  have hfr : ∀ u, u ≤ a → (∀ y, u ≤ y → y < log.length → ¬ KW log S y j b) →
      (prefTree T0 log a).entry j b = (prefTree T0 log u).entry j b := fun u hu hk =>
    prefTree_frame T0 log a hu haL (fun y e h1 h2 he hw => hk y h1 (by omega) (hkw y e h2 he hw))
  revert hsp
  cases lastW log S log.length j b with
  | some w =>
    rintro ⟨hw1, hw2, hw3⟩
    rcases Nat.lt_or_ge w a with h | h
    · refine ⟨a, Nat.le_refl _, haL, fun z ez h1 h2 => absurd h2 (by omega), ?_⟩
      exact (hfr (w + 1) (by omega) (fun y h1 h2 => hw3 y (by omega) h2)).symm
    · obtain ⟨hSw, ew, hew, hww⟩ := hw2
      have htw : tagOf ρ ew = r := (writer_tag hρ (by omega) hew hww).trans hj
      exact ⟨w + 1, by omega, by omega,
        fun z ez h1 h2 hz => hb z w ez ew h1 (by omega) hSw hz hew htw, rfl⟩
  | none =>
    intro hk
    refine ⟨a, Nat.le_refl _, haL, fun z ez h1 h2 => absurd h2 (by omega), ?_⟩
    rw [hfr 0 (Nat.zero_le _) (fun y _ h2 => hk y h2), prefTree_zero]

theorem kept_keys_below (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0) (hv : LogValid T0 log s0)
    (hc : Closed log S) {r : GoString} {a : Nat} (haL : a ≤ log.length)
    (hlegacy : ∀ y, y < s0 → S y)
    (ha : ∀ y (ey : LogEntry), y < a → log[y]? = some ey → (y < s0 ∨ tagOf ρ ey = r) → S y) :
    ∀ t, s0 ≤ t → t ≤ a → ∀ x, ρ x = r →
      (x ∈ replay (keptUpTo log S t) T0 ↔ x ∈ prefTree T0 log t)
  | 0, hst, _, x, _ => by rw [kept_prefix hlegacy 0 (by omega) (by omega)]
  | t + 1, hst, hta, x, hx => by
    rcases Nat.lt_or_ge t s0 with h | h
    · rw [kept_prefix hlegacy (t + 1) (by omega) (by omega)]
    obtain ⟨e, he⟩ : ∃ e, log[t]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ih := kept_keys_below hρ hps hdx hv hc haL hlegacy ha t h (by omega) x hx
    rw [kept_succ T0 log S he, prefTree_succ T0 log he]
    by_cases ht : tagOf ρ e = r
    · have hSt := ha t e (by omega) he (.inr ht)
      rw [if_pos hSt]
      have hA := kept_entry hρ hps hdx hv hc (T0 := T0) t (by omega)
      exact mem_apply_congr_reads _ _ _ x ih
        (fun sl hsl => kept_reads hρ hps hdx hc he hSt hA sl (reads_slots hsl) (.inl hsl))
    · have hnw : ∀ b, ¬ e.op.Writes x b := fun b hw => ht ((writer_tag hρ h he hw).trans hx)
      rw [mem_apply_other _ _ _ hnw]
      by_cases hS : S t
      · rw [if_pos hS, mem_apply_other _ _ _ hnw]; exact ih
      · rw [if_neg hS]; exact ih

theorem kept_keys_r (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0)
    (hv : LogValid T0 log s0) (hc : Closed log S) {r : GoString} {a : Nat} (haL : a ≤ log.length)
    (has : s0 ≤ a) (hlegacy : ∀ y, y < s0 → S y)
    (ha : ∀ y (ey : LogEntry), y < a → log[y]? = some ey → (y < s0 ∨ tagOf ρ ey = r) → S y)
    (hb : ∀ z x (ez ex : LogEntry), a ≤ z → z ≤ x → S x → log[z]? = some ez → log[x]? = some ex →
      tagOf ρ ex = r → s0 ≤ z ∧ (tagOf ρ ez = r → ¬ ez.op.IsDirOp)) :
    ∀ t, a ≤ t → t ≤ log.length → ∀ x, ρ x = r →
      (x ∈ replay (keptUpTo log S t) T0 ↔ x ∈ prefTree T0 log a)
  | 0, hat, hL, x, hx => by
    have h0 : a = 0 := by omega
    subst h0
    exact kept_keys_below hρ hps hdx hv hc haL hlegacy ha 0 has (Nat.le_refl _) x hx
  | t + 1, hat, hL, x, hx => by
    rcases Nat.lt_or_ge t a with h | h
    · have h0 : a = t + 1 := by omega
      subst h0
      exact kept_keys_below hρ hps hdx hv hc haL hlegacy ha (t + 1) has (Nat.le_refl _) x hx
    obtain ⟨e, he⟩ : ∃ e, log[t]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ih := kept_keys_r hρ hps hdx hv hc haL has hlegacy ha hb t h (by omega)
    rw [kept_succ T0 log S he]
    by_cases hS : S t
    · rw [if_pos hS]
      by_cases ht : tagOf ρ e = r
      · obtain ⟨hts, hnd⟩ := hb t t e e h (Nat.le_refl _) hS he he ht
        have hnd' := hnd ht
        have hok := (hv t e he (fun h' => h'.elim hnd' (fun hlt => by omega))).1
        have hrd := (run_dirs_r hρ hv t h (by omega)
          (fun z ez h1 h2 hz => hb z t ez e h1 (by omega) hS hz he ht)).2
        have hsr : ∀ sl ∈ e.op.slots, ρ sl.1 = r :=
          fun sl hsl => (writer_tag hρ hts he (j := sl.1) (b := sl.2) (.inl hsl)).symm.trans ht
        rw [fileOp_mem hnd' (fun sl hsl => (ih sl.1 (hsr sl hsl)).2
          ((hrd sl.1 (hsr sl hsl)).1 (opOk_slots hnd' hok sl hsl))) x]
        exact ih x hx
      · have hnw : ∀ b, ¬ e.op.Writes x b := fun b hw =>
          ht ((writer_tag hρ (by omega) he hw).trans hx)
        rw [mem_apply_other _ _ _ hnw]; exact ih x hx
    · rw [if_neg hS]; exact ih x hx

theorem kept_inj (hρ : RootTags ρ R T0 log s0) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0)
    (hv : LogValid T0 log s0) (hwf : ∀ t, t ≤ log.length → TreeWf R (prefTree T0 log t))
    (hc : Closed log S) (hlegacy : ∀ y, y < s0 → S y) :
    ∀ t, t ≤ log.length → ∀ j1 b1 j2 b2 i,
      (replay (keptUpTo log S t) T0).entry j1 b1 = some (.file i) →
      (replay (keptUpTo log S t) T0).entry j2 b2 = some (.file i) → j1 = j2 ∧ b1 = b2
  | 0, hL => by
    rw [kept_prefix hlegacy 0 (Nat.zero_le _) hL]
    exact fun j1 b1 j2 b2 _ h1 h2 => (hwf 0 hL).2.2.2.2 j1 b1 j2 b2 _ h1 h2
  | t + 1, hL => by
    rcases Nat.lt_or_ge t s0 with h | h
    · rw [kept_prefix hlegacy (t + 1) (by omega) hL]
      exact fun j1 b1 j2 b2 _ h1 h2 => (hwf (t + 1) hL).2.2.2.2 j1 b1 j2 b2 _ h1 h2
    obtain ⟨e, he⟩ : ∃ e, log[t]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ih := kept_inj hρ hps hdx hv hwf hc hlegacy t (by omega)
    rw [kept_succ T0 log S he]
    by_cases hS : S t
    · rw [if_pos hS]
      have hfresh : ∀ j0 b0 i0, e.op = .create j0 b0 i0 → ∀ j b,
          (replay (keptUpTo log S t) T0).entry j b ≠ some (.file i0) := by
        intro j0 b0 i0 hop j b hjb
        have hval := hv t e he (fun h' => h'.elim (fun hd => by rw [hop] at hd; exact hd)
          (fun hlt => by omega))
        obtain ⟨g, hg, hgeq⟩ := kept_slot_le (T0 := T0) hρ hps hdx hv hc (t := t) (by omega) j b
        exact hval.2 j0 b0 i0 hop g hg ⟨j, b, hgeq ▸ hjb⟩
      revert hfresh
      generalize replay (keptUpTo log S t) T0 = K at ih ⊢
      intro hfresh
      cases hop : e.op with
      | create j0 b0 i0 =>
        have fresh := hfresh j0 b0 i0 hop
        intro j1 b1 j2 b2 i h1 h2
        rw [entry_create] at h1 h2
        by_cases p1 : j0 = j1 ∧ b0 = b1 <;> by_cases p2 : j0 = j2 ∧ b0 = b2
        · exact ⟨p1.1.symm.trans p2.1, p1.2.symm.trans p2.2⟩
        · rw [if_pos p1] at h1; rw [if_neg p2] at h2
          cases (Option.some.inj h1); exact absurd h2 (fresh _ _)
        · rw [if_neg p1] at h1; rw [if_pos p2] at h2
          cases (Option.some.inj h2); exact absurd h1 (fresh _ _)
        · rw [if_neg p1] at h1; rw [if_neg p2] at h2; exact ih _ _ _ _ _ h1 h2
      | remove j0 b0 n =>
        intro j1 b1 j2 b2 i h1 h2
        rw [entry_remove] at h1 h2
        split at h1
        · exact nomatch h1
        split at h2
        · exact nomatch h2
        exact ih _ _ _ _ _ h1 h2
      | mkdir j0 b0 J =>
        intro j1 b1 j2 b2 i h1 h2
        rw [entry_mkdir] at h1 h2
        split at h1
        · simp at h1
        split at h1
        · simp at h1
        split at h2
        · simp at h2
        split at h2
        · simp at h2
        exact ih _ _ _ _ _ h1 h2
      | rename j0 b0 j1' b1' n old =>
        intro j1 b1 j2 b2 i h1 h2
        rw [entry_rename] at h1 h2
        cases hr : K.entry j0 b0 with
        | none => rw [hr] at h1 h2; exact ih _ _ _ _ _ h1 h2
        | some n' =>
          rw [hr] at h1 h2
          simp only at h1 h2
          by_cases p1 : j1' = j1 ∧ b1' = b1 <;> by_cases p2 : j1' = j2 ∧ b1' = b2
          · exact ⟨p1.1.symm.trans p2.1, p1.2.symm.trans p2.2⟩
          · rw [if_pos p1] at h1; rw [if_neg p2] at h2
            split at h2
            · exact nomatch h2
            · rename_i q2
              have := ih j0 b0 j2 b2 i (h1 ▸ hr) h2
              exact absurd this q2
          · rw [if_neg p1] at h1; rw [if_pos p2] at h2
            split at h1
            · exact nomatch h1
            · rename_i q1
              have := ih j0 b0 j1 b1 i (h2 ▸ hr) h1
              exact absurd this q1
          · rw [if_neg p1] at h1; rw [if_neg p2] at h2
            split at h1
            · exact nomatch h1
            split at h2
            · exact nomatch h2
            exact ih _ _ _ _ _ h1 h2
    · rw [if_neg hS]; exact ih

/-- **The consistent-cut theorem from `SourceSeq`**: `Fs.closed_cut`'s conclusions, unchanged. -/
theorem closed_cut
    (_hst : Starts log) (hps : SourceSeq log) (hdx : DirOpExcl ρ log s0)
    (hρ : RootTags ρ R T0 log s0) (hv : LogValid T0 log s0)
    (hwf : ∀ t, t ≤ log.length → TreeWf R (prefTree T0 log t))
    (hS : ∀ x, S x → x < log.length) (hc : Closed log S) :
    TreeWf R (replay (keptOps log S) T0) ∧
    (∀ j b, (replay (keptOps log S) T0).entry j b = slotAfter T0 log S j b) ∧
    (∀ i, Named (replay (keptOps log S) T0) i → ∃ t, t ≤ log.length ∧ Named (prefTree T0 log t) i) ∧
    (∀ j, j ∈ replay (keptOps log S) T0 → ∃ t, t ≤ log.length ∧ j ∈ prefTree T0 log t) := by
  have hK : keptOps log S = keptUpTo log S log.length := rfl
  rw [hK]
  have hslots : ∀ j b, (replay (keptUpTo log S log.length) T0).entry j b = slotAfter T0 log S j b :=
    fun j b => kept_entry hρ hps hdx hv hc log.length (Nat.le_refl _) j b
  have hnamed : ∀ i, Named (replay (keptUpTo log S log.length) T0) i →
      ∃ t, t ≤ log.length ∧ Named (prefTree T0 log t) i := by
    rintro i ⟨j, b, h⟩
    obtain ⟨g, hg, heq⟩ := kept_slot_le (T0 := T0) hρ hps hdx hv hc (t := log.length) (Nat.le_refl _) j b
    exact ⟨g, hg, j, b, heq ▸ h⟩
  by_cases hk : ∃ x, S x ∧ s0 ≤ x
  · obtain ⟨x0, hSx0, hx0⟩ := hk
    have hx0L := hS x0 hSx0
    have hlegacy : ∀ y, y < s0 → S y := fun y hy => by
      obtain ⟨e0, he0⟩ : ∃ e, log[x0]? = some e := ⟨_, List.getElem?_eq_getElem hx0L⟩
      obtain ⟨ey, hey⟩ : ∃ e, log[y]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact hc x0 y hSx0 ⟨by omega, e0, he0, legacy_before hdx hey hy (by omega) he0⟩
    have hcb := fun r => cut_base_r hdx hc hS r
    let a : GoString → Nat := fun r => Classical.choose (hcb r)
    have hspec := fun r => Classical.choose_spec (hcb r)
    have haL : ∀ r, a r ≤ log.length := fun r => (hspec r).1
    have has : ∀ r, s0 ≤ a r := fun r => by
      rcases Nat.eq_zero_or_pos s0 with h0 | h0
      · omega
      · obtain ⟨e, he⟩ : ∃ e, log[s0 - 1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have : s0 - 1 < a r := (hspec r).2.1 (s0 - 1) ⟨by omega, hlegacy _ (by omega), e, he, .inl (by omega)⟩
        omega
    have hkeys : ∀ x, x ∈ replay (keptUpTo log S log.length) T0 ↔ x ∈ prefTree T0 log (a (ρ x)) :=
      fun x => kept_keys_r hρ hps hdx hv hc (haL (ρ x)) (has (ρ x)) hlegacy (hspec (ρ x)).2.2.1
        (hspec (ρ x)).2.2.2 log.length (haL _) (Nat.le_refl _) x rfl
    have hslot := fun j b => kept_slot_r (T0 := T0) hρ hps hdx hv hc (haL (ρ j)) (has (ρ j))
      (hspec (ρ j)).2.2.1 (hspec (ρ j)).2.2.2 j b rfl
    refine ⟨treeWf_merge (m := fun r => prefTree T0 log (a r)) (fun r => hwf _ (haL r))
      (fun r => hρ.ents (a r) (has r) (haL r)) hkeys (fun j b J => ?_) (fun x hx he b => ?_)
      (fun j b n he => ?_) (kept_inj hρ hps hdx hv hwf hc hlegacy log.length (Nat.le_refl _)),
      hslots, hnamed, fun j hj => ⟨a (ρ j), haL _, (hkeys j).1 hj⟩⟩
    · obtain ⟨g, hg1, hg2, hgw, heq⟩ := hslot j b
      rw [heq]; exact (run_dirs_r hρ hv g hg1 hg2 hgw).1 j b J rfl
    · obtain ⟨g, hg1, hg2, hgw, heq⟩ := hslot x b
      rw [heq]
      have hd := (run_dirs_r hρ hv g hg1 hg2 hgw).1
      by_cases hxg : x ∈ prefTree T0 log g
      · rcases (hwf g hg2).2.1 x hxg with hr | ⟨he', -⟩
        · exact absurd (reach_restrict (hρ.ents g (by have := has (ρ x); omega) hg2)
            (fun j b J hj h => (hd j b J hj).1 h) hr rfl) hx
        · exact he' b
      · have h0 : (prefTree T0 log g) !! x = none := by
          cases h : (prefTree T0 log g) !! x with
          | none => rfl
          | some _ => exact absurd (by rw [GMap.mem_iff, h]; rfl) hxg
        simp [Tree.entry, h0]
    · obtain ⟨g, hg, heq⟩ := kept_slot_le (T0 := T0) hρ hps hdx hv hc (t := log.length) (Nat.le_refl _) j b
      rw [heq] at he; exact ((hwf g hg).2.2.1 j b n he).1
  · have hk' : ∀ x, S x → x < s0 := fun x hx => Nat.lt_of_not_le fun h => hk ⟨x, hx, h⟩
    have hpre : ∃ a, a ≤ log.length ∧ (∀ y, y < a → S y) ∧ ∀ y, a ≤ y → ¬ S y := by
      by_cases hex : ∃ x, x ≤ log.length ∧ S x
      · obtain ⟨g, -, hg, hmax⟩ := exists_greatest S log.length hex
        have hgL := hS g hg
        refine ⟨g + 1, hgL, fun y hy => ?_, fun y hy hSy => ?_⟩
        · rcases Nat.lt_or_ge y g with h | h
          · obtain ⟨eg, heg⟩ : ∃ e, log[g]? = some e := ⟨_, List.getElem?_eq_getElem hgL⟩
            exact hc g y hg ⟨h, eg, heg, by rw [((hdx g eg heg).1 (hk' g hg)).1]; exact h⟩
          · rw [show y = g by omega]; exact hg
        · have := hmax y (Nat.le_of_lt (hS y hSy)) hSy; omega
      · exact ⟨0, Nat.zero_le _, fun y hy => absurd hy (Nat.not_lt_zero _),
          fun y _ hSy => hex ⟨y, Nat.le_of_lt (hS y hSy), hSy⟩⟩
    obtain ⟨a, haL, ha, hb⟩ := hpre
    have hKa : replay (keptUpTo log S log.length) T0 = prefTree T0 log a := by
      rw [kept_stop hb log.length haL (Nat.le_refl _), kept_prefix ha a (Nat.le_refl _) haL]
    refine ⟨?_, hslots, hnamed, fun j hj => ⟨a, haL, ?_⟩⟩
    · rw [hKa]; exact hwf a haL
    · rw [hKa] at hj; exact hj

end cut

/-! ## The overlap itself, and why the source's order stays -/

/-- The name `b` of the directory `1` has the file `7`, and `t` the file `8`. Entry 0: `b` renamed over `t` by a call begun
at 0. Entry 1: a file `9` put at `b` by a call that also began at 0. -/
def T1 (b t : GoString) : Tree := <[(1 : Ino) := <[b := Node.file 7]> (<[t := Node.file 8]> (∅ : Dir))]> (∅ : Tree)
def linkLog (b t : GoString) : List LogEntry :=
  [⟨.rename 1 b 1 t (.file 7) (some (.file 8)), 0⟩, ⟨.create 1 b 9, 0⟩]

theorem link_overlaps_rename (b t : GoString) : SourceSeq (linkLog b t) ∧ ¬ PerSlotSeq (linkLog b t) := by
  constructor
  · have h0 : SourceSeq [⟨.rename 1 b 1 t (.file 7) (some (.file 8)), 0⟩] := by
      intro x y ex ey hyx hx hy _
      have := (List.getElem?_eq_some_iff.1 hx).1
      simp at this; omega
    exact sourceSeq_snoc_blind h0 (.create 1 b 9) 0 rfl
  · intro h
    exact absurd (h 1 0 _ _ (by omega) rfl rfl ⟨(1, b), by simp [MetaOp.slots], by simp [MetaOp.slots]⟩) (by simp)

/-- The other order: the file `9` put at `b` DURING the rename's call. A crash may keep the rename alone. -/
def badLog (b t : GoString) : List LogEntry :=
  [⟨.create 1 b 9, 0⟩, ⟨.rename 1 b 1 t (.file 9) (some (.file 8)), 0⟩]

/-- **The source's order is needed**: with a write of the source inside the rename's call, a closed set leaves the target
with a file that it held after no entry of the log. -/
theorem source_needed (b t : GoString) :
    ¬ SourceSeq (badLog b t) ∧ Closed (badLog b t) (· = 1) ∧
    (replay (keptOps (badLog b t) (· = 1)) (T1 b t)).entry 1 t = some (.file 7) ∧
    slotAfter (T1 b t) (badLog b t) (· = 1) 1 t = some (.file 9) := by
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · exact absurd (h 1 0 _ _ (by omega) rfl rfl ⟨(1, b), by simp [reads], by simp [MetaOp.slots]⟩) (by simp)
  · rintro x y rfl ⟨-, e, he, hlt⟩
    simp [badLog] at he; subst he; simp at hlt
  · have hk : keptOps (badLog b t) (· = 1) = [.rename 1 b 1 t (.file 9) (some (.file 8))] := by
      simp [keptOps, badLog, List.range_succ]
    rw [hk]
    simp only [replay, List.foldl_cons, List.foldl_nil]
    rw [entry_rename]
    have : (T1 b t).entry 1 b = some (.file 7) := by simp [T1, Tree.entry]
    rw [this]; simp
  · have hl : lastKept (badLog b t) (· = 1) 1 t = some 1 := by
      simp [lastKept, badLog, List.range_succ, MetaOp.Writes, MetaOp.slots]
    unfold slotAfter
    rw [hl]
    show (prefTree (T1 b t) (badLog b t) 2).entry 1 t = _
    simp only [prefTree, badLog, List.take, List.map, replay, List.foldl_cons, List.foldl_nil]
    rw [entry_rename, entry_create]
    simp

#print axioms closed_cut
#print axioms sourceSeq_snoc_blind
#print axioms link_overlaps_rename
#print axioms source_needed

end Overlap
end Fs
end Perennial

end

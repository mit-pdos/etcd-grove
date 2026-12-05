/-
**What `json.NewEncoder(w).Encode(ms)` writes for a slice of members** (pure; #85, the peer members
handler, 2026-12-05): the facts the handler's proof needs of the encoding/json model's slice route
(`encoding.json.marshalElemsAt`, M1) at `[]*membership.Member`:

- `membership.memberEncB_shallow`: a member's encoding nests less than the model's limit
  (`encoding.json.elemShallow`: it ends in `}` and `Nesting` finds depth at most 2);
- `membership.scanL_encB_app`: the scanner takes a member's encoding whole, whatever follows it;
- `encoding.json.arrElems_arrBytes`: the model's slice decoder cuts the array the slice route writes
  (`arrBytes`) back into its elements, when each element is an object the scanner takes whole.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.MarshalElemsDefs
public import Proof.encoding.json.ArrElems
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberScan

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open JsonScan

section nest
open models_lab.jsoncodec

theorem isHexB_ne' {h : w8} (hx : isHexB h = true) : h ≠ 92#8 ∧ h ≠ 34#8 := by
  constructor <;> rintro rfl <;> revert hx <;> decide

/-- **`Nesting` reads a string as the scanner does**: from inside a string, the bytes the scanner's
string loop reads through (to the closing quote) leave `Nesting`'s state as it was, outside the
string. -/
theorem nestRun_strL (d m : w64) : ∀ (L : Nat) (cs : List w8), cs.length ≤ L → ∀ (j n : Nat),
    strL cs j = (0, n) → nestRun d m true cs = nestRun d m false (cs.drop (n - j)) := by
  intro L
  induction L with
  | zero =>
    intro cs hL j n h
    rw [List.eq_nil_of_length_eq_zero (by omega : cs.length = 0)] at h
    simp [strL] at h
  | succ L ih =>
    intro cs hL j n h
    rcases cs with _ | ⟨c, r⟩
    · simp [strL] at h
    simp only [List.length_cons] at hL
    unfold strL at h
    by_cases hq : c = 34#8
    · rw [if_pos hq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      subst hq
      rw [nestRun.eq_def]
      simp only [show (34#8 : w8) ≠ 92#8 by decide, ↓reduceIte]
      rw [show j + 1 - j = 1 by omega]
      rfl
    rw [if_neg hq] at h
    by_cases hlt : c < 32#8
    · rw [if_pos hlt] at h; simp at h
    rw [if_neg hlt] at h
    by_cases h92 : c = 92#8
    · rw [if_pos h92] at h
      subst h92
      rcases r with _ | ⟨e, cs'⟩
      · simp at h
      simp only at h
      rw [nestRun.eq_def]
      simp only [↓reduceIte]
      by_cases hu : e = 117#8
      · rw [if_pos hu] at h
        subst hu
        rcases cs' with _ | ⟨h1, r1⟩
        · simp at h
        simp only at h
        by_cases x1 : isHexB h1 = true
        case neg => simp [x1] at h
        simp only [x1, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r1 with _ | ⟨h2, r2⟩
        · simp at h
        simp only at h
        by_cases x2 : isHexB h2 = true
        case neg => simp [x2] at h
        simp only [x2, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r2 with _ | ⟨h3, r3⟩
        · simp at h
        simp only at h
        by_cases x3 : isHexB h3 = true
        case neg => simp [x3] at h
        simp only [x3, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        rcases r3 with _ | ⟨h4, r4⟩
        · simp at h
        simp only at h
        by_cases x4 : isHexB h4 = true
        case neg => simp [x4] at h
        simp only [x4, Bool.not_true, Bool.false_eq_true, if_false, ite_false] at h
        have hb' := (strL_bd r4 (j + 6)).2.2
        rw [h] at hb'
        have hn' := hb' rfl
        simp only at hn'
        have s1 : ∀ (x : w8) (t : List w8), isHexB x = true →
            nestRun d m true (x :: t) = nestRun d m true t := by
          intro x t hx
          rw [nestRun.eq_def]
          simp only [(isHexB_ne' hx).1, (isHexB_ne' hx).2, ↓reduceIte]
        rw [s1 h1 _ x1, s1 h2 _ x2, s1 h3 _ x3, s1 h4 _ x4,
          ih r4 (by simp at hL; omega) (j + 6) n h,
          show n - j = (n - (j + 6)) + 6 by omega]
        rfl
      · rw [if_neg hu] at h
        by_cases hesc : escB e = true
        · rw [if_pos hesc] at h
          have hb' := (strL_bd cs' (j + 2)).2.2
          rw [h] at hb'
          have hn' := hb' rfl
          simp only at hn'
          rw [ih cs' (by simp at hL; omega) (j + 2) n h,
            show n - j = (n - (j + 2)) + 2 by omega]
          rfl
        · rw [if_neg hesc] at h; simp at h
    · rw [if_neg h92] at h
      have hb' := (strL_bd r (j + 1)).2.2
      rw [h] at hb'
      have hn' := hb' rfl
      simp only at hn'
      rw [nestRun.eq_def]
      simp only [h92, hq, ↓reduceIte]
      rw [ih r (by omega) (j + 1) n h, show n - j = (n - (j + 1)) + 1 by omega]
      rfl

/-- A string `json.Marshal` writes (`jsonQuote`) leaves `Nesting`'s state as it was. -/
theorem nestRun_jsonQuote (d m : w64) (x rest : List w8) :
    nestRun d m false (jsonQuote x ++ rest) = nestRun d m false rest := by
  have hs := membership.quoteFrom_okQ x rest 1
  rw [show jsonQuote x ++ rest = 34#8 :: (quoteFrom x 0 ++ 34#8 :: rest) by
    unfold jsonQuote
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl]
  rw [nestRun.eq_def]
  simp only [↓reduceIte]
  rw [nestRun_strL d m _ _ (Nat.le_refl _) 1 _ hs]
  congr 1
  rw [show 1 + (quoteFrom x 0).length + 1 - 1 = (quoteFrom x 0).length + 1 by omega]
  simp [List.drop_append]

/-- A byte that is not a quote, bracket or brace leaves `Nesting`'s state (outside strings) as it was. -/
theorem nestRun_plainB (d m : w64) (c : w8) (r : List w8)
    (h : c ≠ 34#8 ∧ c ≠ 91#8 ∧ c ≠ 123#8 ∧ c ≠ 93#8 ∧ c ≠ 125#8) :
    nestRun d m false (c :: r) = nestRun d m false r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [nestRun.eq_def]
  simp only [h1, h2, h3, h4, h5, or_self, ↓reduceIte]

/-- Strings separated by `,` (`membership.jsonStrs`) leave `Nesting`'s state as it was. -/
theorem nestRun_jsonStrs (d m : w64) : ∀ (xs : List GoString) (rest : List w8),
    nestRun d m false (membership.jsonStrs xs ++ rest) = nestRun d m false rest
  | [], rest => rfl
  | [x], rest => by simp only [membership.jsonStrs]; exact nestRun_jsonQuote d m x rest
  | x :: y :: ys, rest => by
    show nestRun d m false ((jsonQuote x ++ [W8 44] ++ membership.jsonStrs (y :: ys)) ++ rest) = _
    rw [List.append_assoc, List.append_assoc, nestRun_jsonQuote, List.singleton_append,
      nestRun_plainB _ _ _ _ (by decide)]
    exact nestRun_jsonStrs d m (y :: ys) rest

/-- **Inside an object, `l` nests at most once more**: from depth 1 with a maximum of at most 2,
`Nesting`'s loop over `l` ends at depth 1 with a maximum of at most 2. -/
def NR1 (l : List w8) : Prop :=
  ∀ (m : w64) (rest : List w8), uint.Z m ≤ 2 →
    ∃ m', uint.Z m' ≤ 2 ∧ nestRun (W64 1) m false (l ++ rest) = nestRun (W64 1) m' false rest

theorem NR1_nil : NR1 [] := fun m _ hm => ⟨m, hm, rfl⟩

theorem NR1_append {a b : List w8} (ha : NR1 a) (hb : NR1 b) : NR1 (a ++ b) := by
  intro m rest hm
  obtain ⟨m1, hm1, e1⟩ := ha m (b ++ rest) hm
  obtain ⟨m2, hm2, e2⟩ := hb m1 rest hm1
  exact ⟨m2, hm2, by rw [List.append_assoc, e1, e2]⟩

theorem NR1_ite (c : Prop) [Decidable c] {a b : List w8} (ha : NR1 a) (hb : NR1 b) :
    NR1 (if c then a else b) := by
  split <;> assumption

theorem NR1_quote (x : List w8) : NR1 (jsonQuote x) :=
  fun m rest hm => ⟨m, hm, nestRun_jsonQuote _ _ x rest⟩

theorem NR1_plain : ∀ (l : List w8),
    (∀ c ∈ l, c ≠ 34#8 ∧ c ≠ 91#8 ∧ c ≠ 123#8 ∧ c ≠ 93#8 ∧ c ≠ 125#8) → NR1 l
  | [], _ => NR1_nil
  | c :: r, h => by
    intro m rest hm
    obtain ⟨m', hm', e⟩ := NR1_plain r (fun x hx => h x (by simp [hx])) m rest hm
    exact ⟨m', hm', by rw [List.cons_append, nestRun_plainB _ _ _ _ (h c (by simp)), e]⟩

theorem NR1_decU64 (x : w64) : NR1 (decU64 x) := by
  apply NR1_plain
  intro c hc
  rw [decU64_eq_decN] at hc
  have hd := JsonScan.decN_digits _ c hc
  simp only [JsonScan.isDig, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨h1, h2⟩ := hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert h1 h2 <;> decide

theorem nestRun_open (d m : w64) (c : w8) (r : List w8) (hc : c = 91#8 ∨ c = 123#8) :
    nestRun d m false (c :: r) =
      nestRun (d + W64 1) (if uint.Z (d + W64 1) > uint.Z m then d + W64 1 else m) false r := by
  have h34 : c ≠ 34#8 := by rcases hc with rfl | rfl <;> decide
  rw [nestRun.eq_def]
  simp only []
  rw [if_neg h34, if_pos hc]

theorem nestRun_close (d m : w64) (c : w8) (r : List w8) (hc : c = 93#8 ∨ c = 125#8) :
    nestRun d m false (c :: r) = nestRun (d - W64 1) m false r := by
  have h34 : c ≠ 34#8 := by rcases hc with rfl | rfl <;> decide
  have ho : ¬ (c = 91#8 ∨ c = 123#8) := by rcases hc with rfl | rfl <;> decide
  rw [nestRun.eq_def]
  simp only []
  rw [if_neg h34, if_neg ho, if_pos hc]

theorem NR1_strSlice (b : Bool) (xs : List GoString) : NR1 (membership.jsonStrSlice b xs) := by
  unfold membership.jsonStrSlice
  cases b
  · show NR1 ([W8 91] ++ membership.jsonStrs xs ++ [W8 93])
    intro m rest hm
    rw [List.append_assoc, List.append_assoc, List.singleton_append,
      nestRun_open _ _ _ _ (by decide), nestRun_jsonStrs, List.singleton_append,
      nestRun_close _ _ _ _ (by decide), show W64 1 + W64 1 - W64 1 = W64 1 by decide]
    refine ⟨if uint.Z (W64 1 + W64 1) > uint.Z m then W64 1 + W64 1 else m, ?_, rfl⟩
    split
    · decide
    · exact hm
  · show NR1 go!"null"
    exact NR1_plain _ (by decide)

/-- A member's JSON key literal, as `Nesting` reads it. -/
theorem NR1_lit (l : List w8) (h : ∀ m rest, nestRun (W64 1) m false (l ++ rest) = nestRun (W64 1) m false rest) :
    NR1 l := fun m rest hm => ⟨m, hm, h m rest⟩

/-- **A member's encoding nests less than the model's limit**: it ends in `}` and `Nesting` finds
depth at most 2 (the object and a URL array). -/
theorem membership.memberEncB_shallow (pn : Bool) (mm : apply.MemberM) :
    encoding.json.elemShallow (membership.memberEncB pn mm) := by
  have l1 : NR1 go!"\"id\":" := NR1_lit _ (fun m rest => by
    simp (config := {decide := true}) [nestRun])
  have l2 : NR1 go!",\"peerURLs\":" := NR1_lit _ (fun m rest => by
    simp (config := {decide := true}) [nestRun])
  have l3 : NR1 go!",\"isLearner\":true" := NR1_lit _ (fun m rest => by
    simp (config := {decide := true}) [nestRun])
  have l4 : NR1 go!",\"name\":" := NR1_lit _ (fun m rest => by
    simp (config := {decide := true}) [nestRun])
  have l5 : NR1 go!",\"clientURLs\":" := NR1_lit _ (fun m rest => by
    simp (config := {decide := true}) [nestRun])
  have hX := NR1_append (NR1_append (NR1_append (NR1_append (NR1_append (NR1_append l1
    (NR1_decU64 mm.id)) l2) (NR1_strSlice (pn && decide (mm.peerURLs = [])) mm.peerURLs))
    (NR1_ite mm.isLearner l3 NR1_nil)) (NR1_ite (mm.name = []) NR1_nil (NR1_append l4 (NR1_quote mm.name))))
    (NR1_ite (mm.clientURLs = []) NR1_nil (NR1_append l5 (NR1_strSlice false mm.clientURLs)))
  obtain ⟨m', hm', e⟩ := hX (W64 1) [W8 125] (by decide)
  unfold encoding.json.elemShallow membership.memberEncB
  constructor
  · rw [List.getLast?_append]
    simp only [List.getLast?_singleton, Option.some_or]
    decide
  · rw [List.append_assoc, List.singleton_append, nestRun_open _ _ _ _ (by decide),
      show W64 0 + W64 1 = W64 1 by decide, if_pos (show uint.Z (W64 1) > uint.Z (W64 0) by decide), e,
      nestRun_close _ _ _ _ (by decide), nestRun.eq_def]
    simp only []
    omega

end nest

/-! ## The array the slice route writes, cut back into its elements -/

/-- **The scanner takes a member's encoding whole, whatever follows it.** -/
theorem membership.scanL_encB_app (pn : Bool) (mm : apply.MemberM) (rest : List w8) :
    scanL (membership.memberEncB pn mm ++ rest) true = (0, (membership.memberEncB pn mm).length) := by
  rw [membership.memberEncB_eq_jobj]
  unfold scanL membership.jobj
  simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
  rw [goL_open (hc := by decide) (hd := by decide)]
  simp only [ite_true]
  rw [membership.mem_headQ _ (membership.memberMsQ_ok pn mm) rest (0 + 1) [] true (by decide)]
  simp [membership.closeR]; omega

/-- The array's bytes after its first element: each later element after a `,`. -/
def sepT (es : List (List w8)) : List w8 := (es.map (fun x => 44#8 :: x)).flatten

theorem intersperse_flatten_cons (e : List w8) (es : List (List w8)) :
    (List.intersperse [W8 44] (e :: es)).flatten = e ++ sepT es := by
  induction es generalizing e with
  | nil => simp [sepT]
  | cons x xs ih =>
    rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons, ih x]
    simp [sepT]

theorem sepT_cons (y : List w8) (ys : List (List w8)) : sepT (y :: ys) = 44#8 :: (y ++ sepT ys) := by
  simp [sepT]

theorem length_le_sepT : ∀ es : List (List w8), es.length ≤ (sepT es).length
  | [] => by simp [sepT]
  | y :: ys => by
    rw [sepT_cons]
    simp only [List.length_cons, List.length_append]
    have := length_le_sepT ys
    omega

/-- An element the scanner takes whole whatever follows, starting with `{`. -/
def objWhole (e : List w8) : Prop :=
  e.head? = some 123#8 ∧ ∀ rest, scanL (e ++ rest) true = (0, e.length)

theorem leadSpace_cons_ns (c : w8) (r : List w8) (h : JsonScan.spB c = false) :
    encoding.json.leadSpace (c :: r) = 0 := by
  rw [encoding.json.leadSpace_takeWhile, List.takeWhile_cons_of_neg (by simp [h])]
  rfl

theorem arrLoop_sepT (bs t : List w8) : ∀ (es : List (List w8)) (e : List w8) (f k : Nat),
    bs.drop k = e ++ (sepT es ++ 93#8 :: t) → es.length < f → objWhole e → (∀ x ∈ es, objWhole x) →
    encoding.json.arrLoop bs f k = some (e :: es) := by
  intro es
  induction es with
  | nil =>
    intro e f k hd hf he _
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hs : scanL (bs.drop k) true = (0, e.length) := by rw [hd]; exact he.2 _
    have hR : bs.drop (k + e.length) = 93#8 :: t := by
      rw [← List.drop_drop, hd]; simp [sepT]
    have hk : encoding.json.skipFrom bs (k + e.length) = k + e.length := by
      unfold encoding.json.skipFrom; rw [hR, leadSpace_cons_ns _ _ (by decide)]; rfl
    have hg : bs[k + e.length]? = some 93#8 := by
      have : (bs.drop k)[e.length]? = some 93#8 := by
        rw [hd, List.getElem?_append_right (Nat.le_refl _)]; simp [sepT]
      rwa [List.getElem?_drop] at this
    simp only [encoding.json.arrLoop, hs, hk, hg, ↓reduceIte]
    rw [hd, List.take_left' rfl]
  | cons x xs ih =>
    intro e f k hd hf he hxs
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hs : scanL (bs.drop k) true = (0, e.length) := by rw [hd]; exact he.2 _
    have hR : bs.drop (k + e.length) = 44#8 :: (x ++ (sepT xs ++ 93#8 :: t)) := by
      rw [← List.drop_drop, hd]; simp [sepT]
    have hk : encoding.json.skipFrom bs (k + e.length) = k + e.length := by
      unfold encoding.json.skipFrom; rw [hR, leadSpace_cons_ns _ _ (by decide)]; rfl
    have hg : bs[k + e.length]? = some 44#8 := by
      have : (bs.drop k)[e.length]? = some 44#8 := by
        rw [hd, List.getElem?_append_right (Nat.le_refl _)]; simp [sepT]
      rwa [List.getElem?_drop] at this
    have hd' : bs.drop (k + e.length + 1) = x ++ (sepT xs ++ 93#8 :: t) := by
      rw [← List.drop_drop, hR]; rfl
    have hrec := ih x f' (k + e.length + 1) hd' (by simp at hf; omega) (hxs x (by simp))
      (fun y hy => hxs y (by simp [hy]))
    simp only [encoding.json.arrLoop, hs, hk, hg, hrec, ↓reduceIte,
      show (some (44#8 : w8) = some 93#8) = False by simp]
    rw [hd, List.take_left' rfl]
    rfl

/-- **The model's slice decoder cuts the array the slice route writes back into its elements**, when
each is an object the scanner takes whole (whatever follows). -/
theorem encoding.json.arrElems_arrBytes (bss : List (List w8)) (t : List w8)
    (h : ∀ e ∈ bss, objWhole e) :
    encoding.json.arrElems (encoding.json.arrBytes bss ++ t) = some bss := by
  unfold encoding.json.arrElems encoding.json.arrBytes
  rw [List.append_assoc, List.append_assoc, List.singleton_append,
    leadSpace_cons_ns _ _ (by decide)]
  simp only [List.getElem?_cons_zero, show (W8 91 : w8) = 91#8 by decide, ↓reduceIte]
  cases bss with
  | nil =>
    simp only [List.intersperse_nil, List.flatten_nil, List.nil_append, List.singleton_append]
    have : encoding.json.skipFrom (91#8 :: W8 93 :: t) (0 + 1) = 1 := by
      unfold encoding.json.skipFrom
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [leadSpace_cons_ns _ _ (by decide)]
    simp only [this]
    simp [show (W8 93 : w8) = 93#8 by decide]
  | cons e es =>
    obtain ⟨he1, -⟩ := h e (by simp)
    obtain ⟨c, r, rfl⟩ : ∃ c r, e = c :: r := by
      cases e with
      | nil => simp at he1
      | cons c r => exact ⟨c, r, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at he1
    subst he1
    rw [intersperse_flatten_cons]
    have hk : encoding.json.skipFrom
        (91#8 :: ((123#8 :: r) ++ sepT es ++ ([W8 93] ++ t))) (0 + 1) = 1 := by
      unfold encoding.json.skipFrom
      simp only [List.drop_succ_cons, List.drop_zero, List.cons_append]
      rw [leadSpace_cons_ns _ _ (by decide)]
    rw [hk]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.cons_append,
      show (some (123#8 : w8) = some 93#8) = False by simp, ↓reduceIte]
    apply arrLoop_sepT _ t es (123#8 :: r) _ 1 _ _ (h _ (by simp)) (fun x hx => h x (by simp [hx]))
    · simp [List.append_assoc]
    · simp only [List.length_cons, List.length_append]
      have := length_le_sepT es
      omega

end EtcdGrove
end Perennial

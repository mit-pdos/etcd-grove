/-
**The round trip of a member through `json.Marshal` and the total decoder** (member-rt, 2026-12-04, R3
of `notes/recover-proof.md`, "Next session"): the decoder `memDecodeT` (`JsonDecMemberT.lean`, the
transcription of the generated `jdec_Member`) of `memberEncB pn mm` (`json.Marshal` of the member,
`JsonMemberEnc.lean`) from a `Member{ID: id}` succeeds, whatever the member's strings, with
`membership.encSt pn mm`: the member's id, learner flag and strings as the string decoder gives them
back (`quoteDec`, jsoncodec's `QuoteRT.lean`), its peer-URL list nil iff it was written `null`, its client-URL
list nil iff empty (`omitempty`), no error (`membership.memDecodeT_encB`). With valid UTF-8 strings the
decoded member is `mm` itself (`membership.encSt_m`). It never gets stuck (`memNoStuck`: each key is
written once). Pure.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberScan

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open JsonScan models_lab.jsoncodec

/-! ## Cursors: the helpers' pure forms at a known suffix -/

theorem membership.drop_get {bs X : List w8} {i : Nat} {c : w8} (h : bs.drop i = c :: X) :
    bs[i]? = some c ∧ i < bs.length := by
  have h1 := congrArg (·[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h1
  exact ⟨h1, (List.getElem?_eq_some_iff.mp h1).1⟩

theorem membership.skip_at {bs X : List w8} {i : Nat} {c : w8} (h : bs.drop i = c :: X)
    (hc : spB c = false) : skipEnd bs i = i := by
  unfold JsonScan.skipEnd; rw [h]; simp [hc]

theorem membership.drop_app {bs A X : List w8} {i : Nat} (h : bs.drop i = A ++ X) :
    bs.drop (i + A.length) = X := by
  rw [← List.drop_drop, h, List.drop_left]

theorem membership.jAt_at {bs X : List w8} {i : Nat} {c : w8} (h : bs.drop i = c :: X)
    (hc : spB c = false) : membership.jAt bs i = some (i, c) := by
  obtain ⟨hg, hi⟩ := membership.drop_get h
  unfold membership.jAt
  rw [membership.skip_at h hc, if_pos (by omega), hg]
  rfl

theorem membership.jNext_at {bs X : List w8} {k : Nat} {c : w8} (h : bs.drop k = c :: X)
    (hc : spB c = false) : membership.jNext bs k = some (decide (c = W8 44), k + 1) := by
  unfold membership.jNext
  rw [membership.jAt_at h hc]
  rfl

theorem membership.jEnd_at {bs V X : List w8} {j : Nat} (h : bs.drop j = V ++ X) (hne : V ≠ [])
    (hv : scanL (V ++ X) true = (0, V.length)) : membership.jEnd bs j = some (j + V.length) := by
  obtain ⟨a, V', rfl⟩ : ∃ a V', V = a :: V' := by
    cases V with
    | nil => exact absurd rfl hne
    | cons a V' => exact ⟨a, V', rfl⟩
  obtain ⟨-, hj⟩ := membership.drop_get (X := V' ++ X) (c := a) (by rw [h]; rfl)
  unfold membership.jEnd
  rw [h, hv, if_pos ⟨by omega, rfl⟩]

theorem membership.jEmpty_at {bs X : List w8} {j : Nat} {o c : w8} (h : bs.drop j = o :: c :: X)
    (hc : spB c = false) :
    membership.jEmpty bs j = some (if c = W8 93 ∨ c = W8 125 then (true, j + 2) else (false, j + 1)) := by
  obtain ⟨-, hj⟩ := membership.drop_get h
  have h1 : bs.drop (j + 1) = c :: X := by
    have := membership.drop_app (A := [o]) (X := c :: X) (i := j) (by rw [h]; rfl)
    simpa using this
  obtain ⟨hg, -⟩ := membership.drop_get h1
  unfold membership.jEmpty
  rw [if_pos hj, membership.skip_at h1 hc, hg]
  simp only [Option.map_some]

theorem membership.jMem_at {bs X : List w8} {k : Nat} (key : List w8) {c : w8}
    (h : bs.drop k = membership.jquoted key ++ 58#8 :: c :: X) (hk : membership.plainStr key)
    (hc : spB c = false) : membership.jMem bs k = some (key, k + key.length + 3) := by
  have h0 : bs.drop k = 34#8 :: (key ++ 34#8 :: 58#8 :: c :: X) := by rw [h]; simp [membership.jquoted]
  have h1 : bs.drop (k + 1) = key ++ 34#8 :: 58#8 :: c :: X := by
    have := membership.drop_app (A := [34#8]) (i := k) (by rw [h0]; rfl)
    simpa using this
  obtain ⟨hu1, hu2⟩ := unq_okB bs (k + 1) key (58#8 :: c :: X) hk h1
  have h2 : bs.drop (k + 1 + key.length + 1) = 58#8 :: c :: X := by
    have := membership.drop_app (A := key ++ [34#8]) (X := 58#8 :: c :: X) (i := k + 1) (by rw [h1]; simp)
    simpa [Nat.add_assoc] using this
  obtain ⟨-, hlt⟩ := membership.drop_get h2
  obtain ⟨hg0, -⟩ := membership.drop_get h0
  obtain ⟨-, hk0⟩ := membership.drop_get h0
  have hs0 := membership.skip_at h0 (by decide)
  have hs2 := membership.skip_at h2 (by decide)
  unfold membership.jMem
  rw [hs0, hu1, hu2, hs2, if_pos ⟨by omega, by rw [hg0]; rfl, by omega⟩]
  congr 2
  omega

theorem membership.jStr_at {bs X : List w8} {i : Nat} (s : List w8) (h : bs.drop i = jsonQuote s ++ X) :
    membership.jStr bs i = some (quoteDec s 0, W64 0, i + (jsonQuote s).length) := by
  have hq : jsonQuote s = W8 34 :: (quoteFrom s 0 ++ [W8 34]) := by unfold jsonQuote; simp
  have h' : bs.drop i = W8 34 :: (quoteFrom s 0 ++ [W8 34] ++ X) := by rw [h, hq]; rfl
  obtain ⟨-, hi⟩ := membership.drop_get h'
  have ha : membership.jAt bs i = some (i, W8 34) := membership.jAt_at h' (by decide)
  have hbs : bs = bs.take i ++ jsonQuote s ++ X := by
    rw [List.append_assoc, ← h, List.take_append_drop]
  have ht : (bs.take i).length = i := by simp; omega
  obtain ⟨h1, h2⟩ := unq_jsonQuote s (bs.take i) X
  rw [← hbs, ht] at h1 h2
  have hl : 2 ≤ (jsonQuote s).length := by rw [hq]; simp
  unfold membership.jStr
  rw [ha]
  dsimp only
  rw [if_pos rfl, h1, h2]
  congr 3

theorem membership.jUint_at {bs X : List w8} {i : Nat} (x : w64) {c : w8}
    (h : bs.drop i = decU64 x ++ c :: X) (hc : numEnd c) :
    membership.jUint bs i = some (x, W64 0, i + (decU64 x).length) := by
  rw [decU64_eq_decN] at h ⊢
  obtain ⟨d, ds, hdn⟩ : ∃ d ds, JsonScan.decN (uint.nat x) = d :: ds := by
    cases h' : JsonScan.decN (uint.nat x) with
    | nil => exact absurd h' (JsonScan.decN_ne_nil _)
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hdd : isDig d = true := JsonScan.decN_digits _ d (by rw [hdn]; simp)
  have h' : bs.drop i = d :: (ds ++ c :: X) := by rw [h, hdn]; rfl
  have ha := membership.jAt_at h' (JsonScan.isDig_ne d hdd).1
  have hsc : scanL (JsonScan.decN (uint.nat x) ++ c :: X) true = (0, (JsonScan.decN (uint.nat x)).length) :=
    JsonScan.scanL_num _ c X hc
  have he := membership.jEnd_at h (JsonScan.decN_ne_nil _) hsc
  have hd110 : d ≠ W8 110 := by
    intro e; subst e; exact absurd hdd (by decide)
  have hlt : uint.nat x ≤ membership.maxU64 := by
    have := x.isLt; simp only [uint.nat, membership.maxU64] at *; omega
  have hr : uintRes d ((bs.drop i).take (scanL (bs.drop i) true).2) membership.maxU64 = (uint.nat x, 0) := by
    rw [h, hsc]
    simp only [List.take_left']
    have hdt : digitsT (JsonScan.decN (uint.nat x)) membership.maxU64 = some (uint.nat x) := by
      simp only [digitsT]
      rw [if_pos ⟨JsonScan.decN_ne_nil _, JsonScan.decN_digits _, by rw [JsonScan.valD_decN]; exact hlt⟩,
        JsonScan.valD_decN]
    simp only [uintRes, hd110, hdd, hdt, ↓reduceIte]
  unfold membership.jUint
  rw [ha]
  dsimp only
  rw [he]
  simp only [Option.map_some]
  rw [hr]
  have hx : W64 ((uint.nat x : Nat) : Int) = x := by simp [W64, uint.nat]
  simp only [hx]
  rfl

theorem membership.jBool_true_at {bs X : List w8} {i : Nat} {c : w8} (h : bs.drop i = go!"true" ++ c :: X)
    (hc : c = 44#8 ∨ c = 125#8) : membership.jBool bs i = some (true, W64 0, i + 4) := by
  have h' : bs.drop i = 116#8 :: ([114#8, 117#8, 101#8] ++ c :: X) := by rw [h]; rfl
  have ha := membership.jAt_at h' (by decide)
  have hsc : scanL (go!"true" ++ c :: X) true = (0, (go!"true").length) := by
    unfold scanL
    simp only [List.cons_append, List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, isDig]
  have he := membership.jEnd_at h (by decide) hsc
  unfold membership.jBool
  rw [ha]
  dsimp only
  rw [he]
  simp only [Option.map_some]
  have : (116#8 : w8) = W8 116 := by decide
  rw [if_pos (Or.inl this), decide_eq_true this]
  rfl

/-! ## The URL lists -/

theorem membership.jsonQuote_len (s : List w8) : 2 ≤ (jsonQuote s).length := by
  unfold jsonQuote; simp

theorem membership.jsonStrs_len (xs : List GoString) : xs.length ≤ (membership.jsonStrs xs).length := by
  induction xs with
  | nil => simp [membership.jsonStrs]
  | cons x xs ih =>
    rw [membership.jsonStrs_cons]
    have := membership.jsonQuote_len x
    split
    · subst_vars; simp; omega
    · simp; omega

/-- **`jdec_S_string`'s element loop over `json.Marshal`'s strings**: it decodes each back, without
error, and stops after the `]`. -/
theorem membership.strsLoop_at (bs X : List w8) : ∀ (xs : List GoString) (k f : Nat) (acc : List (List w8)),
    xs ≠ [] → xs.length ≤ f → bs.drop k = membership.jsonStrs xs ++ W8 93 :: X →
    membership.strsLoop bs f k acc false =
      some (acc ++ xs.map (quoteDec · 0), false, k + (membership.jsonStrs xs).length + 1) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons x xs ih =>
    intro k f acc _ hf h
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rw [membership.jsonStrs_cons] at h
    have hs := membership.jStr_at x (X := (if xs = [] then [] else [W8 44] ++ membership.jsonStrs xs) ++
      W8 93 :: X) (by rw [h]; simp)
    have hd := membership.drop_app (by rw [h]; simp : bs.drop k = jsonQuote x ++
      ((if xs = [] then [] else [W8 44] ++ membership.jsonStrs xs) ++ W8 93 :: X))
    rw [membership.strsLoop, hs]
    dsimp only
    by_cases hx : xs = []
    · subst hx
      simp only [↓reduceIte, List.nil_append] at hd
      rw [membership.jNext_at hd (by decide)]
      dsimp only
      rw [if_neg (by decide)]
      simp [membership.jsonStrs]
    · simp only [hx, ↓reduceIte, List.singleton_append, List.cons_append, List.append_assoc] at hd
      rw [membership.jNext_at hd (by decide)]
      dsimp only
      rw [if_pos (by decide)]
      have hd2 := membership.drop_app (A := [W8 44]) (by rw [hd]; rfl)
      simp only [List.length_singleton] at hd2
      rw [if_pos rfl, show (false || decide ((W64 0 : w64) = W64 2)) = false by decide]
      rw [ih _ f' _ hx (by simp at hf; omega) hd2]
      have hl : (membership.jsonStrs (x :: xs)).length =
          (jsonQuote x).length + 1 + (membership.jsonStrs xs).length := by
        rw [membership.jsonStrs_cons]; simp [hx] <;> omega
      rw [hl]
      simp <;> omega

/-- **`jdec_S_string` on `json.Marshal` of a string slice** (`null` for a nil slice, else an array),
into a slice still nil. -/
theorem membership.decStrs_at {bs X : List w8} {i : Nat} (isNil : Bool) (xs : List GoString) {c : w8}
    (h : bs.drop i = membership.jsonStrSlice isNil xs ++ c :: X) :
    membership.decStrs bs i true =
      some (if isNil then .null else .arr (xs.map (quoteDec · 0)), false,
        i + (membership.jsonStrSlice isNil xs).length) := by
  cases isNil with
  | true =>
    have h' : bs.drop i = 110#8 :: ([117#8, 108#8, 108#8] ++ c :: X) := by
      rw [h]; simp [membership.jsonStrSlice]
    unfold membership.decStrs
    rw [membership.jAt_at h' (by decide)]
    dsimp only
    rw [if_pos rfl]
    simp [membership.jsonStrSlice]
  | false =>
    unfold membership.decStrs
    by_cases hx : xs = []
    · subst hx
      have h' : bs.drop i = 91#8 :: 93#8 :: c :: X := by
        rw [h]; simp [membership.jsonStrSlice, membership.jsonStrs]
      rw [membership.jAt_at h' (by decide)]
      dsimp only
      rw [if_neg (by decide), if_neg (by decide), membership.jEmpty_at h' (by decide)]
      simp [membership.jsonStrSlice, membership.jsonStrs]
    · obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
        cases xs with
        | nil => exact absurd rfl hx
        | cons x xs' => exact ⟨x, xs', rfl⟩
      have h' : bs.drop i = 91#8 :: 34#8 :: (quoteFrom x 0 ++ [W8 34] ++
          (if xs' = [] then [] else [W8 44] ++ membership.jsonStrs xs') ++ [W8 93] ++ c :: X) := by
        rw [h]; simp [membership.jsonStrSlice, membership.jsonStrs_cons, jsonQuote]
      rw [membership.jAt_at h' (by decide)]
      dsimp only
      rw [if_neg (by decide), if_neg (by decide), membership.jEmpty_at h' (by decide)]
      rw [if_neg (by decide)]
      dsimp only
      rw [if_pos rfl]
      have h1 := membership.drop_app (A := [W8 91]) (X := membership.jsonStrs (x :: xs') ++ W8 93 :: c :: X)
        (by rw [h]; simp [membership.jsonStrSlice])
      simp only [List.length_singleton] at h1
      have hlen : (x :: xs').length ≤ bs.length + 1 := by
        have := congrArg List.length h1
        have := membership.jsonStrs_len (x :: xs')
        simp only [List.length_drop, List.length_append, List.length_cons] at *
        omega
      rw [membership.strsLoop_at bs (c :: X) (x :: xs') (i + 1) _ [] (by simp) hlen h1]
      simp [membership.jsonStrSlice]
      omega

/-! ## The member loop -/

/-- What `jdec_Member`'s loop does after a member's value at `k`: on to the next member after a `,`,
done after anything else. -/
def membership.memCont (bs : List w8) (f k : Nat) (st : membership.MemSt) :
    Option (membership.MemSt × Nat) :=
  match membership.jNext bs k with
  | none => none
  | some (more, k3) => if more then membership.memLoop bs f k3 st else some (st, k3)

theorem membership.memLoop_step {bs : List w8} {f k k1 k2 : Nat} {key : List w8}
    {st st' : membership.MemSt} (hk : membership.jMem bs k = some (key, k1))
    (hm : membership.memMember bs k1 key st = some (st', k2)) :
    membership.memLoop bs (f + 1) k st = membership.memCont bs f k2 st' := by
  rw [membership.memLoop, hk]
  dsimp only
  rw [hm]
  rfl

theorem membership.memCont_close {bs X : List w8} {k f : Nat} (st : membership.MemSt)
    (h : bs.drop k = W8 125 :: X) : membership.memCont bs f k st = some (st, k + 1) := by
  unfold membership.memCont
  rw [membership.jNext_at h (by decide)]
  dsimp only
  rw [if_neg (by decide)]

/-- A member `,"key":V` after a value: the loop decodes it and goes on after `V`. -/
theorem membership.memCont_member {bs Y : List w8} {k f k2 : Nat} (key : List w8) {c : w8}
    {st st' : membership.MemSt}
    (h : bs.drop k = W8 44 :: (membership.jquoted key ++ 58#8 :: c :: Y)) (hk : membership.plainStr key)
    (hc : spB c = false)
    (hm : membership.memMember bs (k + 1 + key.length + 3) key st = some (st', k2)) :
    membership.memCont bs (f + 1) k st = membership.memCont bs f k2 st' := by
  unfold membership.memCont
  rw [membership.jNext_at h (by decide)]
  dsimp only
  rw [if_pos (by decide)]
  have h1 := membership.drop_app (A := [W8 44]) (by rw [h]; rfl)
  simp only [List.length_singleton] at h1
  exact membership.memLoop_step (membership.jMem_at key h1 hk hc) hm

/-! ## The run -/

theorem membership.drop_idx {bs X : List w8} {i j : Nat} (h : bs.drop i = X) (e : i = j) :
    bs.drop j = X := e ▸ h

theorem membership.memFieldOf_lits :
    membership.memFieldOf go!"id" = some .id ∧ membership.memFieldOf go!"peerURLs" = some .peer ∧
    membership.memFieldOf go!"isLearner" = some .learner ∧ membership.memFieldOf go!"name" = some .name ∧
    membership.memFieldOf go!"clientURLs" = some .client := by
  unfold membership.memFieldOf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp +decide

theorem membership.plain_lits :
    membership.plainStr go!"id" ∧ membership.plainStr go!"peerURLs" ∧ membership.plainStr go!"isLearner" ∧
    membership.plainStr go!"name" ∧ membership.plainStr go!"clientURLs" := by
  unfold membership.plainStr JsonScan.okB
  decide

theorem membership.w64_ne02 : decide ((W64 0 : w64) = W64 2) = false := by decide

/-- The optional `isLearner` member, decoded. -/
theorem membership.memCont_L {bs Z : List w8} {k : Nat} (f : Nat) (b : Bool) (st : membership.MemSt)
    {d : w8} (h : bs.drop k = (if b then go!",\"isLearner\":true" else []) ++ d :: Z)
    (hd : d = 44#8 ∨ d = 125#8) :
    membership.memCont bs (f + if b then 1 else 0) k st =
      membership.memCont bs f (k + (if b then go!",\"isLearner\":true" else []).length)
        (if b then { st with m := { st.m with isLearner := true } } else st) := by
  cases b with
  | false => simp
  | true =>
    simp only [↓reduceIte] at h ⊢
    have hb : bs.drop k = W8 44 :: (membership.jquoted go!"isLearner" ++ 58#8 :: 116#8 ::
        ([114#8, 117#8, 101#8] ++ d :: Z)) := by
      rw [h]; simp [membership.jquoted]
    have hv : bs.drop (k + 1 + (go!"isLearner").length + 3) = go!"true" ++ d :: Z := by
      have := membership.drop_app (A := go!",\"isLearner\":") (X := go!"true" ++ d :: Z)
        (by rw [h]; simp)
      exact membership.drop_idx this (by simp)
    have hm : membership.memMember bs (k + 1 + (go!"isLearner").length + 3) go!"isLearner" st =
        some ({ st with m := { st.m with isLearner := true } }, k + 1 + (go!"isLearner").length + 3 + 4) := by
      unfold membership.memMember
      rw [membership.memFieldOf_lits.2.2.1]
      simp only [membership.memField]
      rw [membership.jBool_true_at hv hd]
      all_goals first | rfl | (simp [membership.w64_ne02, membership.SRes.apply]; done)
    rw [membership.memCont_member go!"isLearner" hb membership.plain_lits.2.2.1 (by decide) hm]
    exact congrArg (fun n => membership.memCont bs f n _) (by simp <;> omega)

/-- The optional `name` member, decoded. -/
theorem membership.memCont_N {bs Z : List w8} {k : Nat} (f : Nat) (n : List w8) (st : membership.MemSt)
    (h : bs.drop k = (if n = [] then [] else go!",\"name\":" ++ jsonQuote n) ++ Z) :
    membership.memCont bs (f + if n = [] then 0 else 1) k st =
      membership.memCont bs f (k + (if n = [] then [] else go!",\"name\":" ++ jsonQuote n).length)
        (if n = [] then st else { st with m := { st.m with name := quoteDec n 0 } }) := by
  by_cases hn : n = []
  · simp [hn]
  · simp only [hn, ↓reduceIte] at h ⊢
    have hb : bs.drop k = W8 44 :: (membership.jquoted go!"name" ++ 58#8 :: W8 34 ::
        (quoteFrom n 0 ++ [W8 34] ++ Z)) := by
      rw [h]; simp [membership.jquoted, jsonQuote]
    have hv : bs.drop (k + 1 + (go!"name").length + 3) = jsonQuote n ++ Z := by
      have := membership.drop_app (A := go!",\"name\":") (X := jsonQuote n ++ Z) (by rw [h]; simp)
      exact membership.drop_idx this (by simp)
    have hm : membership.memMember bs (k + 1 + (go!"name").length + 3) go!"name" st =
        some ({ st with m := { st.m with name := quoteDec n 0 } },
          k + 1 + (go!"name").length + 3 + (jsonQuote n).length) := by
      unfold membership.memMember
      rw [membership.memFieldOf_lits.2.2.2.1]
      simp only [membership.memField]
      rw [membership.jStr_at n hv]
      all_goals first | rfl | (simp [membership.w64_ne02, membership.SRes.apply]; done)
    rw [membership.memCont_member go!"name" hb membership.plain_lits.2.2.2.1 (by decide) hm]
    exact congrArg (fun n => membership.memCont bs f n _) (by simp <;> omega)

/-- The optional `clientURLs` member, decoded into a client-URL list still nil. -/
theorem membership.memCont_C {bs Z : List w8} {k : Nat} (f : Nat) (cs : List GoString)
    (st : membership.MemSt) {d : w8}
    (h : bs.drop k = (if cs = [] then [] else go!",\"clientURLs\":" ++ membership.jsonStrSlice false cs) ++
      d :: Z) (hn : st.clientNil = true) :
    membership.memCont bs (f + if cs = [] then 0 else 1) k st =
      membership.memCont bs f (k + (if cs = [] then [] else go!",\"clientURLs\":" ++
          membership.jsonStrSlice false cs).length)
        (if cs = [] then st else
          { st with m := { st.m with clientURLs := cs.map (quoteDec · 0) }, clientNil := false }) := by
  by_cases hc : cs = []
  · simp [hc]
  · simp only [hc, ↓reduceIte] at h ⊢
    have hb : bs.drop k = W8 44 :: (membership.jquoted go!"clientURLs" ++ 58#8 :: 91#8 ::
        (membership.jsonStrs cs ++ [W8 93] ++ d :: Z)) := by
      rw [h]; simp [membership.jquoted, membership.jsonStrSlice]
    have hv : bs.drop (k + 1 + (go!"clientURLs").length + 3) = membership.jsonStrSlice false cs ++ d :: Z := by
      have := membership.drop_app (A := go!",\"clientURLs\":") (X := membership.jsonStrSlice false cs ++ d :: Z)
        (by rw [h]; simp)
      exact membership.drop_idx this (by simp)
    have hm : membership.memMember bs (k + 1 + (go!"clientURLs").length + 3) go!"clientURLs" st =
        some ({ st with m := { st.m with clientURLs := cs.map (quoteDec · 0) }, clientNil := false },
          k + 1 + (go!"clientURLs").length + 3 + (membership.jsonStrSlice false cs).length) := by
      unfold membership.memMember
      rw [membership.memFieldOf_lits.2.2.2.2]
      simp only [membership.memField]
      rw [hn, membership.decStrs_at false cs hv]
      all_goals first | rfl | (simp [membership.w64_ne02, membership.SRes.apply]; done)
    rw [membership.memCont_member go!"clientURLs" hb membership.plain_lits.2.2.2.2 (by decide) hm]
    exact congrArg (fun n => membership.memCont bs f n _) (by simp <;> omega)

/-- **The state the decoder leaves for `memberEncB pn mm`**: the member's id and learner flag, its strings
as decoded back (`quoteDec`), the peer-URL list nil iff written `null`, the client-URL list nil iff empty
(not written), no error. -/
def membership.encSt (pn : Bool) (mm : apply.MemberM) : membership.MemSt :=
  ⟨⟨mm.id, mm.peerURLs.map (quoteDec · 0), mm.isLearner, quoteDec mm.name 0,
    mm.clientURLs.map (quoteDec · 0), true⟩, pn && decide (mm.peerURLs = []), decide (mm.clientURLs = []), false⟩

theorem membership.quoteDec_nil : quoteDec [] 0 = [] := by
  rw [quoteDec]; simp

/-- `memberEncB`'s pieces after the id. -/
def membership.encS (pn : Bool) (mm : apply.MemberM) : List w8 :=
  membership.jsonStrSlice (pn && decide (mm.peerURLs = [])) mm.peerURLs
def membership.encL (mm : apply.MemberM) : List w8 :=
  if mm.isLearner then go!",\"isLearner\":true" else []
def membership.encN (mm : apply.MemberM) : List w8 :=
  if mm.name = [] then [] else go!",\"name\":" ++ jsonQuote mm.name
def membership.encC (mm : apply.MemberM) : List w8 :=
  if mm.clientURLs = [] then [] else go!",\"clientURLs\":" ++ membership.jsonStrSlice false mm.clientURLs

theorem membership.memberEncB_split (pn : Bool) (mm : apply.MemberM) :
    membership.memberEncB pn mm = W8 123 :: (go!"\"id\":" ++ (decU64 mm.id ++ (go!",\"peerURLs\":" ++
      (membership.encS pn mm ++ (membership.encL mm ++ (membership.encN mm ++ (membership.encC mm ++
        [W8 125]))))))) := by
  unfold membership.memberEncB membership.encS membership.encL membership.encN membership.encC
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

theorem membership.encS_head (pn : Bool) (mm : apply.MemberM) :
    ∃ c Y, membership.encS pn mm = c :: Y ∧ spB c = false := by
  unfold membership.encS membership.jsonStrSlice
  split
  · exact ⟨_, _, rfl, by decide⟩
  · exact ⟨_, _, rfl, by decide⟩

theorem membership.encNC_head (mm : apply.MemberM) :
    ∃ d Z, membership.encN mm ++ (membership.encC mm ++ [W8 125]) = d :: Z ∧ (d = 44#8 ∨ d = 125#8) := by
  unfold membership.encN membership.encC
  by_cases h2 : mm.name = []
  · by_cases h3 : mm.clientURLs = []
    · exact ⟨W8 125, [], by simp [h2, h3], Or.inr (by decide)⟩
    · exact ⟨_, _, by simp [h2, h3]; rfl, Or.inl rfl⟩
  · exact ⟨_, _, by simp [h2]; rfl, Or.inl rfl⟩

theorem membership.encLNC_head (mm : apply.MemberM) :
    ∃ d Z, membership.encL mm ++ (membership.encN mm ++ (membership.encC mm ++ [W8 125])) = d :: Z ∧
      (d = 44#8 ∨ d = 125#8) := by
  by_cases h1 : mm.isLearner
  · exact ⟨_, _, by unfold membership.encL; simp [h1]; rfl, Or.inl rfl⟩
  · obtain ⟨d, Z, h, hd⟩ := membership.encNC_head mm
    exact ⟨d, Z, by unfold membership.encL; rw [if_neg h1, List.nil_append]; exact h, hd⟩

/-- The state after the optional members. -/
def membership.tailSt (mm : apply.MemberM) (st : membership.MemSt) : membership.MemSt :=
  let s1 := if mm.isLearner then { st with m := { st.m with isLearner := true } } else st
  let s2 := if mm.name = [] then s1 else { s1 with m := { s1.m with name := quoteDec mm.name 0 } }
  if mm.clientURLs = [] then s2 else
    { s2 with m := { s2.m with clientURLs := mm.clientURLs.map (quoteDec · 0) }, clientNil := false }

/-- **The optional members after the peer URLs, and the closing brace, decoded.** -/
theorem membership.memCont_tail (bs : List w8) (k g : Nat) (mm : apply.MemberM) (st : membership.MemSt)
    (h : bs.drop k = membership.encL mm ++ (membership.encN mm ++ (membership.encC mm ++ [W8 125])))
    (hn : st.clientNil = true) :
    membership.memCont bs (g + (if mm.clientURLs = [] then 0 else 1) + (if mm.name = [] then 0 else 1) +
      (if mm.isLearner then 1 else 0)) k st =
      some (membership.tailSt mm st, k + (membership.encL mm).length + (membership.encN mm).length +
        (membership.encC mm).length + 1) := by
  obtain ⟨dN, ZN, hNC, hdN⟩ := membership.encNC_head mm
  have hL : bs.drop k = (if mm.isLearner then go!",\"isLearner\":true" else []) ++ dN :: ZN := by
    rw [h, hNC]; rfl
  rw [membership.memCont_L _ mm.isLearner st hL hdN]
  have hN : bs.drop (k + (if mm.isLearner then go!",\"isLearner\":true" else []).length) =
      (if mm.name = [] then [] else go!",\"name\":" ++ jsonQuote mm.name) ++
        (membership.encC mm ++ [W8 125]) :=
    membership.drop_app (A := membership.encL mm) h
  rw [membership.memCont_N _ mm.name _ hN]
  have hC : bs.drop (k + (if mm.isLearner then go!",\"isLearner\":true" else []).length +
      (if mm.name = [] then [] else go!",\"name\":" ++ jsonQuote mm.name).length) =
      (if mm.clientURLs = [] then [] else go!",\"clientURLs\":" ++
        membership.jsonStrSlice false mm.clientURLs) ++ W8 125 :: [] :=
    membership.drop_app (A := membership.encN mm) hN
  rw [membership.memCont_C _ mm.clientURLs _ hC (by by_cases h1 : mm.isLearner <;> by_cases h2 : mm.name = [] <;> simp [h1, h2, hn])]
  have hE : bs.drop (k + (if mm.isLearner then go!",\"isLearner\":true" else []).length +
      (if mm.name = [] then [] else go!",\"name\":" ++ jsonQuote mm.name).length +
      (if mm.clientURLs = [] then [] else go!",\"clientURLs\":" ++
        membership.jsonStrSlice false mm.clientURLs).length) = W8 125 :: [] :=
    membership.drop_app (A := membership.encC mm) hC
  rw [membership.memCont_close _ hE]
  rfl

/-- A suffix by its prefix. -/
theorem membership.drop_eq {bs A X : List w8} {n : Nat} (h : bs = A ++ X) (hn : A.length = n) :
    bs.drop n = X := by
  subst h hn; simp

/-- The state after the id and the peer URLs of `memberEncB pn mm`, from `m0`. -/
def membership.encSt2 (m0 : apply.MemberM) (pn : Bool) (mm : apply.MemberM) : membership.MemSt :=
  ⟨{ m0 with id := mm.id, peerURLs := (membership.SRes.apply (if pn && decide (mm.peerURLs = []) then .null
      else .arr (mm.peerURLs.map (quoteDec · 0))) m0.peerURLs true).1 },
    (membership.SRes.apply (if pn && decide (mm.peerURLs = []) then .null
      else .arr (mm.peerURLs.map (quoteDec · 0))) m0.peerURLs true).2, true, false⟩

/-- **The decoder's run over `json.Marshal` of a member, from any initial member `m0`** (its URL lists
nil, as `memSt0` starts them): it ends, with `tailSt` of `encSt2`. -/
theorem membership.memRunT_encB_any (pn : Bool) (mm : apply.MemberM) (m0 : apply.MemberM) :
    membership.memRunT m0 (membership.memberEncB pn mm) =
      some (membership.tailSt mm (membership.encSt2 m0 pn mm)) := by
  obtain ⟨fId, fPeer, -, -, -⟩ := membership.memFieldOf_lits
  obtain ⟨pId, pPeer, -, -, -⟩ := membership.plain_lits
  have hsplit := membership.memberEncB_split pn mm
  generalize membership.memberEncB pn mm = bs at hsplit ⊢
  have h0 : bs.drop 0 = W8 123 :: (34#8 :: (go!"id\":" ++ (decU64 mm.id ++ (go!",\"peerURLs\":" ++
      (membership.encS pn mm ++ (membership.encL mm ++ (membership.encN mm ++ (membership.encC mm ++
        [W8 125])))))))) := by
    rw [List.drop_zero, hsplit]; rfl
  -- the member loop
  obtain ⟨d0, ds, hD⟩ : ∃ d0 ds, decU64 mm.id = d0 :: ds := by
    cases h : decU64 mm.id with
    | nil => rw [decU64_eq_decN] at h; exact absurd h (JsonScan.decN_ne_nil _)
    | cons d0 ds => exact ⟨d0, ds, rfl⟩
  have hd0 : spB d0 = false := by
    have : isDig d0 = true := JsonScan.decN_digits _ d0 (by rw [← decU64_eq_decN, hD]; simp)
    exact (JsonScan.isDig_ne d0 this).1
  have h1 : bs.drop 1 = membership.jquoted go!"id" ++ 58#8 :: d0 :: (ds ++ (go!",\"peerURLs\":" ++
      (membership.encS pn mm ++ (membership.encL mm ++ (membership.encN mm ++ (membership.encC mm ++
        [W8 125])))))) :=
    membership.drop_eq (A := [W8 123]) (by rw [hsplit, hD]; simp [membership.jquoted]) (by simp)
  have h6 : bs.drop (1 + (go!"id").length + 3) = decU64 mm.id ++ 44#8 :: (go!"\"peerURLs\":" ++
      (membership.encS pn mm ++ (membership.encL mm ++ (membership.encN mm ++ (membership.encC mm ++
        [W8 125]))))) :=
    membership.drop_eq (A := W8 123 :: go!"\"id\":") (by rw [hsplit]; simp) (by simp)
  obtain ⟨cS, YS, hS, hcS⟩ := membership.encS_head pn mm
  obtain ⟨dT, ZT, hT, hdT⟩ := membership.encLNC_head mm
  have hP : bs.drop (1 + (go!"id").length + 3 + (decU64 mm.id).length) = W8 44 ::
      (membership.jquoted go!"peerURLs" ++ 58#8 :: cS :: (YS ++ (membership.encL mm ++
        (membership.encN mm ++ (membership.encC mm ++ [W8 125]))))) :=
    membership.drop_eq (A := W8 123 :: go!"\"id\":" ++ decU64 mm.id)
      (by rw [hsplit, hS]; simp [membership.jquoted]) (by simp <;> omega)
  have hSv : bs.drop (1 + (go!"id").length + 3 + (decU64 mm.id).length + 1 + (go!"peerURLs").length + 3) =
      membership.encS pn mm ++ dT :: ZT :=
    membership.drop_eq (A := W8 123 :: go!"\"id\":" ++ decU64 mm.id ++ go!",\"peerURLs\":")
      (by rw [hsplit, ← hT]; simp) (by simp <;> omega)
  have hTL : bs.drop (1 + (go!"id").length + 3 + (decU64 mm.id).length + 1 + (go!"peerURLs").length + 3 +
      (membership.encS pn mm).length) = membership.encL mm ++ (membership.encN mm ++
        (membership.encC mm ++ [W8 125])) :=
    membership.drop_eq (A := W8 123 :: go!"\"id\":" ++ decU64 mm.id ++ go!",\"peerURLs\":" ++
      membership.encS pn mm) (by rw [hsplit]; simp) (by simp <;> omega)
  -- fuel
  have hlen : 4 ≤ bs.length := by rw [hsplit]; simp
  obtain ⟨g, hg⟩ : ∃ g, bs.length + 1 = g + (if mm.clientURLs = [] then 0 else 1) +
      (if mm.name = [] then 0 else 1) + (if mm.isLearner then 1 else 0) + 1 + 1 :=
    ⟨bs.length - 1 - ((if mm.clientURLs = [] then 0 else 1) + (if mm.name = [] then 0 else 1) +
      (if mm.isLearner then 1 else 0)), by split <;> split <;> split <;> omega⟩
  suffices hrun : ∃ kf, membership.memLoop bs (bs.length + 1) 1 (membership.memSt0 m0) =
      some (membership.tailSt mm (membership.encSt2 m0 pn mm), kf) by
    obtain ⟨kf, hkf⟩ := hrun
    unfold membership.memRunT membership.decMember
    rw [membership.jAt_at h0 (by decide)]
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), membership.jEmpty_at h0 (by decide), if_neg (by decide)]
    dsimp only
    rw [hkf]
    rfl
  -- the id
  have hm1 : membership.memMember bs (1 + (go!"id").length + 3) go!"id"
      (membership.memSt0 m0) =
      some (⟨{ m0 with id := mm.id }, true, true, false⟩,
        1 + (go!"id").length + 3 + (decU64 mm.id).length) := by
    unfold membership.memMember
    rw [fId]
    simp only [membership.memField]
    rw [membership.jUint_at mm.id h6 JsonScan.numEnd_comma]
    all_goals first | rfl | (simp [membership.w64_ne02, membership.memSt0]; done)
  -- the peer URLs
  have hm2 : membership.memMember bs
      (1 + (go!"id").length + 3 + (decU64 mm.id).length + 1 + (go!"peerURLs").length + 3) go!"peerURLs"
      ⟨{ m0 with id := mm.id }, true, true, false⟩ =
      some (membership.encSt2 m0 pn mm,
        1 + (go!"id").length + 3 + (decU64 mm.id).length + 1 + (go!"peerURLs").length + 3 +
          (membership.encS pn mm).length) := by
    unfold membership.memMember
    rw [fPeer]
    simp only [membership.memField]
    rw [membership.decStrs_at (pn && decide (mm.peerURLs = [])) mm.peerURLs hSv]
    all_goals first | rfl | (simp [membership.encSt2]; done)
  rw [hg, membership.memLoop_step (membership.jMem_at go!"id" h1 pId hd0) hm1,
    membership.memCont_member go!"peerURLs" hP pPeer hcS hm2,
    membership.memCont_tail bs _ g mm _ hTL rfl]
  exact ⟨_, rfl⟩

/-- **The decoder's run over `json.Marshal` of a member**, from a `Member{ID: id0}`. -/
theorem membership.memRunT_encB (pn : Bool) (mm : apply.MemberM) (id0 : w64) :
    membership.memRunT ⟨id0, [], false, [], [], true⟩ (membership.memberEncB pn mm) =
      some (membership.encSt pn mm) := by
  rw [membership.memRunT_encB_any]
  congr 1
  unfold membership.tailSt membership.encSt membership.encSt2
  cases hb : (pn && decide (mm.peerURLs = [])) with
  | true =>
    have hp : mm.peerURLs = [] := by simp at hb; exact hb.2
    by_cases h1 : mm.isLearner <;> by_cases h2 : mm.name = [] <;> by_cases h3 : mm.clientURLs = [] <;>
      simp [h1, h2, h3, hp, membership.quoteDec_nil, membership.SRes.apply]
  | false =>
    by_cases h1 : mm.isLearner <;> by_cases h2 : mm.name = [] <;> by_cases h3 : mm.clientURLs = [] <;>
      simp [h1, h2, h3, membership.quoteDec_nil, membership.SRes.apply]

/-- **`json.Marshal` of any member decodes back, without error**, to `encSt`. -/
theorem membership.memDecodeT_encB (pn : Bool) (mm : apply.MemberM) (id0 : w64) :
    membership.memDecodeT ⟨id0, [], false, [], [], true⟩ (membership.memberEncB pn mm) =
      some (membership.encSt pn mm) := by
  unfold membership.memDecodeT
  rw [if_pos (membership.memValid_encB pn mm), membership.memRunT_encB]
  rfl

/-- **Decoding `json.Marshal` of a member never gets stuck**, from any initial member. -/
theorem membership.memNoStuck_encB_any (m0 : apply.MemberM) (pn : Bool) (mm : apply.MemberM) :
    membership.memNoStuck m0 (membership.memberEncB pn mm) := by
  intro _
  rw [membership.memRunT_encB_any]
  rfl

/-- **Decoding `json.Marshal` of a member never gets stuck**, from a `Member{ID: id0}`
(`MustReadMembersFromBackend`'s initial member). -/
theorem membership.memNoStuck_encB (pn : Bool) (mm : apply.MemberM) (id0 : w64) :
    membership.memNoStuck ⟨id0, [], false, [], [], true⟩ (membership.memberEncB pn mm) :=
  membership.memNoStuck_encB_any _ pn mm

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **Decoding `json.Marshal` of a member never gets stuck**, from the zero `Member` (the initial
member of the `/members` slice route, `raftProto`'s `membersElemsOk`, #85). -/
theorem membership.memNoStuck_encB_zero [GooseExts] (pn : Bool) (mm : apply.MemberM) :
    membership.memNoStuck (membership.memberM0 (zero_val membership.Member)) (membership.memberEncB pn mm) :=
  membership.memNoStuck_encB_any _ pn mm

/-- **With valid UTF-8 strings, the decoded member is the member itself.** -/
theorem membership.encSt_m (pn : Bool) (mm : apply.MemberM) (hn : utf8Valid mm.name)
    (hp : ∀ u ∈ mm.peerURLs, utf8Valid u) (hc : ∀ u ∈ mm.clientURLs, utf8Valid u) :
    (membership.encSt pn mm).m = { mm with peerNil := true } := by
  have hmap : ∀ xs : List GoString, (∀ u ∈ xs, utf8Valid u) → xs.map (quoteDec · 0) = xs := by
    intro xs hx
    conv => rhs; rw [← List.map_id xs]
    exact List.map_congr_left (fun u hu => quoteDec_utf8_0 u (hx u hu))
  unfold membership.encSt
  rw [hmap _ hp, hmap _ hc, quoteDec_utf8_0 _ hn]

/-- **Equal encodings, equal ids and learner flags** (the statement of `apply.memberEnc_id_learner` at
`memberEnc mm := memberEncB mm.peerNil mm`, B3's packet item 3): two members `json.Marshal` writes
the same bytes for decode alike, whatever their strings. -/
theorem membership.memberEncB_id_learner (pa pb : Bool) (a b : apply.MemberM)
    (h : membership.memberEncB pa a = membership.memberEncB pb b) :
    a.id = b.id ∧ a.isLearner = b.isLearner := by
  have ha := membership.memRunT_encB pa a (W64 0)
  have hb := membership.memRunT_encB pb b (W64 0)
  rw [h, hb] at ha
  have := Option.some.inj ha
  have e1 := congrArg (fun s => s.m.id) this
  have e2 := congrArg (fun s => s.m.isLearner) this
  exact ⟨e1.symm, e2.symm⟩

end EtcdGrove
end Perennial

/-
**The compact JSON of a flat object, and the scanner on it**: an object's members as a list of keys and
values (`membership.JVal`: a number, a string, a boolean, `null`, an array of strings; no nested
objects), its bytes `membership.jobj`; the scanner accepts them as one value when the strings are plain
(`membership.scanL_jobj`) or, more generally, read through by its string loop, as what `json.Marshal`
writes for any string is (`membership.scanL_jobjQ`, `membership.quoteFrom_okQ`); and they determine the
members when plain (`membership.jobj_inj`). No Go type's: moved here (2026-12-22, for client/v3/naming's
`internal.Update`) from membership's `JsonDec`, `JsonRoundTrip` and `JsonMemberScan`, names and statements
unchanged. Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.QuoteRT
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Net.Proof.models_lab.jsoncodec.Scan.Steps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- A JSON member's value, in the decoded subset. -/
inductive membership.JVal where
  | num (n : Nat)
  | str (s : List w8)
  | bool (b : Bool)
  | null
  | arr (xs : List (List w8))

/-- A plain string's JSON: its bytes between quotes. -/
def membership.jquoted (s : List w8) : List w8 := 34#8 :: (s ++ [34#8])

/-- Plain strings' JSON, separated by `,`. -/
def membership.jstrs : List (List w8) → List w8
  | [] => []
  | [x] => membership.jquoted x
  | x :: xs => membership.jquoted x ++ 44#8 :: membership.jstrs xs

/-- A value's JSON. -/
def membership.JVal.json : membership.JVal → List w8
  | .num n => JsonScan.decN n
  | .str s => membership.jquoted s
  | .bool true => go!"true"
  | .bool false => go!"false"
  | .null => go!"null"
  | .arr xs => 91#8 :: (membership.jstrs xs ++ [93#8])

/-- An object's members' JSON (`"key":value`, separated by `,`). -/
def membership.jmembers : List (List w8 × membership.JVal) → List w8
  | [] => []
  | [(k, v)] => membership.jquoted k ++ 58#8 :: v.json
  | (k, v) :: ms => membership.jquoted k ++ 58#8 :: (v.json ++ 44#8 :: membership.jmembers ms)

/-- An object's JSON. -/
def membership.jobj (ms : List (List w8 × membership.JVal)) : List w8 :=
  123#8 :: (membership.jmembers ms ++ [125#8])

/-- Plain strings (`JsonScan.okB` bytes). -/
def membership.plainStr (s : List w8) : Prop := ∀ c ∈ s, JsonScan.okB c

open Classical in
theorem membership.jstrs_cons (x : List w8) (xs : List (List w8)) :
    membership.jstrs (x :: xs) =
      membership.jquoted x ++ (if xs = [] then [] else 44#8 :: membership.jstrs xs) := by
  cases xs <;> simp [membership.jstrs]

open Classical in
theorem membership.jmembers_cons (k : List w8) (v : membership.JVal)
    (ms : List (List w8 × membership.JVal)) :
    membership.jmembers ((k, v) :: ms) =
      membership.jquoted k ++ 58#8 :: (v.json ++ (if ms = [] then [] else 44#8 :: membership.jmembers ms)) := by
  cases ms <;> simp [membership.jmembers]

open JsonScan

/-! ## Values, tails -/

/-- Every string of the value is plain. -/
def membership.JVal.ok : membership.JVal → Prop
  | .str s => membership.plainStr s
  | .arr xs => ∀ x ∈ xs, membership.plainStr x
  | _ => True

/-- What may follow a value inside a container: after a number, a byte that ends it. -/
def membership.termOK : membership.JVal → List w8 → Prop
  | .num _, rest => ∃ c r, rest = c :: r ∧ numEnd c
  | _, _ => True

/-- The strings after the first, each after a `,`. -/
def membership.jstrsT : List (List w8) → List w8
  | [] => []
  | x :: xs => 44#8 :: (membership.jquoted x ++ membership.jstrsT xs)

/-- The members after the first, each after a `,`. -/
def membership.jmemT : List (List w8 × membership.JVal) → List w8
  | [] => []
  | (k, v) :: ms => 44#8 :: (membership.jquoted k ++ 58#8 :: (v.json ++ membership.jmemT ms))

theorem membership.jstrs_cons' (x : List w8) (xs : List (List w8)) :
    membership.jstrs (x :: xs) = membership.jquoted x ++ membership.jstrsT xs := by
  cases xs with
  | nil => simp [membership.jstrs, membership.jstrsT]
  | cons y ys =>
    rw [membership.jstrs]
    simp only [membership.jstrsT, List.append_cancel_left_eq, List.cons.injEq, true_and]
    exact membership.jstrs_cons' y ys
    simp

theorem membership.jmembers_cons' (k : List w8) (v : membership.JVal)
    (ms : List (List w8 × membership.JVal)) :
    membership.jmembers ((k, v) :: ms) =
      membership.jquoted k ++ 58#8 :: (v.json ++ membership.jmemT ms) := by
  cases ms with
  | nil => simp [membership.jmembers, membership.jmemT]
  | cons p ms =>
    obtain ⟨k', v'⟩ := p
    rw [membership.jmembers]
    simp only [membership.jmemT, List.append_cancel_left_eq, List.cons.injEq, true_and]
    exact membership.jmembers_cons' k' v' ms
    simp

theorem membership.jmemT_append (a b : List (List w8 × membership.JVal)) :
    membership.jmemT (a ++ b) = membership.jmemT a ++ membership.jmemT b := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨k, v⟩ := p; simp [membership.jmemT, ih]

/-! ## The scanner on a value -/

/-- The end of a container: done at the top, else after a value in the enclosing one. -/
def membership.closeR (stk0 rest : List w8) (j : Nat) (eof : Bool) : Nat × Nat :=
  if stk0 = [] then (0, j) else goL rest j stk0 1 false eof

theorem membership.str_elem (s rest : List w8) (hs : membership.plainStr s) (i : Nat)
    (stk : List w8) (eOK eof : Bool) (hstk : stk ≠ []) :
    goL (membership.jquoted s ++ rest) i stk 0 eOK eof =
      goL rest (i + s.length + 2) stk 1 false eof := by
  unfold membership.jquoted
  simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
  rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
  simp only [scalarL, ite_true, strL_full s _ hs]
  simp only [ne_eq, not_true_eq_false, ite_false, hstk]
  have e2 : (s ++ 34#8 :: rest).drop (i + 1 + s.length + 1 - i - 1) = rest := by
    rw [show i + 1 + s.length + 1 - i - 1 = s.length + 1 by omega]
    simp [List.drop_append]
  rw [e2]; congr 1; omega

theorem membership.arr_tail (xs : List (List w8)) (hxs : ∀ x ∈ xs, membership.plainStr x)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) :
    goL (membership.jstrsT xs ++ 93#8 :: rest) i (91#8 :: stk0) 1 false eof =
      membership.closeR stk0 rest (i + (membership.jstrsT xs).length + 1) eof := by
  induction xs generalizing i with
  | nil =>
    simp only [membership.jstrsT, List.nil_append]
    rw [goL_close1 (hc := Or.inl ⟨rfl, rfl⟩)]; simp [membership.closeR]
  | cons x xs ih =>
    simp only [membership.jstrsT, List.cons_append, List.append_assoc]
    rw [goL_comma]
    simp only [show (91#8 : w8) ≠ 123#8 by decide, ite_false]
    rw [membership.str_elem x _ (hxs x (by simp)) _ _ _ _ (by simp),
      ih (fun y hy => hxs y (by simp [hy]))]
    congr 1; simp [membership.jquoted]; omega

theorem membership.arr_head (xs : List (List w8)) (hxs : ∀ x ∈ xs, membership.plainStr x)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) :
    goL (membership.jstrs xs ++ 93#8 :: rest) i (91#8 :: stk0) 0 true eof =
      membership.closeR stk0 rest (i + (membership.jstrs xs).length + 1) eof := by
  cases xs with
  | nil => simp only [membership.jstrs, List.nil_append, goL_close0, membership.closeR]; simp
  | cons x xs =>
    rw [membership.jstrs_cons']
    simp only [List.append_assoc]
    rw [membership.str_elem x _ (hxs x (by simp)) _ _ _ _ (by simp),
      membership.arr_tail xs (fun y hy => hxs y (by simp [hy]))]
    congr 1; simp [membership.jquoted]; omega

theorem membership.json_true : (membership.JVal.bool true).json = [116#8, 114#8, 117#8, 101#8] := rfl
theorem membership.json_false :
    (membership.JVal.bool false).json = [102#8, 97#8, 108#8, 115#8, 101#8] := rfl
theorem membership.json_null : membership.JVal.null.json = [110#8, 117#8, 108#8, 108#8] := rfl

theorem membership.full_v (v : membership.JVal) (hv : v.ok) (rest : List w8) (i : Nat)
    (stk : List w8) (eOK eof : Bool) (hstk : stk ≠ []) (hd : stk.length < maxDepth)
    (ht : membership.termOK v rest) :
    goL (v.json ++ rest) i stk 0 eOK eof = goL rest (i + v.json.length) stk 1 false eof := by
  match v with
  | .num n =>
    obtain ⟨c, r, rfl, hc⟩ := ht
    obtain ⟨d, ds, hdn⟩ : ∃ d ds, decN n = d :: ds := by
      cases h : decN n with
      | nil => exact absurd h (decN_ne_nil n)
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hdd : isDig d = true := decN_digits n d (by rw [hdn]; simp)
    obtain ⟨hsp, h1, h2, h3, h34, -⟩ := isDig_ne d hdd
    have hnum := numL_full n c r hc i (eof && stk.isEmpty)
    simp only [membership.JVal.json]
    rw [hdn] at hnum ⊢
    simp only [List.cons_append]
    rw [goL_scalar (hs := hsp) (hc1 := h1) (hc2 := h2) (hc3 := h3)]
    simp only [scalarL, h34, hdd, or_true, ite_true, ite_false, ite_true]
    simp only [List.cons_append] at hnum
    rw [hnum]
    simp only [ne_eq, not_true_eq_false, ite_false, hstk]
    congr 1
    simp [List.drop_append]
  | .str s =>
    simp only [membership.JVal.json]
    rw [membership.str_elem s rest hv i stk eOK eof hstk]
    simp [membership.jquoted]; congr 1
  | .bool true =>
    rw [membership.json_true]
    simp only [List.cons_append, List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, isDig, hstk]
    rw [show i + 1 + 1 + 1 + 1 - i - 1 = 3 by omega, show i + 1 + 1 + 1 + 1 = i + 4 by omega]; rfl
  | .bool false =>
    rw [membership.json_false]
    simp only [List.cons_append, List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, isDig, hstk]
    rw [show i + 1 + 1 + 1 + 1 + 1 - i - 1 = 4 by omega, show i + 1 + 1 + 1 + 1 + 1 = i + 5 by omega]; rfl
  | .null =>
    rw [membership.json_null]
    simp only [List.cons_append, List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, isDig, hstk]
    rw [show i + 1 + 1 + 1 + 1 - i - 1 = 3 by omega, show i + 1 + 1 + 1 + 1 = i + 4 by omega]; rfl
  | .arr xs =>
    simp only [membership.JVal.json, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
    rw [goL_open (hc := by decide) (hd := hd)]
    simp only [show (91#8 : w8) ≠ 123#8 by decide, ite_false]
    rw [membership.arr_head xs hv rest (i + 1) stk eof]
    simp only [membership.closeR, hstk, ite_false]
    congr 1; simp; omega

/-- **The scanner on a value at the top**: one whole value, then anything that may follow it. -/
theorem membership.top_v (v : membership.JVal) (hv : v.ok) (rest : List w8) (i : Nat)
    (eOK eof : Bool) (ht : membership.termOK v rest) :
    goL (v.json ++ rest) i [] 0 eOK eof = (0, i + v.json.length) := by
  match v with
  | .num n =>
    obtain ⟨c, r, rfl, hc⟩ := ht
    simp only [membership.JVal.json]; exact goL_num_top n c r hc i eOK eof
  | .str s =>
    simp only [membership.JVal.json, membership.jquoted, List.cons_append, List.append_assoc,
      List.singleton_append, List.nil_append]
    rw [goL_str_top s rest hv i eOK eof]; simp; omega
  | .bool true =>
    rw [membership.json_true]
    simp only [List.cons_append, List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, isDig]
  | .bool false =>
    rw [membership.json_false]
    simp only [List.cons_append, List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, isDig]
  | .null =>
    rw [membership.json_null]
    simp only [List.cons_append, List.nil_append]
    rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
    simp [scalarL, litL, isDig]
  | .arr xs =>
    simp only [membership.JVal.json, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
    rw [goL_open (hc := by decide) (hd := by decide)]
    simp only [show (91#8 : w8) ≠ 123#8 by decide, ite_false]
    rw [membership.arr_head xs hv rest (i + 1) [] eof]
    simp only [membership.closeR, ite_true]
    congr 1; simp; omega

/-! ## The scanner on an object -/

/-- Every key and value of the object is plain. -/
def membership.msOk (ms : List (List w8 × membership.JVal)) : Prop :=
  ∀ p ∈ ms, membership.plainStr p.1 ∧ p.2.ok

theorem membership.termOK_memT (v : membership.JVal) (ms : List (List w8 × membership.JVal))
    (rest : List w8) : membership.termOK v (membership.jmemT ms ++ 125#8 :: rest) := by
  cases v <;> simp only [membership.termOK]
  cases ms with
  | nil => exact ⟨_, _, rfl, numEnd_rb⟩
  | cons p ms => obtain ⟨k, v⟩ := p; exact ⟨_, _, rfl, numEnd_comma⟩

theorem membership.goL_member (k rest : List w8) (hk : membership.plainStr k) (i : Nat)
    (stk : List w8) (eOK eof : Bool) :
    goL (membership.jquoted k ++ 58#8 :: rest) i stk 2 eOK eof =
      goL rest (i + k.length + 3) stk 0 false eof := by
  simp only [membership.jquoted, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
  rw [goL_key]
  simp only [strL_full k _ hk]
  simp only [ne_eq, not_true_eq_false, ite_false]
  have e2 : (k ++ 34#8 :: 58#8 :: rest).drop (i + 1 + k.length + 1 - i - 1) = 58#8 :: rest := by
    rw [show i + 1 + k.length + 1 - i - 1 = k.length + 1 by omega]
    simp [List.drop_append]
  rw [e2, goL_colon]
  congr 1; omega

theorem membership.mem_tail (ms : List (List w8 × membership.JVal)) (hms : membership.msOk ms)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) (hd : stk0.length + 1 < maxDepth) :
    goL (membership.jmemT ms ++ 125#8 :: rest) i (123#8 :: stk0) 1 false eof =
      membership.closeR stk0 rest (i + (membership.jmemT ms).length + 1) eof := by
  induction ms generalizing i with
  | nil =>
    simp only [membership.jmemT, List.nil_append]
    rw [goL_close1 (hc := Or.inr ⟨rfl, rfl⟩)]; simp [membership.closeR]
  | cons p ms ih =>
    obtain ⟨k, v⟩ := p
    have h0 := hms (k, v) (by simp)
    simp only [membership.jmemT, List.cons_append, List.append_assoc]
    rw [goL_comma]
    simp only [ite_true]
    rw [membership.goL_member k _ h0.1,
      membership.full_v v h0.2 _ _ _ _ _ (by simp) (by simpa using hd)
        (membership.termOK_memT v ms rest),
      ih (fun q hq => hms q (by simp [hq]))]
    congr 1; simp [membership.jquoted]; omega

theorem membership.mem_head (ms : List (List w8 × membership.JVal)) (hms : membership.msOk ms)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) (hd : stk0.length + 1 < maxDepth) :
    goL (membership.jmembers ms ++ 125#8 :: rest) i (123#8 :: stk0) 2 true eof =
      membership.closeR stk0 rest (i + (membership.jmembers ms).length + 1) eof := by
  cases ms with
  | nil => simp only [membership.jmembers, List.nil_append, goL_close2, membership.closeR]; simp
  | cons p ms =>
    obtain ⟨k, v⟩ := p
    have h0 := hms (k, v) (by simp)
    rw [membership.jmembers_cons']
    simp only [List.append_assoc, List.cons_append]
    rw [membership.goL_member k _ h0.1,
      membership.full_v v h0.2 _ _ _ _ _ (by simp) (by simpa using hd)
        (membership.termOK_memT v ms rest),
      membership.mem_tail ms (fun q hq => hms q (by simp [hq])) rest _ stk0 eof hd]
    congr 1; simp [membership.jquoted]; omega

/-- **The scanner accepts the JSON of an object of plain keys and values**, as one value. -/
theorem membership.scanL_jobj (ms : List (List w8 × membership.JVal)) (hms : membership.msOk ms) :
    scanL (membership.jobj ms) true = (0, (membership.jobj ms).length) := by
  unfold scanL membership.jobj
  rw [goL_open (hc := by decide) (hd := by decide)]
  simp only [ite_true]
  rw [membership.mem_head ms hms [] 1 [] true (by decide)]
  simp [membership.closeR]; omega

/-! ## Injectivity -/

theorem membership.decN_length (n : Nat) :
    (n < 10 → (decN n).length = 1) ∧ (10 ≤ n → 2 ≤ (decN n).length) := by
  constructor
  · intro h; rw [decN_eq]; simp [h]
  · intro h; rw [decN_eq]; simp [show ¬ n < 10 by omega]
    have := decN_ne_nil (n / 10)
    cases hh : decN (n / 10) with
    | nil => exact absurd hh this
    | cons _ _ => simp

theorem membership.ofNat48_inj (a b : Nat) (ha : a < 10) (hb : b < 10)
    (h : BitVec.ofNat 8 (48 + a) = BitVec.ofNat 8 (48 + b)) : a = b := by
  have := congrArg BitVec.toNat h
  simp at this
  omega

theorem membership.decN_inj (a b : Nat) (h : decN a = decN b) : a = b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    have la := membership.decN_length a
    have lb := membership.decN_length b
    by_cases ha : a < 10 <;> by_cases hb : b < 10
    · rw [decN_eq a, decN_eq b] at h; simp [ha, hb] at h
      exact membership.ofNat48_inj a b ha hb h
    · have := la.1 ha; have := lb.2 (by omega); rw [h] at *; omega
    · have := la.2 (by omega); have := lb.1 hb; rw [h] at *; omega
    · rw [decN_eq a, decN_eq b] at h; simp only [ha, hb, ite_false] at h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have e1 := ih (a / 10) (by omega) (b / 10) h1
      simp at h2
      have e2 := membership.ofNat48_inj (a % 10) (b % 10) (by omega) (by omega) (by simpa using h2)
      omega

theorem membership.split_q (k k' Z Z' : List w8) (hk : membership.plainStr k)
    (hk' : membership.plainStr k') (h : k ++ 34#8 :: Z = k' ++ 34#8 :: Z') : k = k' ∧ Z = Z' := by
  induction k generalizing k' with
  | nil =>
    cases k' with
    | nil => simpa using h
    | cons c k' =>
      simp at h; exact absurd h.1.symm (okB_ne_q (hk' c (by simp)))
  | cons c k ih =>
    cases k' with
    | nil => simp at h; exact absurd h.1 (okB_ne_q (hk c (by simp)))
    | cons c' k' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2⟩ := ih k' (fun x hx => hk x (by simp [hx])) (fun x hx => hk' x (by simp [hx])) h
      exact ⟨by rw [h1], h2⟩

theorem membership.split_v (v w : membership.JVal) (X X' : List w8) (hv : v.ok) (hw : w.ok)
    (tv : membership.termOK v X) (tw : membership.termOK w X') (h : v.json ++ X = w.json ++ X') :
    v.json = w.json ∧ X = X' := by
  have e1 := membership.top_v v hv X 0 false true tv
  have e2 := membership.top_v w hw X' 0 false true tw
  rw [h, e2] at e1
  simp at e1
  exact List.append_inj h e1.symm

theorem membership.jstrsT_inj (xs ys : List (List w8)) (hx : ∀ x ∈ xs, membership.plainStr x)
    (hy : ∀ y ∈ ys, membership.plainStr y) (h : membership.jstrsT xs = membership.jstrsT ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => simp [membership.jstrsT] at h
  | cons x xs ih => cases ys with
    | nil => simp [membership.jstrsT] at h
    | cons y ys =>
      simp only [membership.jstrsT, membership.jquoted, List.cons.injEq, true_and,
        List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] at h
      obtain ⟨rfl, h2⟩ := membership.split_q _ _ _ _ (hx x (by simp)) (hy y (by simp)) h
      rw [ih ys (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) h2]

theorem membership.jstrs_inj (xs ys : List (List w8)) (hx : ∀ x ∈ xs, membership.plainStr x)
    (hy : ∀ y ∈ ys, membership.plainStr y) (h : membership.jstrs xs = membership.jstrs ys) :
    xs = ys := by
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => rw [membership.jstrs_cons'] at h; simp [membership.jstrs, membership.jquoted] at h
  | cons x xs => cases ys with
    | nil => rw [membership.jstrs_cons'] at h; simp [membership.jstrs, membership.jquoted] at h
    | cons y ys =>
      have : membership.jstrsT (x :: xs) = membership.jstrsT (y :: ys) := by
        simp only [membership.jstrsT]; rw [← membership.jstrs_cons', ← membership.jstrs_cons', h]
      exact membership.jstrsT_inj _ _ hx hy this

theorem membership.json_inj (v w : membership.JVal) (hv : v.ok) (hw : w.ok)
    (h : v.json = w.json) : v = w := by
  have hd : ∀ n, ∃ c r, decN n = c :: r ∧ isDig c = true := by
    intro n
    cases e : decN n with
    | nil => exact absurd e (decN_ne_nil n)
    | cons c r => exact ⟨c, r, rfl, decN_digits n c (by rw [e]; simp)⟩
  cases v with
  | num a =>
    cases w with
    | num b => simp only [membership.JVal.json] at h; rw [membership.decN_inj a b h]
    | _ =>
      exfalso
      obtain ⟨c, r, hc, hdc⟩ := hd a
      simp only [membership.JVal.json, hc] at h
      first
        | (cases ‹Bool› <;> simp [membership.JVal.json] at h <;> (obtain ⟨rfl, -⟩ := h; revert hdc; decide))
        | (simp [membership.jquoted] at h; obtain ⟨rfl, -⟩ := h; revert hdc; decide)
        | (simp at h; obtain ⟨rfl, -⟩ := h; revert hdc; decide)
  | str a =>
    cases w with
    | str b => simp [membership.JVal.json, membership.jquoted] at h; rw [h]
    | num b =>
      exfalso; obtain ⟨c, r, hc, hdc⟩ := hd b
      simp [membership.JVal.json, membership.jquoted, hc] at h; obtain ⟨rfl, -⟩ := h; revert hdc; decide
    | bool b => cases b <;> simp [membership.JVal.json, membership.jquoted] at h
    | _ => simp [membership.JVal.json, membership.jquoted] at h
  | bool a =>
    cases w with
    | num b =>
      exfalso; obtain ⟨c, r, hc, hdc⟩ := hd b
      cases a <;> simp [membership.JVal.json, hc] at h <;> (obtain ⟨rfl, -⟩ := h; revert hdc; decide)
    | bool b => cases a <;> cases b <;> simp [membership.JVal.json] at h ⊢
    | _ => cases a <;> simp [membership.JVal.json, membership.jquoted] at h
  | null =>
    cases w with
    | num b =>
      exfalso; obtain ⟨c, r, hc, hdc⟩ := hd b
      simp [membership.JVal.json, hc] at h; obtain ⟨rfl, -⟩ := h; revert hdc; decide
    | bool b => cases b <;> simp [membership.JVal.json] at h
    | null => rfl
    | _ => simp [membership.JVal.json, membership.jquoted] at h
  | arr a =>
    cases w with
    | arr b =>
      simp [membership.JVal.json] at h
      rw [membership.jstrs_inj a b hv hw h]
    | num b =>
      exfalso; obtain ⟨c, r, hc, hdc⟩ := hd b
      simp [membership.JVal.json, hc] at h; obtain ⟨rfl, -⟩ := h; revert hdc; decide
    | bool b => cases b <;> simp [membership.JVal.json] at h
    | _ => simp [membership.JVal.json, membership.jquoted] at h

theorem membership.jmemT_inj (a b : List (List w8 × membership.JVal)) (ha : membership.msOk a)
    (hb : membership.msOk b) (h : membership.jmemT a ++ [125#8] = membership.jmemT b ++ [125#8]) :
    a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons p b => obtain ⟨k, v⟩ := p; simp [membership.jmemT] at h
  | cons p a ih => cases b with
    | nil => obtain ⟨k, v⟩ := p; simp [membership.jmemT] at h
    | cons q b =>
      obtain ⟨k, v⟩ := p
      obtain ⟨k', v'⟩ := q
      have h0 := ha (k, v) (by simp)
      have h0' := hb (k', v') (by simp)
      simp only [membership.jmemT, membership.jquoted, List.cons_append, List.append_assoc,
        List.singleton_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h3⟩ := membership.split_q _ _ _ _ h0.1 h0'.1 h
      have h' : v.json ++ (membership.jmemT a ++ [125#8]) =
          v'.json ++ (membership.jmemT b ++ [125#8]) := by simpa using h3
      obtain ⟨h1, h2⟩ := membership.split_v v v' _ _ h0.2 h0'.2
        (membership.termOK_memT v a []) (membership.termOK_memT v' b []) h'
      rw [membership.json_inj v v' h0.2 h0'.2 h1,
        ih b (fun r hr => ha r (by simp [hr])) (fun r hr => hb r (by simp [hr])) h2]

/-- **The JSON of objects of plain keys and values is injective.** -/
theorem membership.jobj_inj (a b : List (List w8 × membership.JVal)) (ha : membership.msOk a)
    (hb : membership.msOk b) (h : membership.jobj a = membership.jobj b) : a = b := by
  unfold membership.jobj at h
  simp only [List.cons.injEq, true_and] at h
  cases a with
  | nil => cases b with
    | nil => rfl
    | cons q b =>
      obtain ⟨k', v'⟩ := q
      rw [membership.jmembers_cons'] at h; simp [membership.jmembers, membership.jquoted] at h
  | cons p a => cases b with
    | nil =>
      obtain ⟨k, v⟩ := p
      rw [membership.jmembers_cons'] at h; simp [membership.jmembers, membership.jquoted] at h
    | cons q b =>
      obtain ⟨k, v⟩ := p
      obtain ⟨k', v'⟩ := q
      apply membership.jmemT_inj _ _ ha hb
      simp only [membership.jmemT, List.cons_append]
      rw [← membership.jmembers_cons', ← membership.jmembers_cons', h]

/-! ## Strings the scanner reads through (`json.Marshal`'s) -/

/-- The scanner's string loop reads `s` through to the quote after it. -/
def membership.strOkQ (s : List w8) : Prop :=
  ∀ rest j, strL (s ++ 34#8 :: rest) j = (0, j + s.length + 1)

theorem membership.quoteFrom_okQ (s : List w8) : membership.strOkQ (models_lab.jsoncodec.quoteFrom s 0) :=
  fun rest j => models_lab.jsoncodec.strL_jsonQuote s rest j

/-- Every string of the value is read through by the string loop. -/
def membership.JVal.okQ : membership.JVal → Prop
  | .str s => membership.strOkQ s
  | .arr xs => ∀ x ∈ xs, membership.strOkQ x
  | _ => True

theorem membership.str_elemQ (s rest : List w8) (hs : membership.strOkQ s) (i : Nat)
    (stk : List w8) (eOK eof : Bool) (hstk : stk ≠ []) :
    goL (membership.jquoted s ++ rest) i stk 0 eOK eof =
      goL rest (i + s.length + 2) stk 1 false eof := by
  unfold membership.jquoted
  simp only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
  rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
  simp only [scalarL, ite_true, hs rest (i + 1)]
  simp only [ne_eq, not_true_eq_false, ite_false, hstk]
  have e2 : (s ++ 34#8 :: rest).drop (i + 1 + s.length + 1 - i - 1) = rest := by
    rw [show i + 1 + s.length + 1 - i - 1 = s.length + 1 by omega]
    simp [List.drop_append]
  rw [e2]; congr 1; omega

theorem membership.arr_tailQ (xs : List (List w8)) (hxs : ∀ x ∈ xs, membership.strOkQ x)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) :
    goL (membership.jstrsT xs ++ 93#8 :: rest) i (91#8 :: stk0) 1 false eof =
      membership.closeR stk0 rest (i + (membership.jstrsT xs).length + 1) eof := by
  induction xs generalizing i with
  | nil =>
    simp only [membership.jstrsT, List.nil_append]
    rw [goL_close1 (hc := Or.inl ⟨rfl, rfl⟩)]; simp [membership.closeR]
  | cons x xs ih =>
    simp only [membership.jstrsT, List.cons_append, List.append_assoc]
    rw [goL_comma]
    simp only [show (91#8 : w8) ≠ 123#8 by decide, ite_false]
    rw [membership.str_elemQ x _ (hxs x (by simp)) _ _ _ _ (by simp),
      ih (fun y hy => hxs y (by simp [hy]))]
    congr 1; simp [membership.jquoted]; omega

theorem membership.arr_headQ (xs : List (List w8)) (hxs : ∀ x ∈ xs, membership.strOkQ x)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) :
    goL (membership.jstrs xs ++ 93#8 :: rest) i (91#8 :: stk0) 0 true eof =
      membership.closeR stk0 rest (i + (membership.jstrs xs).length + 1) eof := by
  cases xs with
  | nil => simp only [membership.jstrs, List.nil_append, goL_close0, membership.closeR]; simp
  | cons x xs =>
    rw [membership.jstrs_cons']
    simp only [List.append_assoc]
    rw [membership.str_elemQ x _ (hxs x (by simp)) _ _ _ _ (by simp),
      membership.arr_tailQ xs (fun y hy => hxs y (by simp [hy]))]
    congr 1; simp [membership.jquoted]; omega

theorem membership.full_vQ (v : membership.JVal) (hv : v.okQ) (rest : List w8) (i : Nat)
    (stk : List w8) (eOK eof : Bool) (hstk : stk ≠ []) (hd : stk.length < maxDepth)
    (ht : membership.termOK v rest) :
    goL (v.json ++ rest) i stk 0 eOK eof = goL rest (i + v.json.length) stk 1 false eof := by
  match v with
  | .str s =>
    simp only [membership.JVal.json]
    rw [membership.str_elemQ s rest hv i stk eOK eof hstk]
    simp [membership.jquoted]; congr 1
  | .arr xs =>
    simp only [membership.JVal.json, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
    rw [goL_open (hc := by decide) (hd := hd)]
    simp only [show (91#8 : w8) ≠ 123#8 by decide, ite_false]
    rw [membership.arr_headQ xs hv rest (i + 1) stk eof]
    simp only [membership.closeR, hstk, ite_false]
    congr 1; simp; omega
  | .num n => exact membership.full_v (.num n) trivial rest i stk eOK eof hstk hd ht
  | .bool b => exact membership.full_v (.bool b) trivial rest i stk eOK eof hstk hd ht
  | .null => exact membership.full_v .null trivial rest i stk eOK eof hstk hd ht

/-- Every key of the object is plain, and every value's strings are read through. -/
def membership.msOkQ (ms : List (List w8 × membership.JVal)) : Prop :=
  ∀ p ∈ ms, membership.plainStr p.1 ∧ p.2.okQ

theorem membership.mem_tailQ (ms : List (List w8 × membership.JVal)) (hms : membership.msOkQ ms)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) (hd : stk0.length + 1 < maxDepth) :
    goL (membership.jmemT ms ++ 125#8 :: rest) i (123#8 :: stk0) 1 false eof =
      membership.closeR stk0 rest (i + (membership.jmemT ms).length + 1) eof := by
  induction ms generalizing i with
  | nil =>
    simp only [membership.jmemT, List.nil_append]
    rw [goL_close1 (hc := Or.inr ⟨rfl, rfl⟩)]; simp [membership.closeR]
  | cons p ms ih =>
    obtain ⟨k, v⟩ := p
    have h0 := hms (k, v) (by simp)
    simp only [membership.jmemT, List.cons_append, List.append_assoc]
    rw [goL_comma]
    simp only [ite_true]
    rw [membership.goL_member k _ h0.1,
      membership.full_vQ v h0.2 _ _ _ _ _ (by simp) (by simpa using hd)
        (membership.termOK_memT v ms rest),
      ih (fun q hq => hms q (by simp [hq]))]
    congr 1; simp [membership.jquoted]; omega

theorem membership.mem_headQ (ms : List (List w8 × membership.JVal)) (hms : membership.msOkQ ms)
    (rest : List w8) (i : Nat) (stk0 : List w8) (eof : Bool) (hd : stk0.length + 1 < maxDepth) :
    goL (membership.jmembers ms ++ 125#8 :: rest) i (123#8 :: stk0) 2 true eof =
      membership.closeR stk0 rest (i + (membership.jmembers ms).length + 1) eof := by
  cases ms with
  | nil => simp only [membership.jmembers, List.nil_append, goL_close2, membership.closeR]; simp
  | cons p ms =>
    obtain ⟨k, v⟩ := p
    have h0 := hms (k, v) (by simp)
    rw [membership.jmembers_cons']
    simp only [List.append_assoc, List.cons_append]
    rw [membership.goL_member k _ h0.1,
      membership.full_vQ v h0.2 _ _ _ _ _ (by simp) (by simpa using hd)
        (membership.termOK_memT v ms rest),
      membership.mem_tailQ ms (fun q hq => hms q (by simp [hq])) rest _ stk0 eof hd]
    congr 1; simp [membership.jquoted]; omega

/-- **The scanner accepts the JSON of an object of plain keys and read-through strings**, as one value. -/
theorem membership.scanL_jobjQ (ms : List (List w8 × membership.JVal)) (hms : membership.msOkQ ms) :
    scanL (membership.jobj ms) true = (0, (membership.jobj ms).length) := by
  unfold scanL membership.jobj
  rw [goL_open (hc := by decide) (hd := by decide)]
  simp only [ite_true]
  rw [membership.mem_headQ ms hms [] 1 [] true (by decide)]
  simp [membership.closeR]; omega

end EtcdGrove
end Perennial

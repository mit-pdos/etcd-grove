/-
**The scanner accepts `json.Marshal` of any member** (member-rt, 2026-12-04, R2 of `notes/recover-proof.md`,
"Next session"): `membership.memValid (memberEncB pn mm)` for every member, whatever its strings
(`membership.memValid_encB`). The scanner lemmas of `JsonRoundTrip.lean` (`full_v`, `mem_head`,
`scanL_jobj`), over values whose strings the scanner's string loop reads through (`strOkQ`: the bytes
`quoteFrom` writes, `JsonQuoteRT.lean`) instead of plain ones; `memberEncB pn mm` is the object of
`memberMsQ pn mm`. Pure.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonRoundTrip
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberEnc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonQuoteRT

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open JsonScan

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

/-! ## `memberEncB` as an object -/

/-- The members `json.Marshal` writes for a member (`memberEncB`). -/
def membership.memberMsQ (pn : Bool) (mm : apply.MemberM) : List (List w8 × membership.JVal) :=
  [(go!"id", .num mm.id.toNat),
   (go!"peerURLs", if pn && decide (mm.peerURLs = []) then .null
      else .arr (mm.peerURLs.map (models_lab.jsoncodec.quoteFrom · 0)))] ++
  (if mm.isLearner then [(go!"isLearner", .bool true)] else []) ++
  (if mm.name = [] then [] else [(go!"name", .str (models_lab.jsoncodec.quoteFrom mm.name 0))]) ++
  (if mm.clientURLs = [] then [] else
    [(go!"clientURLs", .arr (mm.clientURLs.map (models_lab.jsoncodec.quoteFrom · 0)))])

theorem membership.jsonStrs_eq : ∀ xs : List GoString,
    membership.jsonStrs xs = membership.jstrs (xs.map (models_lab.jsoncodec.quoteFrom · 0))
  | [] => rfl
  | [x] => by simp [membership.jsonStrs, membership.jstrs, models_lab.jsoncodec.jsonQuote, membership.jquoted]
  | x :: y :: ys => by
    have ih := membership.jsonStrs_eq (y :: ys)
    rw [List.map_cons] at ih
    rw [membership.jsonStrs, List.map_cons, List.map_cons, membership.jstrs, ih]
    all_goals simp [models_lab.jsoncodec.jsonQuote, membership.jquoted]

theorem membership.memberEncB_eq_jobj (pn : Bool) (mm : apply.MemberM) :
    membership.memberEncB pn mm = membership.jobj (membership.memberMsQ pn mm) := by
  unfold membership.memberEncB membership.jobj membership.memberMsQ
  simp only [List.cons_append, List.nil_append, List.singleton_append]
  rw [membership.jmembers_cons']
  simp only [membership.jmemT, membership.jmemT_append]
  have hq : ∀ x : List w8, models_lab.jsoncodec.jsonQuote x =
      membership.jquoted (models_lab.jsoncodec.quoteFrom x 0) := by
    intro x; simp [models_lab.jsoncodec.jsonQuote, membership.jquoted]
  have hsl : ∀ (b : Bool) (xs : List GoString), membership.jsonStrSlice b xs =
      (if b then membership.JVal.null else
        membership.JVal.arr (xs.map (models_lab.jsoncodec.quoteFrom · 0))).json := by
    intro b xs
    cases b
    · simp [membership.jsonStrSlice, membership.JVal.json, membership.jsonStrs_eq]
    · simp [membership.jsonStrSlice, membership.JVal.json]
  rw [hsl, models_lab.jsoncodec.decU64_eq_decN]
  by_cases h1 : mm.isLearner <;> by_cases h2 : mm.name = [] <;> by_cases h3 : mm.clientURLs = [] <;>
    simp [h1, h2, h3, membership.jmemT, membership.JVal.json, membership.jquoted, hq, hsl] <;> decide

theorem membership.memberMsQ_ok (pn : Bool) (mm : apply.MemberM) :
    membership.msOkQ (membership.memberMsQ pn mm) := by
  have hstr : ∀ xs : List GoString,
      ∀ x ∈ xs.map (models_lab.jsoncodec.quoteFrom · 0), membership.strOkQ x := by
    intro xs x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact membership.quoteFrom_okQ y
  intro p hp
  unfold membership.memberMsQ at hp
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with ((⟨rfl | rfl⟩ | hp) | hp) | hp
  · exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, trivial⟩
  · refine ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, ?_⟩
    split
    · trivial
    · exact hstr _
  · split at hp
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
      exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, trivial⟩
    · cases hp
  · split at hp
    · cases hp
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
      exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, membership.quoteFrom_okQ _⟩
  · split at hp
    · cases hp
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp
      exact ⟨by unfold membership.plainStr JsonScan.okB; dsimp only; decide, hstr _⟩

/-- **The scanner takes `json.Marshal` of any member whole**: `Valid` accepts it. -/
theorem membership.scanL_encB (pn : Bool) (mm : apply.MemberM) :
    scanL (membership.memberEncB pn mm) true = (0, (membership.memberEncB pn mm).length) := by
  rw [membership.memberEncB_eq_jobj]
  exact membership.scanL_jobjQ _ (membership.memberMsQ_ok pn mm)

theorem membership.memValid_encB (pn : Bool) (mm : apply.MemberM) :
    membership.memValid (membership.memberEncB pn mm) := by
  have h := membership.scanL_encB pn mm
  unfold membership.memValid JsonScan.scanF
  rw [h]
  refine ⟨rfl, ?_⟩
  unfold JsonScan.skipEnd
  simp

end EtcdGrove
end Perennial

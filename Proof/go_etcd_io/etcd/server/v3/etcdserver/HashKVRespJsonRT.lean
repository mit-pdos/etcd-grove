/-
**The handler's `HashKVResponse` JSON, decoded back** (#99, helper "http", 2026-12-19): pure lemmas over the
bytes `hkvJson x` (`JsonEncHashKV.lean`). `hkvJson_validL`: they are one valid JSON value (the scanner of
`jsoncodec.Valid`); `hrDec_hkvJson`: the generated decoder (`etcdserverpb.hrDec`, `JsonDecHashKVResp.lean`)
from a zero `HashKVResponse` succeeds with no error, a header (allocated: `some`) whose `Revision` is
`x.cur`, and `x`'s `Hash`, `CompactRevision`, `HashRevision`.

Both walk an object of plain keys (`hkvJObj`) generically, its values given by a predicate on their
bytes: the scanner (`goL_obj`) over numbers (`decI64`, `decN`) and, one level down, objects of numbers;
the decoder (`objDec_jobj`) with each member's step given as a hypothesis. The positional lemmas are
membership's (`JsonMemberRT.lean`: `jAt_at`, `jMem_at`, ..., whose `membership.jAt`, ... are `dAt`, ...
by definition). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVJsonRT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberRT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonRoundTrip
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKVResp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec JsonScan

namespace hkvR

variable [GooseExts]

/-! ## The scanner -/

/-- Bytes of a number `AppendInt`/`AppendUint` writes. -/
def numV (v : List w8) : Prop := (∃ x : w64, v = decI64 x) ∨ (∃ n : Nat, v = decN n)

/-- The end of a container: done at the top, else after a value in the enclosing one. -/
def closeR (stk rest : List w8) (j : Nat) (eof : Bool) : Nat × Nat :=
  if stk = [] then (0, j) else goL rest j stk 1 false eof

/-- What follows a value inside an object: a `,` or the `}`. -/
def sepOk (c : w8) : Prop := c = 44#8 ∨ c = 125#8

theorem sepOk_numEnd {c : w8} (h : sepOk c) : numEnd c := by
  rcases h with rfl | rfl
  · exact numEnd_comma
  · exact numEnd_rb

/-- A value accepted by the scanner inside a container, followed by `,` or `}`. -/
def valScan (d : Nat) (V : List w8 → Prop) : Prop :=
  ∀ v, V v → ∀ (c : w8) (r : List w8) (i : Nat) (stk : List w8) (eOK eof : Bool),
    stk ≠ [] → stk.length + d < maxDepth → sepOk c →
    goL (v ++ c :: r) i stk 0 eOK eof = goL (c :: r) (i + v.length) stk 1 false eof

theorem num_scan (d : Nat) : valScan d numV := by
  intro v hv c r i stk eOK eof hstk hd hc
  have hne := sepOk_numEnd hc
  rcases hv with ⟨x, rfl⟩ | ⟨n, rfl⟩
  · by_cases hx : sint.Z x < 0
    · rw [hkvJ.decI64_neg x hx]
      have hm : uint.nat (-x) ≠ 0 := by have := hkvJ.uint_neg_of_neg x hx; omega
      have hnum := hkvJ.numL_neg (uint.nat (-x)) hm c r hne i (eof && stk.isEmpty)
      simp only [List.cons_append]
      rw [goL_scalar (hs := by decide) (hc1 := by decide) (hc2 := by decide) (hc3 := by decide)]
      simp only [scalarL, show ¬ ((W8 45 : w8) = 34#8) by decide, if_false,
        show (W8 45 : w8) = 45#8 from rfl, true_or, if_true]
      simp only [List.cons_append, show (W8 45 : w8) = 45#8 from rfl] at hnum
      simp only [show ¬ ((45#8 : w8) = 34#8) by decide, ite_false, hnum]
      simp only [ne_eq, not_true_eq_false, ite_false, hstk]
      have e2 : (decN (uint.nat (-x)) ++ c :: r).drop (i + 1 + (decN (uint.nat (-x))).length - i - 1)
          = c :: r := by
        rw [show i + 1 + (decN (uint.nat (-x))).length - i - 1 = (decN (uint.nat (-x))).length by omega]
        simp
      rw [e2]
      congr 1
      simp; omega
    · rw [hkvJ.decI64_nonneg x (by omega)]
      exact membership.full_v (.num (uint.nat x)) trivial (c :: r) i stk eOK eof hstk (by omega)
        ⟨c, r, rfl, hne⟩
  · exact membership.full_v (.num n) trivial (c :: r) i stk eOK eof hstk (by omega) ⟨c, r, rfl, hne⟩

/-- Every key plain, every value of kind `V`. -/
def msOk (V : List w8 → Prop) (ms : List (List w8 × List w8)) : Prop :=
  ∀ m ∈ ms, membership.plainStr m.1 ∧ V m.2

theorem member_eq (k v rest : List w8) :
    hkvJMember k v ++ rest = membership.jquoted k ++ 58#8 :: (v ++ rest) := by
  simp [hkvJMember, membership.jquoted]

theorem fields_cons_false (m : List w8 × List w8) (ms : List (List w8 × List w8)) :
    hkvJFields false (m :: ms) = 44#8 :: (hkvJMember m.1 m.2 ++ hkvJFields false ms) := by
  simp [hkvJFields]

theorem fields_cons_true (m : List w8 × List w8) (ms : List (List w8 × List w8)) :
    hkvJFields true (m :: ms) = hkvJMember m.1 m.2 ++ hkvJFields false ms := by
  simp [hkvJFields]

theorem member_len (k v : List w8) : (hkvJMember k v).length = k.length + 3 + v.length := by
  simp [hkvJMember]; omega

/-- What follows the members after the first: a `,` or the `}`. -/
theorem fields_head (ms : List (List w8 × List w8)) (rest : List w8) :
    ∃ c r, hkvJFields false ms ++ 125#8 :: rest = c :: r ∧ sepOk c := by
  cases ms with
  | nil => exact ⟨_, _, rfl, Or.inr rfl⟩
  | cons m ms => rw [fields_cons_false]; exact ⟨_, _, rfl, Or.inl rfl⟩

theorem tail_scan (d : Nat) (V : List w8 → Prop) (hV : valScan d V) (rest : List w8) (stk0 : List w8)
    (eof : Bool) (hd : stk0.length + d + 1 < maxDepth) :
    ∀ (ms : List (List w8 × List w8)), msOk V ms → ∀ i,
    goL (hkvJFields false ms ++ 125#8 :: rest) i (123#8 :: stk0) 1 false eof =
      closeR stk0 rest (i + (hkvJFields false ms).length + 1) eof := by
  intro ms
  induction ms with
  | nil =>
    intro _ i
    simp only [hkvJFields, List.nil_append]
    rw [goL_close1 (hc := Or.inr ⟨rfl, rfl⟩)]; simp [closeR]
  | cons m ms ih =>
    intro hms i
    have h0 := hms m (by simp)
    rw [fields_cons_false]
    simp only [List.cons_append, List.append_assoc]
    rw [goL_comma]
    simp only [ite_true]
    rw [member_eq, membership.goL_member m.1 _ h0.1]
    obtain ⟨c, r, hcr, hc⟩ := fields_head ms rest
    rw [hcr, hV m.2 h0.2 c r _ _ _ _ (by simp) (by simp; omega) hc, ← hcr,
      ih (fun q hq => hms q (by simp [hq]))]
    congr 1
    simp [member_len]; omega

theorem obj_scan (d : Nat) (V : List w8 → Prop) (hV : valScan d V) (ms : List (List w8 × List w8))
    (hms : msOk V ms) (rest : List w8) (i : Nat) (stk : List w8) (eOK eof : Bool)
    (hd : stk.length + d + 1 < maxDepth) :
    goL (hkvJObj ms ++ rest) i stk 0 eOK eof = closeR stk rest (i + (hkvJObj ms).length) eof := by
  rw [hkvJObj_fields]
  simp only [List.singleton_append, List.cons_append, List.append_assoc]
  rw [goL_open (hc := by decide) (hd := by omega)]
  simp only [show (W8 123 : w8) = 123#8 from rfl, show (W8 125 : w8) = 125#8 from rfl, ite_true,
    List.nil_append]
  cases ms with
  | nil =>
    simp only [hkvJFields, List.nil_append]
    rw [goL_close2]
    simp [closeR]
  | cons m ms =>
    have h0 := hms m (by simp)
    rw [fields_cons_true]
    simp only [List.append_assoc]
    rw [member_eq, membership.goL_member m.1 _ h0.1]
    obtain ⟨c, r, hcr, hc⟩ := fields_head ms rest
    rw [hcr, hV m.2 h0.2 c r _ _ _ _ (by simp) (by simp; omega) hc, ← hcr,
      tail_scan d V hV rest stk eof hd ms (fun q hq => hms q (by simp [hq]))]
    congr 1
    simp [member_len, fields_cons_true]; omega

/-- An object of numbers. -/
def objV (v : List w8) : Prop := ∃ ms, msOk numV ms ∧ v = hkvJObj ms

theorem objV_scan : valScan 1 objV := by
  intro v ⟨ms, hms, hv⟩ c r i stk eOK eof hstk hd hc
  subst hv
  rw [obj_scan 0 numV (num_scan 0) ms hms (c :: r) i stk eOK eof (by omega)]
  simp [closeR, hstk]

theorem numOrObj_scan : valScan 1 (fun v => numV v ∨ objV v) := by
  intro v hv
  rcases hv with h | h
  · exact num_scan 1 v h
  · exact objV_scan v h

theorem skipEnd_len (bs : List w8) : skipEnd bs bs.length = bs.length := by
  simp [skipEnd]

/-- **An object of plain keys and values of kind `V` is one valid JSON value.** -/
theorem validL_obj (d : Nat) (V : List w8 → Prop) (hV : valScan d V) (hd : d + 1 < maxDepth) (ms : List (List w8 × List w8))
    (hms : msOk V ms) : validL (hkvJObj ms) := by
  have hs : scanL (hkvJObj ms) true = (0, (hkvJObj ms).length) := by
    have := obj_scan d V hV ms hms [] 0 [] false true (by simpa using hd)
    simpa [scanL, closeR] using this
  refine ⟨?_, ?_⟩
  · simp only [scanF, hs]; rfl
  · rw [hs]; exact skipEnd_len _

/-! ## The decoder: positions -/

theorem dAt_at {bs X : List w8} {i : Nat} {c : w8} (h : bs.drop i = c :: X) (hc : spB c = false) :
    dAt bs i = some (i, c) := membership.jAt_at h hc

theorem dNext_at {bs X : List w8} {k : Nat} {c : w8} (h : bs.drop k = c :: X) (hc : spB c = false) :
    dNext bs k = some (decide (c = W8 44), k + 1) := membership.jNext_at h hc

theorem dEmpty_at {bs X : List w8} {j : Nat} {o c : w8} (h : bs.drop j = o :: c :: X)
    (hc : spB c = false) :
    dEmpty bs j = some (if c = W8 93 ∨ c = W8 125 then (true, j + 2) else (false, j + 1)) :=
  membership.jEmpty_at h hc

theorem dMem_at {bs X : List w8} {k : Nat} (key : List w8) {c : w8}
    (h : bs.drop k = membership.jquoted key ++ 58#8 :: c :: X) (hk : membership.plainStr key)
    (hc : spB c = false) : dMem bs k = some (key, k + key.length + 3) :=
  membership.jMem_at key h hk hc

theorem dEnd_at {bs V X : List w8} {j : Nat} (h : bs.drop j = V ++ X) (hne : V ≠ [])
    (hv : scanL (V ++ X) true = (0, V.length)) : dEnd bs j = some (j + V.length) :=
  membership.jEnd_at h hne hv

/-- `Int` at a signed integer's digits, then a byte that ends it. -/
theorem jInt_at {bs X : List w8} {i : Nat} (x : w64) {c : w8} (h : bs.drop i = decI64 x ++ c :: X)
    (hc : numEnd c) : etcdserverpb.jInt bs i = some (x, W64 0, i + (decI64 x).length) := by
  obtain ⟨d, t, hD, hds⟩ := hkvJ.decI64_head x
  have h' : bs.drop i = d :: (t ++ c :: X) := by rw [h, hD]; rfl
  have ha : dAt bs i = some (i, d) := dAt_at h' hds
  have hsc : scanL (decI64 x ++ c :: X) true = (0, (decI64 x).length) := hkvJ.scanL_decI64 x c X hc
  have he : dEnd bs i = some (i + (decI64 x).length) := dEnd_at h (hkvJ.decI64_ne_nil x) hsc
  unfold etcdserverpb.jInt
  rw [ha]; dsimp only; rw [he]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
  rw [h, hsc]
  simp only [List.take_left']
  rw [hkvJ.intRes_decI64 x d (by rw [hD]; rfl)]
  and_intros <;> first | trivial | rfl | word

/-- `Uint` (bound `mx`) at a natural number's digits, then a byte that ends it. -/
theorem jUint_at {bs X : List w8} {i : Nat} (n mx : Nat) {c : w8} (h : bs.drop i = decN n ++ c :: X)
    (hc : numEnd c) (hn : n ≤ mx) :
    etcdserverpb.jUint bs i mx = some (W64 (n : Int), W64 0, i + (decN n).length) := by
  obtain ⟨d, ds, hdn⟩ : ∃ d ds, decN n = d :: ds := by
    cases h' : decN n with
    | nil => exact absurd h' (decN_ne_nil _)
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hdd : isDig d = true := decN_digits _ d (by rw [hdn]; simp)
  have h' : bs.drop i = d :: (ds ++ c :: X) := by rw [h, hdn]; rfl
  have ha := dAt_at h' (isDig_ne d hdd).1
  have hsc : scanL (decN n ++ c :: X) true = (0, (decN n).length) := scanL_num _ c X hc
  have he := dEnd_at h (decN_ne_nil _) hsc
  have hd110 : d ≠ W8 110 := by
    intro e; subst e; exact absurd hdd (by decide)
  have hr : uintRes d ((bs.drop i).take (scanL (bs.drop i) true).2) mx = (n, 0) := by
    rw [h, hsc]
    simp only [List.take_left']
    have hdt : digitsT (decN n) mx = some n := by
      simp only [digitsT]
      rw [if_pos ⟨decN_ne_nil _, decN_digits _, by rw [valD_decN]; exact hn⟩, valD_decN]
    simp only [uintRes, hd110, hdd, hdt, ↓reduceIte]
  unfold etcdserverpb.jUint
  rw [ha]
  dsimp only
  rw [he]
  simp only [Option.map_some]
  rw [hr]
  rfl

/-! ## The decoder: an object -/

/-- The members `ms` decode in `mem`, each by `step` on its key: plain keys, values starting with a
non-space byte, and each value at any index, followed by `,` or `}`, decoded by `mem` to `step`. -/
def decOk {S : Type} (mem : List w8 → Nat → List w8 → S → Option (S × Nat)) (bs : List w8)
    (step : List w8 → S → S) (ms : List (List w8 × List w8)) : Prop :=
  ∀ m ∈ ms, membership.plainStr m.1 ∧ (∃ c t, m.2 = c :: t ∧ spB c = false) ∧
    ∀ (j : Nat) (X : List w8) (st : S), bs.drop j = m.2 ++ X → (∃ c r, X = c :: r ∧ sepOk c) →
      mem bs j m.1 st = some (step m.1 st, j + m.2.length)

theorem sepOk_sp {c : w8} (h : sepOk c) : spB c = false := by
  rcases h with rfl | rfl <;> decide

theorem fields_len (ms : List (List w8 × List w8)) : ms.length ≤ (hkvJFields false ms).length := by
  induction ms with
  | nil => simp [hkvJFields]
  | cons m ms ih => rw [fields_cons_false]; simp; omega

theorem loop_jobj {S : Type} (mem : List w8 → Nat → List w8 → S → Option (S × Nat)) (bs R : List w8)
    (step : List w8 → S → S) :
    ∀ (ms : List (List w8 × List w8)) (m : List w8 × List w8) (k f : Nat) (st : S),
    bs.drop k = hkvJMember m.1 m.2 ++ (hkvJFields false ms ++ 125#8 :: R) →
    ms.length < f → decOk mem bs step (m :: ms) →
    etcdserverpb.objLoop mem bs f k st =
      some ((m :: ms).foldl (fun s m => step m.1 s) st,
        k + (hkvJMember m.1 m.2).length + (hkvJFields false ms).length + 1) := by
  intro ms
  induction ms with
  | nil =>
    intro m k f st h hf hok
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨hk, ⟨c0, t0, hv, hc0⟩, hmem⟩ := hok m (by simp)
    have h1 : bs.drop k = membership.jquoted m.1 ++ 58#8 :: c0 :: (t0 ++ hkvJFields false [] ++ 125#8 :: R) := by
      rw [h, member_eq, hv]; simp
    have hm := dMem_at m.1 h1 hk hc0
    have h2 : bs.drop (k + m.1.length + 3) = m.2 ++ (hkvJFields false [] ++ 125#8 :: R) := by
      have := membership.drop_app (A := membership.jquoted m.1 ++ [58#8]) (i := k)
        (X := m.2 ++ (hkvJFields false [] ++ 125#8 :: R)) (by rw [h, member_eq]; simp)
      simpa [membership.jquoted, Nat.add_assoc] using this
    have hmm := hmem (k + m.1.length + 3) _ st h2 ⟨_, _, rfl, Or.inr rfl⟩
    have h3 : bs.drop (k + m.1.length + 3 + m.2.length) = 125#8 :: R := by
      have := membership.drop_app h2; simpa [hkvJFields] using this
    have hn := dNext_at h3 (by decide)
    simp only [etcdserverpb.objLoop, hm, hmm, hn]
    simp only [show decide ((125#8 : w8) = W8 44) = false by decide, Bool.false_eq_true, ↓reduceIte,
      List.foldl_cons, List.foldl_nil, Option.some.injEq, Prod.mk.injEq, true_and]
    simp [member_len, hkvJFields]; omega
  | cons m' ms ih =>
    intro m k f st h hf hok
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨hk, ⟨c0, t0, hv, hc0⟩, hmem⟩ := hok m (by simp)
    have h1 : bs.drop k = membership.jquoted m.1 ++ 58#8 :: c0 ::
        (t0 ++ hkvJFields false (m' :: ms) ++ 125#8 :: R) := by
      rw [h, member_eq, hv]; simp
    have hm := dMem_at m.1 h1 hk hc0
    have h2 : bs.drop (k + m.1.length + 3) = m.2 ++ (hkvJFields false (m' :: ms) ++ 125#8 :: R) := by
      have := membership.drop_app (A := membership.jquoted m.1 ++ [58#8]) (i := k)
        (X := m.2 ++ (hkvJFields false (m' :: ms) ++ 125#8 :: R)) (by rw [h, member_eq]; simp)
      simpa [membership.jquoted, Nat.add_assoc] using this
    have hmm := hmem (k + m.1.length + 3) _ st h2
      ⟨_, _, by rw [fields_cons_false]; rfl, Or.inl rfl⟩
    have h3 : bs.drop (k + m.1.length + 3 + m.2.length) =
        44#8 :: (hkvJMember m'.1 m'.2 ++ (hkvJFields false ms ++ 125#8 :: R)) := by
      have := membership.drop_app h2; rw [this, fields_cons_false]; simp
    have hn := dNext_at h3 (by decide)
    have h4 : bs.drop (k + m.1.length + 3 + m.2.length + 1) =
        hkvJMember m'.1 m'.2 ++ (hkvJFields false ms ++ 125#8 :: R) := by
      have := membership.drop_app (A := [44#8]) h3
      simp only [List.length_singleton] at this
      rw [this]; simp [hkvJMember]
    have hrec := ih m' _ f' (step m.1 st) h4 (by simp only [List.length_cons] at hf; omega)
      (fun q hq => hok q (List.mem_cons_of_mem _ hq))
    simp only [etcdserverpb.objLoop, hm, hmm, hn]
    simp only [show decide ((44#8 : w8) = W8 44) = true by decide, ↓reduceIte, hrec]
    simp only [List.foldl_cons, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [fields_cons_false]; simp [member_len]; omega

/-- **The generated object decoder on an object of plain keys**, each member decoded by `step`. -/
theorem objDec_jobj {S : Type} (mem : List w8 → Nat → List w8 → S → Option (S × Nat))
    (setErr : S → S) (bs R : List w8) (i : Nat) (st : S) (step : List w8 → S → S)
    (ms : List (List w8 × List w8)) (h : bs.drop i = hkvJObj ms ++ R) (hok : decOk mem bs step ms) :
    etcdserverpb.objDec mem setErr bs i st =
      some (ms.foldl (fun s m => step m.1 s) st, i + (hkvJObj ms).length) := by
  have hlen : i + (hkvJObj ms).length ≤ bs.length := by
    have e1 := congrArg List.length h
    rw [List.length_drop, List.length_append] at e1
    have : 0 < (hkvJObj ms).length := by rw [hkvJObj_fields]; simp
    omega
  rw [hkvJObj_fields] at h hlen ⊢
  unfold etcdserverpb.objDec
  cases ms with
  | nil =>
    have h0 : bs.drop i = W8 123 :: W8 125 :: R := by rw [h]; rfl
    rw [dAt_at h0 (by decide)]
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), dEmpty_at h0 (by decide)]
    simp [hkvJFields]
  | cons m ms =>
    obtain ⟨hk, -, -⟩ := hok m (by simp)
    have h0 : bs.drop i = W8 123 :: W8 34 :: (m.1 ++ W8 34 :: W8 58 :: (m.2 ++
        (hkvJFields false ms ++ 125#8 :: R))) := by
      rw [h, fields_cons_true]; simp [hkvJMember]
    rw [dAt_at h0 (by decide)]
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), dEmpty_at h0 (by decide)]
    simp only [show ¬ ((W8 34 : w8) = W8 93 ∨ (W8 34 : w8) = W8 125) by decide, ↓reduceIte]
    have h1 : bs.drop (i + 1) = hkvJMember m.1 m.2 ++ (hkvJFields false ms ++ 125#8 :: R) := by
      have := membership.drop_app (A := [W8 123]) (i := i) (by rw [h0]; rfl)
      simp only [List.length_singleton] at this
      rw [this]; simp [hkvJMember]
    have hfl := fields_len ms
    rw [loop_jobj mem bs R step ms m (i + 1) (bs.length + 1) st h1
      (by rw [fields_cons_true] at hlen; simp [member_len] at hlen; omega) hok]
    rw [fields_cons_true]; simp [member_len]; omega

/-! ## The handler's response -/

open go_etcd_io.etcd.api.v3

/-- What decoding the header's bytes does to a header: `Revision` set when written (non-zero). -/
def hdrRes (cur : w64) (h : etcdserverpb.ResponseHeader) : etcdserverpb.ResponseHeader :=
  if cur = W64 0 then h else { h with Revision' := cur }

/-- The header's member step: `revision` is its only member. -/
def rhStep (cur : w64) : List w8 → etcdserverpb.RhSt → etcdserverpb.RhSt :=
  fun _ st => ⟨{ st.h with Revision' := cur }, st.err⟩

theorem plain_lit (s : List w8) (h : ∀ c ∈ s, okB c) : membership.plainStr s := h

theorem rh_decOk (bs : List w8) (cur : w64) :
    decOk etcdserverpb.rhMember bs (rhStep cur) (hkvOptI go!"revision" cur) := by
  intro m hm
  unfold hkvOptI at hm
  split at hm
  · simp at hm
  · simp only [List.mem_singleton] at hm
    subst hm
    dsimp only
    refine ⟨plain_lit _ (by decide), hkvJ.decI64_head cur, ?_⟩
    rintro j X st hdrop ⟨c, r, rfl, hc⟩
    unfold etcdserverpb.rhMember
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold etcdserverpb.rhI
    rw [jInt_at cur hdrop (sepOk_numEnd hc)]
    simp [rhStep]

/-- **The header's decoding** at its bytes. -/
theorem rhDec_at (bs X : List w8) (j : Nat) (cur : w64) (st : etcdserverpb.RhSt)
    (h : bs.drop j = hkvJObj (hkvOptI go!"revision" cur) ++ X) :
    etcdserverpb.rhDec bs j st =
      some (⟨hdrRes cur st.h, st.err⟩, j + (hkvJObj (hkvOptI go!"revision" cur)).length) := by
  unfold etcdserverpb.rhDec
  rw [objDec_jobj _ _ bs X j st (rhStep cur) _ h (rh_decOk bs cur)]
  congr 2
  unfold hkvOptI hdrRes
  by_cases hc : cur = W64 0
  · simp only [hc, ↓reduceIte, List.foldl_nil]
  · have hc' : ¬ cur = 0#64 := hc
    simp [hc', rhStep]

/-- The members of the handler's response. -/
def hkvMs (x : HkvAnsM) : List (List w8 × List w8) :=
  [(go!"header", hkvJObj (hkvOptI go!"revision" x.cur))] ++ hkvOptU32 go!"hash" x.hash ++
    hkvOptI go!"compact_revision" x.crev ++ hkvOptI go!"hash_revision" x.hrev

theorem hkvJson_ms (x : HkvAnsM) : hkvJson x = hkvJObj (hkvMs x) := rfl

/-- The response's member step, on its four keys. -/
def hrStep (x : HkvAnsM) : List w8 → etcdserverpb.HrSt → etcdserverpb.HrSt := fun key st =>
  if key = go!"header" then
    { st with hdr := some (hdrRes x.cur (st.hdr.getD (zero_val etcdserverpb.ResponseHeader))) }
  else if key = go!"hash" then { st with hash := x.hash }
  else if key = go!"compact_revision" then { st with crev := x.crev }
  else { st with hrev := x.hrev }

theorem w32_of_toNat (a : w32) : W32 (uint.Z (W64 ((a.toNat : Nat) : Int))) = a := by
  have : a.toNat < 2 ^ 32 := a.isLt
  apply BitVec.eq_of_toNat_eq
  simp [W32, W64, uint.Z]
  omega

theorem hr_decOk (bs : List w8) (x : HkvAnsM) :
    decOk etcdserverpb.hrMember bs (hrStep x) (hkvMs x) := by
  intro m hm
  simp only [hkvMs, List.mem_append, List.mem_singleton] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · subst hm
    dsimp only
    refine ⟨plain_lit _ (by decide), ⟨_, _, by rw [hkvJObj_fields]; rfl, by decide⟩, ?_⟩
    rintro j X st hdrop ⟨c, r, rfl, -⟩
    have h0 : bs.drop j = W8 123 :: ((hkvJObj (hkvOptI go!"revision" x.cur)).drop 1 ++ c :: r) := by
      rw [hdrop, hkvJObj_fields]; rfl
    unfold etcdserverpb.hrMember
    rw [if_pos rfl]
    unfold etcdserverpb.hrHdr etcdserverpb.rhPDec
    rw [dAt_at h0 (by decide)]
    dsimp only
    rw [if_neg (by decide), rhDec_at bs (c :: r) j x.cur _ hdrop]
    simp only [Option.map_some, hrStep, ↓reduceIte]
    try (cases st; rfl)
  · unfold hkvOptU32 at hm
    split at hm
    · simp at hm
    rename_i hh
    simp only [List.mem_singleton] at hm
    subst hm
    dsimp only
    obtain ⟨d, ds, hdn⟩ : ∃ d ds, decN x.hash.toNat = d :: ds := by
      cases h' : decN x.hash.toNat with
      | nil => exact absurd h' (decN_ne_nil _)
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hdd : isDig d = true := decN_digits _ d (by rw [hdn]; simp)
    refine ⟨plain_lit _ (by decide), ⟨d, ds, by rw [decNat_eq_decN, hdn], (isDig_ne d hdd).1⟩, ?_⟩
    rintro j X st hdrop ⟨c, r, rfl, hc⟩
    rw [decNat_eq_decN] at hdrop ⊢
    unfold etcdserverpb.hrMember
    rw [if_neg (by decide), if_pos rfl]
    unfold etcdserverpb.hrHash
    rw [jUint_at x.hash.toNat _ hdrop (sepOk_numEnd hc) (by unfold etcdserverpb.maxU32; have := x.hash.isLt; omega)]
    simp [hrStep, w32_of_toNat]
  · unfold hkvOptI at hm
    split at hm
    · simp at hm
    simp only [List.mem_singleton] at hm
    subst hm
    dsimp only
    refine ⟨plain_lit _ (by decide), hkvJ.decI64_head x.crev, ?_⟩
    rintro j X st hdrop ⟨c, r, rfl, hc⟩
    unfold etcdserverpb.hrMember
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold etcdserverpb.hrCrev
    rw [jInt_at x.crev hdrop (sepOk_numEnd hc)]
    simp [hrStep]
  · unfold hkvOptI at hm
    split at hm
    · simp at hm
    simp only [List.mem_singleton] at hm
    subst hm
    dsimp only
    refine ⟨plain_lit _ (by decide), hkvJ.decI64_head x.hrev, ?_⟩
    rintro j X st hdrop ⟨c, r, rfl, hc⟩
    unfold etcdserverpb.hrMember
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    unfold etcdserverpb.hrHrev
    rw [jInt_at x.hrev hdrop (sepOk_numEnd hc)]
    simp [hrStep]

theorem hkvMs_fold (x : HkvAnsM) :
    (hkvMs x).foldl (fun s m => hrStep x m.1 s) ⟨none, W32 0, W64 0, W64 0, false⟩ =
      ⟨some (hdrRes x.cur (zero_val etcdserverpb.ResponseHeader)), x.hash, x.crev, x.hrev, false⟩ := by
  have k1 : (go!"hash" = go!"header") = False := by decide
  have k2 : (go!"compact_revision" = go!"header") = False := by decide
  have k3 : (go!"compact_revision" = go!"hash") = False := by decide
  have k4 : (go!"hash_revision" = go!"header") = False := by decide
  have k5 : (go!"hash_revision" = go!"hash") = False := by decide
  have k6 : (go!"hash_revision" = go!"compact_revision") = False := by decide
  unfold hkvMs hkvOptU32 hkvOptI
  by_cases a : x.hash = 0#32 <;> by_cases b : x.crev = 0#64 <;> by_cases c : x.hrev = 0#64 <;>
    simp [a, b, c, hrStep, k1, k2, k3, k4, k5, k6]

/-- **The handler's response bytes are one valid JSON value.** -/
theorem hkvJson_validL (x : HkvAnsM) : validL (hkvJson x) := by
  rw [hkvJson_ms]
  refine validL_obj 1 _ numOrObj_scan (by decide) (hkvMs x) ?_
  intro m hm
  simp only [hkvMs, List.mem_append, List.mem_singleton] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · subst hm
    dsimp only
    refine ⟨plain_lit _ (by decide), Or.inr ⟨hkvOptI go!"revision" x.cur, ?_, rfl⟩⟩
    intro q hq
    unfold hkvOptI at hq
    split at hq
    · simp at hq
    simp only [List.mem_singleton] at hq
    subst hq
    dsimp only
    exact ⟨plain_lit _ (by decide), Or.inl ⟨x.cur, rfl⟩⟩
  · unfold hkvOptU32 at hm
    split at hm
    · simp at hm
    simp only [List.mem_singleton] at hm
    subst hm
    dsimp only
    exact ⟨plain_lit _ (by decide), Or.inl (Or.inr ⟨x.hash.toNat, decNat_eq_decN _⟩)⟩
  · unfold hkvOptI at hm
    split at hm
    · simp at hm
    simp only [List.mem_singleton] at hm
    subst hm
    dsimp only
    exact ⟨plain_lit _ (by decide), Or.inl (Or.inl ⟨x.crev, rfl⟩)⟩
  · unfold hkvOptI at hm
    split at hm
    · simp at hm
    simp only [List.mem_singleton] at hm
    subst hm
    dsimp only
    exact ⟨plain_lit _ (by decide), Or.inl (Or.inl ⟨x.hrev, rfl⟩)⟩

/-- **The generated decoder reads the handler's response back**: from a zero `HashKVResponse`, no
error, a header whose `Revision` is `x.cur` (`hdrRes_rev`), and `x`'s other fields. -/
theorem hrDec_hkvJson (x : HkvAnsM) :
    etcdserverpb.hrDec (hkvJson x) 0 ⟨none, W32 0, W64 0, W64 0, false⟩ =
      some (⟨some (hdrRes x.cur (zero_val etcdserverpb.ResponseHeader)), x.hash, x.crev, x.hrev,
        false⟩, (hkvJson x).length) := by
  unfold etcdserverpb.hrDec
  rw [objDec_jobj _ _ (hkvJson x) [] 0 _ (hrStep x) (hkvMs x) (by rw [hkvJson_ms]; simp)
    (hr_decOk _ x), hkvMs_fold, hkvJson_ms]
  simp

theorem hdrRes_rev (cur : w64) : (hdrRes cur (zero_val etcdserverpb.ResponseHeader)).Revision' = cur := by
  unfold hdrRes
  split
  · rename_i h; rw [h]; rfl
  · rfl

end hkvR

end EtcdGrove
end Perennial

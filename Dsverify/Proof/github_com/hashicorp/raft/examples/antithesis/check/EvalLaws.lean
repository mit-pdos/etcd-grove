/-
Lean-first (no Rocq counterpart).

# Pure laws of the hashicorp raft checker's evaluation (#68 H1, 2026-11-29)

As etcd's checker's (`Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/check/EvalLaws.lean`):
the laws of the Lean transcription's evaluation monad (`EvalM`, `andM`, `orM`), with which a premise
`act … = .ok r` is taken apart into the results of its parts; the Go's bit-set tests (`Has&f != 0`
on a `uint32`, the Lean's `Nat` bit set: `has_bit_iff`); and the Go `int` arithmetic as lemmas (a
`word`/`omega` inside a long proof's terms can pass elaboration and fail the kernel, §10.1).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep
public import Perennial.Golang.Theory

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-! ## The evaluation monad -/

theorem bind_ok {α β : Type} {m : EvalM α} {f : α → EvalM β} {r : β} (h : (m >>= f) = .ok r) :
    ∃ x, m = .ok x ∧ f x = .ok r := by
  cases hm : m with
  | error e => rw [hm] at h; cases h
  | ok x => rw [hm] at h; exact ⟨x, rfl, h⟩

@[simp] theorem ok_bind {α β : Type} (x : α) (f : α → EvalM β) : ((Except.ok x : EvalM α) >>= f) = f x := rfl

@[simp] theorem error_bind {α β : Type} (e : String) (f : α → EvalM β) :
    ((Except.error e : EvalM α) >>= f) = Except.error e := rfl

@[simp] theorem ok_map {α β : Type} (x : α) (f : α → β) : (f <$> (Except.ok x : EvalM α)) = .ok (f x) := rfl

@[simp] theorem error_map {α β : Type} (e : String) (f : α → β) :
    (f <$> (Except.error e : EvalM α)) = Except.error e := rfl

@[simp] theorem pure_ok {α : Type} (x : α) : (Pure.pure x : EvalM α) = .ok x := rfl

/-- An evaluation error never evaluates (`evalError`, `nondet`: the Go panics there). -/
@[simp] theorem evalError_ne_ok {α : Type} (what : String) (r : α) : evalError what ≠ .ok r := by
  unfold evalError; intro h; cases h

@[simp] theorem nondet_ne_ok {α : Type} (what : String) (r : α) : nondet what ≠ .ok r := by
  unfold nondet; intro h; cases h

theorem orM_ok {a b : EvalM Bool} {r : Bool} (h : orM a b = .ok r) :
    ∃ x, a = .ok x ∧ (x = true → r = true) ∧ (x = false → b = .ok r) := by
  unfold orM at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  refine ⟨x, hx, fun hx' => ?_, fun hx' => ?_⟩ <;> subst hx' <;> simp at h
  · exact h
  · exact h

theorem andM_ok {a b : EvalM Bool} {r : Bool} (h : andM a b = .ok r) :
    ∃ x, a = .ok x ∧ (x = true → b = .ok r) ∧ (x = false → r = false) := by
  unfold andM at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  refine ⟨x, hx, fun hx' => ?_, fun hx' => ?_⟩ <;> subst hx' <;> simp at h
  · exact h
  · exact h

@[simp] theorem orM_ok_true (b : EvalM Bool) : orM (.ok true) b = .ok true := rfl
@[simp] theorem orM_ok_false (b : EvalM Bool) : orM (.ok false) b = b := by
  unfold orM; cases b <;> rfl
@[simp] theorem andM_ok_true (b : EvalM Bool) : andM (.ok true) b = b := by
  unfold andM; cases b <;> rfl
@[simp] theorem andM_ok_false (b : EvalM Bool) : andM (.ok false) b = .ok false := rfl

theorem decide_eq_beq' {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (a b : α) :
    decide (a = b) = (a == b) := by
  by_cases h : a = b <;> simp [h]

theorem not_decide_eq_bne {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (a b : α) :
    (!decide (a = b)) = (a != b) := by
  by_cases h : a = b <;> simp [h]

theorem beq_of_eq' {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a = b) : (a == b) = true := by
  subst h; exact beq_self_eq_true a

theorem beq_of_ne' {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : ¬ a = b) : (a == b) = false := by
  simpa using h

/-! ## Bit sets: the Go's `uint32` against the Lean's `Nat` -/

/-- `Has & f`, read unsigned, is the Lean's `has &&& f` (`uint.nat g.Has' = has`, the
representation's relation). -/
theorem uint_nat_and (a f : w32) : uint.nat (a &&& f) = uint.nat a &&& uint.nat f := by
  simp [BitVec.toNat_and]

/-- **The Go's bit test is the Lean's** (`need`'s `Has&f == 0`, `Bad&f != 0`; `has`'s
`Has&f != 0`): with `uint.nat a = has`, `a &&& f = 0` exactly when `has &&& uint.nat f = 0`. -/
theorem has_bit_iff {a f : w32} {has : Nat} (h : uint.nat a = has) :
    a &&& f = W32 0 ↔ has &&& uint.nat f = 0 := by
  subst h
  rw [← uint_nat_and]
  constructor
  · intro h'; rw [h']; rfl
  · intro h'; apply BitVec.eq_of_toNat_eq; simpa using h'

/-- The decision of the Go's bit test, as the Lean's. -/
theorem decide_has_bit {a f : w32} {has : Nat} (h : uint.nat a = has) :
    decide (a &&& f = W32 0) = decide (has &&& uint.nat f = 0) := by
  rw [decide_eq_decide.2 (has_bit_iff h)]

/-! ## `need`: a field present and of the right kind -/

/-- `ev.need f` evaluates exactly when the field's bit is in `has` and not in `bad` (the Go's
`need` then does not panic). -/
theorem Event.need_ok_iff (ev : Event) (f : Nat) :
    ev.need f = .ok () ↔ (ev.has &&& f ≠ 0 ∧ ev.bad &&& f = 0) := by
  unfold Event.need
  split
  · rename_i h1; simp [h1, evalError]
  · split
    · rename_i h1 h2; simp [h1, h2, evalError]
    · rename_i h1 h2; exact ⟨fun _ => ⟨h1, Classical.not_not.1 h2⟩, fun _ => rfl⟩

theorem Req.need_ok_iff (r : Req) (f : Nat) :
    r.need f = .ok () ↔ (r.has &&& f ≠ 0 ∧ r.bad &&& f = 0) := by
  unfold Req.need
  split
  · rename_i h1; simp [h1, evalError]
  · split
    · rename_i h1 h2; simp [h1, h2, evalError]
    · rename_i h1 h2; exact ⟨fun _ => ⟨h1, Classical.not_not.1 h2⟩, fun _ => rfl⟩

theorem Resp.need_ok_iff (r : Resp) (f : Nat) :
    r.need f = .ok () ↔ (r.has &&& f ≠ 0 ∧ r.bad &&& f = 0) := by
  unfold Resp.need
  split
  · rename_i h1; simp [h1, evalError]
  · split
    · rename_i h1 h2; simp [h1, h2, evalError]
    · rename_i h1 h2; exact ⟨fun _ => ⟨h1, Classical.not_not.1 h2⟩, fun _ => rfl⟩

/-- An accessor (`ev.term_`, `r.prevLogIndex_`, ...: `do x.need f; pure v`) evaluated: its `need`
did, and its value is the field's. -/
theorem need_pure_ok {α : Type} {n : EvalM Unit} {v y : α} (h : (do n; pure v : EvalM α) = .ok y) :
    n = .ok () ∧ y = v := by
  obtain ⟨u, hu, h⟩ := bind_ok h
  cases u; cases h; exact ⟨hu, rfl⟩

/-- The Go's `need` tests, from the Lean's (`Has&f == 0` false, `Bad&f != 0` false), for a Go bit
set `a` holding `has` and a bit `f`. -/
theorem need_bits {a c f : w32} {has bad : Nat} (ha : uint.nat a = has) (hc : uint.nat c = bad)
    (h : has &&& uint.nat f ≠ 0 ∧ bad &&& uint.nat f = 0) :
    a &&& f ≠ W32 0 ∧ c &&& f = W32 0 :=
  ⟨fun h' => h.1 ((has_bit_iff ha).1 h'), (has_bit_iff hc).2 h.2⟩

/-! ## Go's `==` and `int` arithmetic, as lemmas -/

/-- Go's `==` on `int`s is the Lean's `=` on their values. -/
theorem decide_w64_eq (r u : w64) : decide (r = u) = decide (sint.Z r = sint.Z u) := by
  by_cases h : r = u
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false (fun h' => h (by word))]

theorem sint_eq_iff (r u : w64) : r = u ↔ sint.Z r = sint.Z u := by
  constructor
  · intro h; subst h; rfl
  · intro h; word

theorem sint_sub_one {k : w64} (h : -2 ^ 63 + 1 ≤ sint.Z k) : sint.Z (k - W64 1) = sint.Z k - 1 := by word
theorem sint_add_one {k : w64} (h : sint.Z k < 2 ^ 63 - 1) : sint.Z (k + W64 1) = sint.Z k + 1 := by word
theorem sint_nat_cast {k : w64} (h : 0 ≤ sint.Z k) : (sint.nat k : Int) = sint.Z k := by word
theorem sint_nat_cast' (k : w64) : (sint.nat k : Int) = max (sint.Z k) 0 := by word
theorem sint_lt_bound (k : w64) : sint.Z k < 2 ^ 63 := by word
theorem sint_ge_bound (k : w64) : -2 ^ 63 ≤ sint.Z k := by word
/-- A loop index below a slice's length: one more is an `int`. -/
theorem sint_add_one_lt {k l : w64} (h : sint.Z k < sint.Z l) : sint.Z (k + W64 1) = sint.Z k + 1 :=
  sint_add_one (by have := sint_lt_bound l; omega)
theorem sint_add {a b : w64} (h1 : -2 ^ 63 ≤ sint.Z a + sint.Z b) (h2 : sint.Z a + sint.Z b < 2 ^ 63) :
    sint.Z (a + b) = sint.Z a + sint.Z b := by word
theorem sint_sub {a b : w64} (h1 : -2 ^ 63 ≤ sint.Z a - sint.Z b) (h2 : sint.Z a - sint.Z b < 2 ^ 63) :
    sint.Z (a - b) = sint.Z a - sint.Z b := by word
/-- `len(set)*2` (`IsQuorum`). -/
theorem sint_mul_two {a : w64} (h0 : 0 ≤ sint.Z a) (h1 : sint.Z a < 2 ^ 62) :
    sint.Z (a * W64 2) = sint.Z a * 2 := by word
theorem sint_one : sint.Z (W64 1) = 1 := rfl
theorem sint_zero : sint.Z (W64 0) = 0 := rfl
theorem sint_two : sint.Z (W64 2) = 2 := rfl

/-! ## The budget's arithmetic: what the Go adds stays an `int` -/

theorem numBound_eq : numBound = 2 ^ 61 := rfl

/-- A stream's number is a state's. -/
theorem numIn_of_numOk {x : Int} (b : Nat) (h : numOk x) : numIn b x := by
  unfold numOk at h; unfold numIn; omega

/-- A state's number within a budget below `numBound` is below `2^62`. -/
theorem numIn.lt {b : Nat} {x : Int} (hb : (b : Int) < numBound) (h : numIn b x) :
    -2 ^ 62 < x ∧ x < 2 ^ 62 := by
  unfold numIn at h; rw [numBound_eq] at hb h; omega

/-- **A state's number plus a length** (both within a budget below `numBound`; `m.PrevLogIndex +
len(m.Entries)`, `s.Base[k] + 1`, `s.CurrentTerm[k] + 1`): no overflow. -/
theorem sint_add_numIn {b : Nat} {a c : w64} (hb : (b : Int) < numBound) (ha : numIn b (sint.Z a))
    (hc0 : 0 ≤ sint.Z c) (hc : sint.Z c ≤ b + 1) : sint.Z (a + c) = sint.Z a + sint.Z c := by
  have := ha.lt hb; rw [numBound_eq] at hb
  exact sint_add (by omega) (by omega)

/-- **A stream's number minus a state's** (`ev.first() - m.PrevLogIndex`): no overflow. -/
theorem sint_sub_numIn {b : Nat} {a c : w64} (hb : (b : Int) < numBound) (ha : numOk (sint.Z a))
    (hc : numIn b (sint.Z c)) : sint.Z (a - c) = sint.Z a - sint.Z c := by
  have := hc.lt hb; unfold numOk at ha; rw [numBound_eq] at hb ha
  exact sint_sub (by omega) (by omega)

/-- **A state's number negated** (`0 - s.Junk[k]`): no overflow, and still `numIn`. -/
theorem sint_neg_numIn {b : Nat} {a : w64} (hb : (b : Int) < numBound) (ha : numIn b (sint.Z a)) :
    sint.Z (W64 0 - a) = - sint.Z a := by
  have := ha.lt hb
  rw [sint_sub (by rw [sint_zero]; omega) (by rw [sint_zero]; omega), sint_zero]; omega

theorem range_drop_cons (m j : Nat) (h : j < m) : (List.range m).drop j = j :: (List.range m).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

end HraftCheck
end EtcdGrove
end Perennial

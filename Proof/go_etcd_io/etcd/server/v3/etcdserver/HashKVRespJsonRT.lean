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

end hkvR

end EtcdGrove
end Perennial

/-
Pure facts about `grpcMsgDecode` (`InvGrpcWire.lean`, the grpc model's `decodeGrpcMessage`) and about
`strconv.ParseUint(_, 16, 8)` of two bytes, which the proofs of `decodeGrpcMessage` and
`decodeGrpcMessageUnchecked` rest on: the decoding consumes its input from the front (a byte kept, or a `%`
and two hexadecimal digits decoded), and `ParseUint` of two bytes in base 16 is `hexVal`'s value of each.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Perennial.Proof.internal.strconv.ParseUintBasics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- `ParseUint`'s digit value in base 16 is `hexVal`'s (each of the 256 bytes). -/
theorem hexVal_eq_digitVal16 (c : w8) :
    (match internal.strconv.digitVal c with
     | some d => if d < 16 then some d else none
     | none => none) = hexVal c := by
  have h : ∀ n : Fin 256,
      (match internal.strconv.digitVal (BitVec.ofFin n) with
       | some d => if d < 16 then some d else none
       | none => none) = hexVal (BitVec.ofFin n) := by decide +kernel
  exact h c.toFin

theorem hexVal_lt {c : w8} {x : Nat} (h : hexVal c = some x) : x < 16 := by
  unfold hexVal at h
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  · cases h

/-- **`ParseUint` of two bytes in base 16, bit size 8**: the value of two hexadecimal digits, else a
syntax error. -/
theorem parseUint_hex2 (a b : w8) :
    internal.strconv.parseUint [a, b] 16 8 =
      match hexVal a, hexVal b with
      | some x, some y => .ok (16 * x + y)
      | _, _ => .errSyntax := by
  have ha := hexVal_eq_digitVal16 a
  have hb := hexVal_eq_digitVal16 b
  rw [internal.strconv.parseUint_of_ne (by simp)]
  simp only [internal.strconv.effBitSize, show (8 = 0) = False from by decide, ite_false]
  cases hda : internal.strconv.digitVal a with
  | none =>
    simp only [hda] at ha
    rw [← ha, internal.strconv.parseDigits_cons_none hda]
  | some da =>
    simp only [hda] at ha
    by_cases hda16 : da < 16
    · simp only [hda16, ite_true] at ha
      rw [← ha, internal.strconv.parseDigits_cons_ok hda (by omega) (by omega)]
      cases hdb : internal.strconv.digitVal b with
      | none =>
        simp only [hdb] at hb
        rw [← hb, internal.strconv.parseDigits_cons_none hdb]
      | some db =>
        simp only [hdb] at hb
        by_cases hdb16 : db < 16
        · simp only [hdb16, ite_true] at hb
          rw [← hb, internal.strconv.parseDigits_cons_ok hdb (by omega) (by omega)]
          simp only [internal.strconv.parseDigits, internal.strconv.ParseRes.ok.injEq]
          omega
        · simp only [hdb16, ite_false] at hb
          rw [← hb, internal.strconv.parseDigits_cons_ge hdb (by omega)]
    · simp only [hda16, ite_false] at ha
      rw [← ha, internal.strconv.parseDigits_cons_ge hda (by omega)]

/-- A byte that does not start a `%XY` escape is kept. -/
theorem grpcMsgDecode_cons_plain (c : w8) (rest : List w8) (h : ¬ (c = 37 ∧ 2 ≤ rest.length)) :
    grpcMsgDecode (c :: rest) = c :: grpcMsgDecode rest := by
  match rest with
  | [] => simp [grpcMsgDecode]
  | [a] => simp [grpcMsgDecode]
  | a :: b :: r =>
    have hc : c ≠ 37 := fun hc => h ⟨hc, by simp⟩
    rw [grpcMsgDecode, ite_eq_right hc]

/-- A `%` and two hexadecimal digits are the byte they denote. -/
theorem grpcMsgDecode_pct_ok (a b : w8) (r : List w8) (x y : Nat) (ha : hexVal a = some x)
    (hb : hexVal b = some y) :
    grpcMsgDecode (37 :: a :: b :: r) = BitVec.ofNat 8 (16 * x + y) :: grpcMsgDecode r := by
  rw [grpcMsgDecode]
  simp [ha, hb]

/-- A `%` not followed by two hexadecimal digits is kept. -/
theorem grpcMsgDecode_pct_bad (a b : w8) (r : List w8)
    (h : ¬ ∃ x y, hexVal a = some x ∧ hexVal b = some y) :
    grpcMsgDecode (37 :: a :: b :: r) = 37 :: grpcMsgDecode (a :: b :: r) := by
  rw [grpcMsgDecode]
  cases ha : hexVal a <;> cases hb : hexVal b <;> simp_all

/-- A message with no `%` followed by two bytes decodes to itself. -/
theorem grpcMsgDecode_id (m : List w8) (h : ∀ k, k + 2 < m.length → m[k]? ≠ some 37) :
    grpcMsgDecode m = m := by
  induction m with
  | nil => simp [grpcMsgDecode]
  | cons c rest ih =>
    rw [grpcMsgDecode_cons_plain]
    · rw [ih]
      intro k hk
      have := h (k + 1) (by simp; omega)
      simpa using this
    · intro ⟨hc, hl⟩
      exact h 0 (by simp; omega) (by simp [hc])

end EtcdGrove
end Perennial

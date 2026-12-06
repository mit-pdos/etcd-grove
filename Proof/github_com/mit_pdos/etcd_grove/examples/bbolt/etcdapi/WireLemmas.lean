/-
Lean-first (no Rocq counterpart).

# etcdapi: the wire's lemmas (2026-12-06, W2 of `notes/bbolt-etcdapi-proof.md`)

Pure facts about `WireDefs.lean`'s encoders that the proofs of `wire.go`'s `enc`/`dec` methods share:
one byte more of `u64Le` (`enc.u64`'s loop) and of `leToU64` (`dec.u64`'s), the lengths of the
encodings. The two byte lemmas are `remote`'s (`Net/Proof/.../examples/lib/remote/{putU64,getU64}.lean`),
restated here because those are proof modules (import tiers).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireBuf
public import Perennial.Proof.encoding.binary.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open bbolt (Data BktData BoltEnt bktEnts)

/-- A loop counter below `n < 2^63` steps by one. -/
theorem uint_nat_succ_of_lt (i : w64) (n : Nat) (hn : n < 2 ^ 63) (h : uint.nat i < n) :
    uint.nat (i + W64 1) = uint.nat i + 1 := by word

open encoding.binary in
/-- An unsigned loop counter below a bound steps by one. -/
theorem uint_nat_succ_of_ltw (i n : w64) (h : uint.Z i < uint.Z n) :
    uint.nat (i + W64 1) = uint.nat i + 1 := by word

theorem uint_nat_lt_of_Z (i n : w64) (h : uint.Z i < uint.Z n) : uint.nat i < uint.nat n := by
  word

theorem uint_nat_W64_len {α : Type} (y : List α) (h : y.length < 2 ^ 63) :
    uint.nat (W64 y.length : w64) = y.length := by word

open encoding.binary in
/-- `u64Le x`'s byte `i` is `byte(x >> (8*i))`. -/
theorem u64Le_getElem' (x i : w64) (hi : uint.nat i < 8) :
    (u64Le x)[uint.nat i]? = some (W8 (uint.Z (x >>> (W64 8 * i)))) := by
  obtain ⟨n, hn, rfl⟩ : ∃ n : Nat, n < 8 ∧ i = W64 n := ⟨uint.nat i, hi, by word⟩
  have hn' : uint.nat (W64 n : w64) = n := by word
  rw [hn', u64Le_8]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | rfl | omega

/-- One more byte of `u64Le x`. -/
theorem u64Le_take_succ (x i : w64) (hi : uint.nat i < 8) :
    (u64Le x).take (uint.nat i + 1) =
      (u64Le x).take (uint.nat i) ++ [W8 (uint.Z (x >>> (W64 8 * i)))] := by
  rw [List.take_add_one, u64Le_getElem' x i hi]; rfl

theorem combine_append_single' (l : List w8) (v : w8) :
    LittleEndian.combine (l ++ [v]) = LittleEndian.combine l + v.toNat * 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [LittleEndian.combine]
  | cons a l ih =>
    simp only [List.cons_append, LittleEndian.combine, ih, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by omega, Nat.pow_add, Nat.mul_add,
      Nat.add_assoc]
    congr 2
    rw [Nat.mul_comm 256, Nat.mul_assoc]

open encoding.binary in
/-- One more byte of the little-endian decoding: `x | uint64(v) << (8*i)`. -/
theorem leToU64_take_succ' (bs : List w8) (i : w64) (v : w8) (hi : uint.nat i < 8)
    (hv : bs[uint.nat i]? = some v) :
    leToU64 (bs.take (uint.nat i + 1)) =
      leToU64 (bs.take (uint.nat i)) ||| (W64 (uint.Z v) <<< (W64 8 * i)) := by
  have hl : (bs.take (uint.nat i)).length = uint.nat i := by
    have : uint.nat i < bs.length := by
      rcases Nat.lt_or_ge (uint.nat i) bs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hv; cases hv
    simp; omega
  have hc := combine_bound (bs.take (uint.nat i))
  rw [hl] at hc
  have hlt : 2 ^ (8 * uint.nat i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have hv8 := v.isLt
  rw [List.take_add_one, hv, Option.toList_some, leToU64, leToU64Def, leToU64, leToU64Def,
    combine_append_single', hl]
  have hsh : (W64 8 * i).toNat = 8 * uint.nat i := by word
  have hw : (W64 (uint.Z v) : w64) = v.setWidth 64 := by
    simp only [W64, uint.Z, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  apply BitVec.eq_of_toNat_eq
  rw [hw, BitVec.shiftLeft_eq', hsh,
    toNat_or_shl _ v (8 * uint.nat i) (by rw [BitVec.toNat_ofNat]; omega) (by omega)]
  simp only [BitVec.toNat_ofNat]
  have : (v.toNat + 1) * 2 ^ (8 * uint.nat i) ≤ 256 * 2 ^ (8 * uint.nat i) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A slice's length, as the `uint64` the encoders write. -/
theorem w64_len_of_slice {α : Type} (sl : GoSlice) (l : List α)
    (h : l.length = sint.nat sl.len ∧ 0 ≤ sint.Z sl.len) : (W64 l.length : w64) = sl.len := by
  rw [h.1]; word

/-- A signed loop counter below a slice's length steps by one. -/
theorem sint_nat_succ_of_lt (k n : w64) (h0 : 0 ≤ sint.Z k) (h : sint.Z k < sint.Z n) :
    sint.nat (k + W64 1) = sint.nat k + 1 := by word

theorem sint_succ_le_of_lt (k n : w64) (h0 : 0 ≤ sint.Z k) (h : sint.Z k < sint.Z n) :
    0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ sint.Z n := by word

theorem encEnts_append (a b : List BoltEnt) : encEnts (a ++ b) = encEnts a ++ encEnts b := by
  simp [encEnts]

theorem encEnts_singleton (x : BoltEnt) : encEnts [x] = encStr x.1 ++ encStr x.2 := by
  simp [encEnts]

/-- Decoding an encoded string's header: its 8 bytes are the length. -/
theorem encStr_dec {bs y rest : List w8} (h : bs = encStr y ++ rest) (hb : bs.length < 2 ^ 63) :
    8 ≤ bs.length ∧ leToU64 (bs.take 8) = W64 y.length ∧ bs.drop 8 = y ++ rest ∧
      y.length < 2 ^ 63 := by
  subst h
  have hl : (u64Le (W64 y.length)).length = 8 := by simp [u64Le_length]
  simp only [encStr, encU64, List.append_assoc] at hb ⊢
  refine ⟨by rw [List.length_append, hl]; omega, ?_, ?_, ?_⟩
  · rw [List.take_left' hl, u64Le_to_word]
  · rw [List.drop_left' hl]
  · simp [hl] at hb; omega

/-- What `dec.u64` leaves, as `dec.str`/`dec.pairs`/... use it. -/
theorem u64_dec_facts {bs rest1 : List w8} {n : w64} {ok ok1 : Bool}
    (Hn : if 8 ≤ bs.length then n = leToU64 (bs.take 8) ∧ rest1 = bs.drop 8 ∧ ok1 = ok
      else n = W64 0 ∧ rest1 = bs ∧ ok1 = false) :
    rest1 <:+ bs ∧ (ok1 = true → ok = true) ∧
      (8 ≤ bs.length → n = leToU64 (bs.take 8) ∧ rest1 = bs.drop 8 ∧ ok1 = ok) := by
  split at Hn
  · obtain ⟨h1, rfl, rfl⟩ := Hn
    exact ⟨List.drop_suffix _ _, id, fun _ => ⟨h1, rfl, rfl⟩⟩
  · obtain ⟨_, rfl, rfl⟩ := Hn
    exact ⟨List.suffix_refl _, (fun h => by cases h), (fun h => absurd h (by assumption))⟩

/-- What a decoder of `enc` gives (`dec.str.spec`'s form): the rest a suffix, the flag never set, and on
an encoding the value, the rest and the flag back. -/
def DecStep {α : Type} (enc : α → List w8) (bs : List w8) (ok : Bool) (x : α) (rest' : List w8)
    (ok' : Bool) : Prop :=
  rest' <:+ bs ∧ (ok' = true → ok = true) ∧
    ∀ (y : α) (rest : List w8), bs = enc y ++ rest → x = y ∧ rest' = rest ∧ ok' = ok

theorem byte1_step {bs rest' : List w8} {ok ok' : Bool} {x : w8}
    (H : match bs with
      | b :: t => x = b ∧ rest' = t ∧ ok' = ok
      | [] => x = W8 0 ∧ rest' = [] ∧ ok' = false) : DecStep encByte bs ok x rest' ok' := by
  rcases bs with _ | ⟨b, t⟩
  · obtain ⟨rfl, rfl, rfl⟩ := H
    exact ⟨List.suffix_refl _, (fun h => by cases h), fun y rest h => by simp [encByte] at h⟩
  · obtain ⟨rfl, rfl, rfl⟩ := H
    refine ⟨List.suffix_cons _ _, id, fun y rest h => ?_⟩
    simp only [encByte, List.singleton_append, List.cons.injEq] at h
    exact ⟨h.1, h.2, rfl⟩

theorem u64_step {bs rest1 : List w8} {n : w64} {ok ok1 : Bool}
    (Hn : if 8 ≤ bs.length then n = leToU64 (bs.take 8) ∧ rest1 = bs.drop 8 ∧ ok1 = ok
      else n = W64 0 ∧ rest1 = bs ∧ ok1 = false) : DecStep encU64 bs ok n rest1 ok1 := by
  obtain ⟨hs, ho, h8⟩ := u64_dec_facts Hn
  refine ⟨hs, ho, fun y rest h => ?_⟩
  have hl : (u64Le y).length = 8 := by simp [u64Le_length]
  have hb : 8 ≤ bs.length := by rw [h]; simp only [encU64, List.length_append, hl]; omega
  obtain ⟨h1, h2, h3⟩ := h8 hb
  refine ⟨?_, ?_, h3⟩
  · rw [h1, h, encU64, List.take_left' hl, u64Le_to_word]
  · rw [h2, h, encU64, List.drop_left' hl]

theorem encEnts_cons (a : BoltEnt) (t : List BoltEnt) :
    encEnts (a :: t) = encStr a.1 ++ (encStr a.2 ++ encEnts t) := by
  simp [encEnts]

theorem encStr_length_ge (s : GoString) : 8 ≤ (encStr s).length := by
  simp [encStr, encU64, u64Le_length]

theorem encEnts_length_ge (y : List BoltEnt) : y.length ≤ (encEnts y).length := by
  induction y with
  | nil => simp
  | cons a t ih =>
    rw [encEnts_cons]; simp only [List.length_append, List.length_cons]
    have := encStr_length_ge a.1; omega

/-- `dec.pairs`'s loop: one more entry read (two `str`s) on an encoding. -/
theorem pairs_step {r r1 r2 rest : List w8} {y E : List BoltEnt} {k : Nat} {okc o1 o2 : Bool}
    {s1 s2 : GoString} (hk : k < y.length) (hE : E = y.take k) (hr : r = encEnts (y.drop k) ++ rest)
    (D1 : DecStep encStr r okc s1 r1 o1) (D2 : DecStep encStr r1 o1 s2 r2 o2) :
    o2 = okc ∧ E ++ [(s1, s2)] = y.take (k + 1) ∧ r2 = encEnts (y.drop (k + 1)) ++ rest := by
  have hd : y.drop k = y[k] :: y.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hd, encEnts_cons] at hr
  simp only [List.append_assoc] at hr
  obtain ⟨rfl, rfl, rfl⟩ := D1.2.2 _ _ hr
  obtain ⟨rfl, rfl, rfl⟩ := D2.2.2 _ _ rfl
  refine ⟨rfl, ?_, rfl⟩
  rw [hE, List.take_add_one, List.getElem?_eq_getElem hk]; rfl

/-- `dec.pairs`'s loop, ended after the count. -/
theorem pairs_exit {r rest : List w8} {y E : List BoltEnt} {k : Nat} (hk : k = y.length)
    (hE : E = y.take k) (hr : r = encEnts (y.drop k) ++ rest) : E = y ∧ r = rest := by
  subst hk; rw [List.take_length] at hE; rw [List.drop_length] at hr
  exact ⟨hE, by simpa [encEnts] using hr⟩

/-- `dec.pairs`'s count, on an encoding. -/
theorem pairs_init {bs rest1 rest : List w8} {y : List BoltEnt} {n : w64} {ok ok1 : Bool}
    (D : DecStep encU64 bs ok n rest1 ok1) (hb : bs.length < 2 ^ 63) (h : bs = encPairs y ++ rest) :
    ok1 = ok ∧ n = W64 y.length ∧ rest1 = encEnts y ++ rest ∧ y.length < 2 ^ 63 := by
  have hl := encEnts_length_ge y
  have hbl : (encEnts y).length ≤ bs.length := by rw [h]; simp [encPairs]; omega
  simp only [encPairs, List.append_assoc] at h
  obtain ⟨h1, h2, h3⟩ := D.2.2 _ _ h
  exact ⟨h3, h1, h2, by omega⟩

/-- What a decoder with a loop gives (`dec.pairs.spec`'s form): as `DecStep`, but only from `ok`. -/
def DecStepOk {α : Type} (enc : α → List w8) (bs : List w8) (ok : Bool) (x : α) (rest' : List w8)
    (ok' : Bool) : Prop :=
  rest' <:+ bs ∧ (ok' = true → ok = true) ∧
    ∀ (y : α) (rest : List w8), ok = true → bs = enc y ++ rest → x = y ∧ rest' = rest ∧ ok' = true

theorem bool1_step {bs rest' : List w8} {ok ok' : Bool} {x : Bool}
    (H : match bs with
      | b :: t => x = decide (b ≠ W8 0) ∧ rest' = t ∧ ok' = ok
      | [] => x = false ∧ rest' = [] ∧ ok' = false) : DecStep encBool bs ok x rest' ok' := by
  rcases bs with _ | ⟨b, t⟩
  · obtain ⟨rfl, rfl, rfl⟩ := H
    exact ⟨List.suffix_refl _, (fun h => by cases h), fun y rest h => by simp [encBool] at h⟩
  · obtain ⟨rfl, rfl, rfl⟩ := H
    refine ⟨List.suffix_cons _ _, id, fun y rest h => ?_⟩
    simp only [encBool, List.singleton_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, rfl, rfl⟩
    cases y <;> decide

/-- A dump's buckets as `enc.result` writes them after their count. -/
def encBkts (d : List (GoString × List BoltEnt)) : List w8 :=
  (d.map fun b => encStr b.1 ++ encPairs b.2).flatten

theorem encDump_eq (d : List (GoString × List BoltEnt)) :
    encDump d = encU64 (W64 d.length) ++ encBkts d := rfl

theorem encBkts_cons (a : GoString × List BoltEnt) (t : List (GoString × List BoltEnt)) :
    encBkts (a :: t) = encStr a.1 ++ (encPairs a.2 ++ encBkts t) := by
  simp [encBkts]

theorem encBkts_length_ge (y : List (GoString × List BoltEnt)) : y.length ≤ (encBkts y).length := by
  induction y with
  | nil => simp
  | cons a t ih =>
    rw [encBkts_cons]; simp only [List.length_append, List.length_cons]
    have := encStr_length_ge a.1; omega

/-- `dec.result`'s fields and count, on an encoding. -/
theorem result_init {bs r0 r1 r2 r3 r4 rest : List w8} {y : ResA} {ok ok0 ok1 ok2 ok3 ok4 : Bool}
    {k : w8} {f : Bool} {v : GoString} {es : List BoltEnt} {n : w64}
    (D0 : DecStep encByte bs ok k r0 ok0) (D1 : DecStep encBool r0 ok0 f r1 ok1)
    (D2 : DecStep encStr r1 ok1 v r2 ok2) (D3 : DecStepOk encPairs r2 ok2 es r3 ok3)
    (D4 : DecStep encU64 r3 ok3 n r4 ok4) (hb : bs.length < 2 ^ 63) (hok : ok = true)
    (h : bs = encResult y ++ rest) :
    k = y.code ∧ f = y.found ∧ v = y.val ∧ es = y.pairs ∧ ok4 = true ∧
      n = W64 y.dump.length ∧ r4 = encBkts y.dump ++ rest ∧ y.dump.length < 2 ^ 63 := by
  have hl := encBkts_length_ge y.dump
  have hbl : (encBkts y.dump).length ≤ bs.length := by
    rw [h]; simp [encResult, encDump_eq]; omega
  simp only [encResult, encDump_eq, List.append_assoc] at h
  obtain ⟨rfl, rfl, rfl⟩ := D0.2.2 _ _ h
  obtain ⟨rfl, rfl, rfl⟩ := D1.2.2 _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := D2.2.2 _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := D3.2.2 _ _ hok rfl
  obtain ⟨rfl, rfl, rfl⟩ := D4.2.2 _ _ rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩

/-- `dec.result`'s loop: one more bucket read (a `str` and `pairs`) on an encoding. -/
theorem dump_step {r r1 r2 rest : List w8} {y E : List (GoString × List BoltEnt)} {k : Nat}
    {okc o1 o2 : Bool} {s : GoString} {es : List BoltEnt} (hk : k < y.length) (hE : E = y.take k)
    (hr : r = encBkts (y.drop k) ++ rest) (hokc : okc = true)
    (D1 : DecStep encStr r okc s r1 o1) (D2 : DecStepOk encPairs r1 o1 es r2 o2) :
    o2 = true ∧ E ++ [(s, es)] = y.take (k + 1) ∧ r2 = encBkts (y.drop (k + 1)) ++ rest := by
  have hd : y.drop k = y[k] :: y.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hd, encBkts_cons] at hr
  simp only [List.append_assoc] at hr
  obtain ⟨rfl, rfl, rfl⟩ := D1.2.2 _ _ hr
  obtain ⟨rfl, rfl, rfl⟩ := D2.2.2 _ _ hokc rfl
  refine ⟨rfl, ?_, rfl⟩
  rw [hE, List.take_add_one, List.getElem?_eq_getElem hk]; rfl

theorem dump_exit {r rest : List w8} {y E : List (GoString × List BoltEnt)} {k : Nat}
    (hk : k = y.length) (hE : E = y.take k) (hr : r = encBkts (y.drop k) ++ rest) :
    E = y ∧ r = rest := by
  subst hk; rw [List.take_length] at hE; rw [List.drop_length] at hr
  exact ⟨hE, by simpa [encBkts] using hr⟩

/-- `recv`'s frame: an 8-byte header that decodes to the body's length, then the body. -/
theorem recv_frame (hdr bd : List w8) (n : w64) (hh : hdr.length = 8) (hn : leToU64 (hdr.take 8) = n)
    (hbd : bd.length = uint.nat n) : hdr ++ bd = frame bd := by
  have h1 : hdr.take 8 = hdr := List.take_of_length_le (by omega)
  rw [h1] at hn
  have h2 : (W64 bd.length : w64) = n := by rw [hbd]; word
  show hdr ++ bd = u64Le (W64 bd.length) ++ bd
  rw [h2, ← hn, leToU64_le hdr hh]

theorem uint_nat_le_of_not_gt (n : w64) (m : Nat) (hm : m < 2 ^ 63)
    (h : ¬ uint.Z (W64 m : w64) < uint.Z n) :
    uint.nat n ≤ m ∧ 0 ≤ sint.Z n ∧ sint.nat n = uint.nat n := by
  refine ⟨?_, ?_, ?_⟩ <;> word

/-- A one-letter slice `s[i:i+1]` of a short string, at an index in range: in bounds, a letter of `s`. -/
theorem letter_slice (s : List w8) (i : w64) (hi : 0 ≤ sint.Z i ∧ sint.Z i < s.length)
    (hs : s.length < 2 ^ 62) :
    (0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ s.length) ∧
    ∃ c ∈ s, (s.drop (sint.nat i)).take (sint.nat (i + W64 1) - sint.nat i) = [c] := by
  have h1 : sint.Z (i + W64 1) = sint.Z i + 1 := by word
  have h2 : sint.nat (i + W64 1) - sint.nat i = 1 := by word
  have h3 : sint.nat i < s.length := by word
  refine ⟨⟨hi.1, by omega, by omega⟩, s[sint.nat i], List.getElem_mem h3, ?_⟩
  rw [h2, List.drop_eq_getElem_cons h3]; rfl

/-- `randomValue`'s fill loop: setting index `k` of `c`s then zeroes. -/
theorem fill_set {α} (c z : α) (k n : Nat) (hk : k < n) :
    (List.replicate k c ++ List.replicate (n - k) z).set k c =
      List.replicate (k + 1) c ++ List.replicate (n - (k + 1)) z := by
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self]
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  rw [hm, show n - (k + 1) = m by omega, List.replicate_succ, List.set_cons_zero,
    List.replicate_succ', List.append_assoc, List.singleton_append]

theorem fill_get {α} (c z : α) (k n : Nat) (hk : k < n) :
    (List.replicate k c ++ List.replicate (n - k) z)[k]? = some z := by
  rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
    List.getElem?_replicate]
  simp; omega

theorem fill_bound {α} (c z : α) (k : w64) (n : Nat) (h0 : 0 ≤ sint.Z k) (hk : sint.nat k < n) :
    0 ≤ sint.Z k ∧
      sint.Z k < ((List.replicate (sint.nat k) c ++ List.replicate (n - sint.nat k) z).length : Int) := by
  simp only [List.length_append, List.length_replicate]
  refine ⟨h0, ?_⟩
  have : (sint.nat k : Int) = sint.Z k := Int.toNat_of_nonneg h0
  omega

/-- `randomValue`'s letter `'a' + rand.Intn(4)`. -/
theorem letter_of_intn (y : w64) (hy : 0 ≤ sint.Z y ∧ sint.Z y < sint.Z (W64 4)) :
    (W8 (sint.Z (W64 97 + y)) : w8) ∈ ([97#8, 98#8, 99#8, 100#8] : List w8) := by
  have h : sint.Z (W64 97 + y) = 97 + sint.Z y := by word
  have h4 : sint.Z (W64 4) = 4 := rfl
  rw [h]
  have : sint.Z y = 0 ∨ sint.Z y = 1 ∨ sint.Z y = 2 ∨ sint.Z y = 3 := by omega
  rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide

/-- `randomOp`'s kinds: `byte(rand.Intn(opSnapshot+1))`, and in a writable transaction
`byte(rand.Intn(opDeleteBucket))`, past `opSnapshot` shifted by one. -/
theorem kind_ro (x : w64) (h : 0 ≤ sint.Z x ∧ sint.Z x < sint.Z (W64 (uint.Z (W8 5)) + W64 1)) :
    (W8 (sint.Z x) : w8).toNat ≤ 5 := by
  have h6 : sint.Z (W64 (uint.Z (W8 5)) + W64 1) = 6 := by decide
  rw [h6] at h
  show uint.nat (W8 (sint.Z x) : w8) ≤ 5
  word

theorem kind_w_lo (x : w64) (h : 0 ≤ sint.Z x ∧ sint.Z x < sint.Z (W64 (uint.Z (W8 9))))
    (hl : ¬ uint.Z (W8 5 : w8) ≤ uint.Z (W8 (sint.Z x) : w8)) :
    (W8 (sint.Z x) : w8).toNat ≤ 9 ∧ (W8 (sint.Z x) : w8) ≠ W8 5 := by
  have h9 : sint.Z (W64 (uint.Z (W8 9))) = 9 := by decide
  rw [h9] at h
  refine ⟨?_, fun he => hl (by rw [he]; exact Int.le_refl _)⟩
  show uint.nat (W8 (sint.Z x) : w8) ≤ 9
  word

theorem kind_w_hi (x : w64) (h : 0 ≤ sint.Z x ∧ sint.Z x < sint.Z (W64 (uint.Z (W8 9))))
    (hl : uint.Z (W8 5 : w8) ≤ uint.Z (W8 (sint.Z x) : w8)) :
    (W8 (sint.Z x) + W8 1 : w8).toNat ≤ 9 ∧ (W8 (sint.Z x) + W8 1 : w8) ≠ W8 5 := by
  have h9 : sint.Z (W64 (uint.Z (W8 9))) = 9 := by decide
  rw [h9] at h
  have h1 : uint.Z (W8 (sint.Z x) + W8 1 : w8) = uint.Z (W8 (sint.Z x) : w8) + 1 := by word
  have h2 : uint.Z (W8 (sint.Z x) : w8) ≤ 8 := by word
  have h5 : uint.Z (W8 5 : w8) = 5 := rfl
  refine ⟨?_, fun he => ?_⟩
  · show uint.nat (W8 (sint.Z x) + W8 1 : w8) ≤ 9
    word
  · have := congrArg (fun v : w8 => uint.Z v) he
    omega

/-- `history.now`'s clock: the increment of a reading `c` below `2^63 - 1`. -/
theorem w64_add_one (c : Nat) : (W64 (c : Int) + W64 1 : w64) = W64 ((c + 1 : Nat) : Int) := by
  word

theorem w64_succ_facts (c : Nat) (hc : c + 1 < 2 ^ 63) :
    (W64 ((c + 1 : Nat) : Int) : w64).toNat = c + 1 ∧ 0 < sint.Z (W64 ((c + 1 : Nat) : Int) : w64) := by
  constructor <;> word

section ops
variable [GooseExts]

theorem encOp_length_ge (o : EOp) : 1 ≤ (encOp o).length := by
  simp [encOp, encByte]

theorem encOpsL_length_ge (y : List EOp) : y.length ≤ ((y.map encOp).flatten).length := by
  induction y with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have := encOp_length_ge a; omega

/-- `dec.ops`'s count, on an encoding. -/
theorem ops_init {bs rest1 rest : List w8} {y : List EOp} {n : w64} {ok ok1 : Bool}
    (D : DecStep encU64 bs ok n rest1 ok1) (hb : bs.length < 2 ^ 63) (h : bs = encOps y ++ rest) :
    ok1 = ok ∧ n = W64 y.length ∧ rest1 = (y.map encOp).flatten ++ rest ∧ y.length < 2 ^ 63 := by
  have hl := encOpsL_length_ge y
  have hbl : ((y.map encOp).flatten).length ≤ bs.length := by rw [h]; simp [encOps]; omega
  simp only [encOps, List.append_assoc] at h
  obtain ⟨h1, h2, h3⟩ := D.2.2 _ _ h
  exact ⟨h3, h1, h2, by omega⟩

/-- `dec.ops`'s loop: one more operation read on an encoding. -/
theorem ops_step {r r1 rest : List w8} {y E : List EOp} {k : Nat} {okc o1 : Bool} {x : EOp}
    (hk : k < y.length) (hE : E = y.take k) (hr : r = ((y.drop k).map encOp).flatten ++ rest)
    (D1 : DecStep encOp r okc x r1 o1) :
    o1 = okc ∧ E ++ [x] = y.take (k + 1) ∧ r1 = ((y.drop (k + 1)).map encOp).flatten ++ rest := by
  have hd : y.drop k = y[k] :: y.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hd] at hr
  simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hr
  obtain ⟨rfl, rfl, rfl⟩ := D1.2.2 _ _ hr
  refine ⟨rfl, ?_, rfl⟩
  rw [hE, List.take_add_one, List.getElem?_eq_getElem hk]; rfl

theorem ops_exit {r rest : List w8} {y E : List EOp} {k : Nat} (hk : k = y.length)
    (hE : E = y.take k) (hr : r = ((y.drop k).map encOp).flatten ++ rest) : E = y ∧ r = rest := by
  subst hk; rw [List.take_length] at hE; rw [List.drop_length] at hr
  exact ⟨hE, by simpa using hr⟩

end ops

end bbolt_etcdapi
end EtcdGrove
end Perennial

/-
Pure facts of protobuf's wire format that the text encoder's proofs need: a group's end tag cut off
(`groupTrim`), and the unknown fields a decoder keeps as `WFields` (`wfields_of_ufWire`).
-/
module

public import Net.Proof.models_lab.pbtext.Defs
public import Proof.google_golang_org.protobuf.proto.WireRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace TextWire

theorem varintVal_lt : ∀ bs : List w8, varintVal bs < 128 ^ bs.length
  | [] => by simp [varintVal]
  | b :: bs => by
    have := varintVal_lt bs
    simp only [varintVal, List.length_cons, Nat.pow_succ]
    omega

theorem varintVal_zeros : ∀ bs : List w8, (∀ (i : Nat) (h : i < bs.length), (bs[i]).toNat % 128 = 0) →
    varintVal bs = 0
  | [], _ => rfl
  | b :: bs, h => by
    have h0 := h 0 (by simp)
    have := varintVal_zeros bs (fun i hi => h (i + 1) (by simpa using hi))
    simp only [List.getElem_cons_zero] at h0
    simp only [varintVal, h0, this]

/-- Trailing bytes without payload bits do not count. -/
theorem varintVal_take : ∀ (bs : List w8) (k : Nat),
    (∀ (i : Nat) (h : i < bs.length), k ≤ i → (bs[i]).toNat % 128 = 0) →
    varintVal (bs.take k) = varintVal bs
  | [], k, _ => by simp
  | b :: bs, 0, h => by
    rw [List.take_zero, varintVal_zeros (b :: bs) (fun i hi => h i hi (Nat.zero_le _))]; rfl
  | b :: bs, k + 1, h => by
    have := varintVal_take bs k (fun i hi hk => h (i + 1) (by simpa using hi) (by omega))
    simp only [List.take_succ_cons, varintVal, this]

theorem varintVal_ge : ∀ (bs : List w8) (k : Nat) (h : k < bs.length), (bs[k]).toNat % 128 ≠ 0 →
    128 ^ k ≤ varintVal bs
  | b :: bs, 0, _, h => by
    simp only [List.getElem_cons_zero] at h
    simp only [varintVal, Nat.pow_zero]; omega
  | b :: bs, k + 1, hl, h => by
    have := varintVal_ge bs k (by simpa using hl) (by simpa using h)
    simp only [varintVal, Nat.pow_succ]; omega

theorem varintSize_eq (n : Nat) : varintSize n = if n < 128 then 1 else varintSize (n / 128) + 1 := by
  unfold varintSize
  rw [varintEnc]
  split <;> simp

theorem varintSize_le_of_lt : ∀ (s n : Nat), n < 128 ^ (s + 1) → varintSize n ≤ s + 1
  | 0, n, h => by rw [varintSize_eq]; simp at h; simp [h]
  | s + 1, n, h => by
    rw [varintSize_eq]
    split
    · omega
    · have := varintSize_le_of_lt s (n / 128) (by
        rw [Nat.pow_succ] at h; exact (Nat.div_lt_iff_lt_mul (by decide)).2 h)
      omega

theorem le_varintSize : ∀ (s n : Nat), 128 ^ s ≤ n → s + 1 ≤ varintSize n
  | 0, n, _ => by rw [varintSize_eq]; split <;> omega
  | s + 1, n, h => by
    have hp : 1 ≤ 128 ^ s := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ] at h
    rw [varintSize_eq, if_neg (by omega)]
    have := le_varintSize s (n / 128) ((Nat.le_div_iff_mul_le (by decide)).2 h)
    omega

/-- An end-group tag has the size of the field number's own varint (the wire type's bits do not add one). -/
theorem varintSize_endTag (num : Nat) : varintSize (num * 8 + 4) = varintSize (num * 8) := by
  rw [varintSize_eq (num * 8 + 4), varintSize_eq (num * 8), show (num * 8 + 4) / 128 = num * 8 / 128 by omega]
  split <;> split <;> omega

/-- **`groupBody`'s trimming of an end-group tag**: a prefix that leaves only bytes without payload bits
holds the minimal tag's size, and exactly that once its last byte has some. -/
theorem groupTrim {num : Nat} {etag : List w8} (h : TagOk false num 4 etag) (k : Nat) (hk : k ≤ etag.length)
    (hz : ∀ (i : Nat) (h : i < etag.length), k ≤ i → (etag[i]).toNat % 128 = 0) :
    1 ≤ varintSize (num * 8) ∧ varintSize (num * 8) ≤ k ∧
    (∀ h' : k - 1 < etag.length, (etag[k - 1]).toNat % 128 ≠ 0 → k = varintSize (num * 8)) := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Bool.false_eq_true, ite_false] at h3
  have hv := varintVal_take etag k hz
  have hlt := varintVal_lt (etag.take k)
  rw [hv, h3.2, List.length_take, Nat.min_eq_left hk] at hlt
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hlt
    · exact h
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hs := varintSize_le_of_lt s _ hlt
  rw [varintSize_endTag] at hs
  refine ⟨by rw [varintSize_eq]; split <;> omega, hs, ?_⟩
  intro h' hb
  have hg := le_varintSize _ _ (varintVal_ge etag _ h' hb)
  rw [h3.2, varintSize_endTag] at hg
  omega

theorem varintEnc_val (n : Nat) : varintVal (varintEnc n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 128
    · rw [Wire.varintEnc_lt128 h]
      simp only [varintVal, Wire.w8_toNat_of_lt (by omega : n < 256)]; omega
    · rw [Wire.varintEnc_ge128 h]
      simp only [varintVal, ih (n / 128) (by omega), Wire.w8_toNat_of_lt (by omega : n % 128 + 128 < 256)]
      omega

theorem varintEnc_cont (n : Nat) : (∀ (i : Nat) (b : w8), i + 1 < (varintEnc n).length →
      (varintEnc n)[i]? = some b → 128 ≤ b.toNat) ∧
    (∀ b, (varintEnc n).getLast? = some b → b.toNat < 128) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 128
    · rw [Wire.varintEnc_lt128 h]
      refine ⟨fun i b hi => absurd hi (by simp), fun b hb => ?_⟩
      simp only [List.getLast?_singleton, Option.some.injEq] at hb
      subst hb
      rw [Wire.w8_toNat_of_lt (by omega)]; exact h
    · obtain ⟨h1, h2⟩ := ih (n / 128) (by omega)
      rw [Wire.varintEnc_ge128 h]
      refine ⟨fun i b hi hb => ?_, fun b hb => ?_⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          rw [Wire.w8_toNat_of_lt (by omega)]; omega
        | succ i => exact h1 i b (by simpa using hi) (by simpa using hb)
      · refine h2 b ?_
        have hne := Wire.varintEnc_ne_nil (n / 128)
        cases hx : varintEnc (n / 128) with
        | nil => exact absurd hx hne
        | cons c cs => rw [hx, List.getLast?_cons_cons] at hb; exact hb

theorem isVarint_enc (n : Nat) (h : n < 2 ^ 64) : IsVarint (varintEnc n) := by
  obtain ⟨h1, h2⟩ := varintEnc_cont n
  refine ⟨?_, varintSize_le_of_lt 9 n (by omega), ?_, h2, by rw [varintEnc_val]; exact h⟩
  · exact List.length_pos_iff.2 (Wire.varintEnc_ne_nil n)
  · intro i hi
    exact h1 i _ hi (List.getElem?_eq_getElem (by omega))

theorem tagOk_weaken {num wt : Nat} {tg : List w8} (h : TagOk true num wt tg) (hw : wt < 8) :
    TagOk false num wt tg := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [ite_true] at h2 h3
  subst h3
  exact ⟨h1, by simp; omega, by
    simpa using ⟨isVarint_enc _ (by omega), varintEnc_val _⟩⟩

/-- Fields nested at most `d` deep are at most `d'` deep. -/
theorem wfields_mono {d d' : Nat} {bs : List w8} (h : WFields d bs) (hd : d ≤ d') : WFields d' bs := by
  refine WFields.rec
    (motive_1 := fun d num wt v _ => ∀ d', d ≤ d' → WVal d' num wt v)
    (motive_2 := fun d body _ => ∀ d', d ≤ d' → WFields d' body)
    ?varint ?i64 ?len ?group ?i32 ?nil ?cons h d' hd
  case varint => intro d num bs h d' _; exact .varint _ _ _ h
  case i64 => intro d num bs h d' _; exact .i64 _ _ _ h
  case len => intro d num p b h1 h2 d' _; exact .len _ _ _ _ h1 h2
  case group =>
    intro d num body etag _ he ih d' hd
    obtain ⟨d2, rfl⟩ : ∃ d2, d' = d2 + 1 := ⟨d' - 1, by omega⟩
    exact .group _ _ _ _ (ih d2 (by omega)) he
  case i32 => intro d num bs h d' _; exact .i32 _ _ _ h
  case nil => intro d d' _; exact .nil _
  case cons => intro d num wt tag v rest ht _ _ ihv ihr d' hd; exact .cons _ _ _ _ _ _ ht (ihv d' hd) (ihr d' hd)

/-- **What a decoder keeps as unknown fields is whole fields**, whatever the schema. -/
theorem wfields_of_ufWire {s : FieldSchema} {uf : List w8} (h : ufWire s uf) : WFields 10001 uf := by
  induction h with
  | nil => exact .nil _
  | cons num wt tag v rest ht hv _ _ ih =>
    have hw := Wire.wval_wt hv
    exact .cons _ _ _ _ _ _ (tagOk_weaken ht (by omega)) hv ih

/-- `n - 1` of an unsigned word. -/
theorem wordPred {nw : w64} {a k : Nat} (h : uint.nat nw = a + k) (hk : 1 ≤ k) :
    uint.nat (nw - W64 1) = a + (k - 1) := by
  have := nw.isLt
  have h : nw.toNat = a + k := h
  show (nw - W64 1).toNat = a + (k - 1)
  simp only [W64, BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

/-- `n - k` of an unsigned word. -/
theorem wordSub {nw : w64} {a k : Nat} (h : uint.nat nw = a + k) : nw - W64 (k : Int) = W64 (a : Int) := by
  have := nw.isLt
  have h : nw.toNat = a + k := h
  apply BitVec.eq_of_toNat_eq
  simp only [W64, BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

/-- **A field's value, by wire type**: what `WriteUnknown` reads of it. -/
theorem wval_read {num wt : Nat} {v rest : List w8} (h : WVal 10001 num wt v) :
    (wt = 0 ∧ ∃ x, Wire.readVarint (v ++ rest) = some (x, rest)) ∨
    (wt = 1 ∧ v.length = 8 ∧ ∃ x, Wire.readFixed 8 (v ++ rest) = some (x, rest)) ∨
    (wt = 2 ∧ ∃ body, Wire.readLen (v ++ rest) = some (body, rest) ∧ body.length ≤ v.length) ∨
    (wt = 3 ∧ Wire.skipE 10001 num 3 (v ++ rest) = some rest ∧
      ∃ body etag, v = body ++ etag ∧ WFields 10001 body ∧ TagOk false num 4 etag) ∨
    (wt = 5 ∧ v.length = 4 ∧ ∃ x, Wire.readFixed 4 (v ++ rest) = some (x, rest)) := by
  have hs := Wire.skip_wval h ((v ++ rest).length + 1) rest (by simp; omega)
  cases h with
  | varint _ _ _ h => exact .inl ⟨rfl, _, Wire.readVarint_isVarint h rest⟩
  | i64 _ _ _ h => exact .inr (.inl ⟨rfl, h, _, Wire.readFixed_exact 8 v rest h⟩)
  | len _ _ p b h1 h2 => exact .inr (.inr (.inl ⟨rfl, _, Wire.readLen_exact p b rest h1 h2, by simp⟩))
  | group d _ body etag hb he =>
    exact .inr (.inr (.inr (.inl ⟨rfl, hs, body, etag, rfl, wfields_mono hb (by omega), he⟩)))
  | i32 _ _ _ h => exact .inr (.inr (.inr (.inr ⟨rfl, h, _, Wire.readFixed_exact 4 v rest h⟩)))

/-- **The first of whole fields**: its tag read, its value, and the fields after it. -/
theorem wfields_step {bs : List w8} (h : WFields 10001 bs) (hne : bs ≠ []) :
    ∃ (num wt : Nat) (tag v rest : List w8), bs = tag ++ (v ++ rest) ∧ 1 ≤ tag.length ∧
      Wire.readTag (2 ^ 31) bs = some (num, wt, v ++ rest) ∧ WVal 10001 num wt v ∧ WFields 10001 rest := by
  cases h with
  | nil => exact absurd rfl hne
  | cons _ num wt tag v rest ht hv hr =>
    have hw := Wire.wval_wt hv
    refine ⟨num, wt, tag, v, rest, List.append_assoc _ _ _, List.length_pos_iff.2 (Wire.tagOk_ne_nil ht), ?_, hv, hr⟩
    rw [List.append_assoc]
    exact Wire.readTag_inner _ ht (by omega)

end TextWire
end EtcdGrove
end Perennial

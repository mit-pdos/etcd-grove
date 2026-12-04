/-
**The wire format of an `authpb.UserAddOptions`** (#37 S4.3 batch F, 2026-12-03; by the S4.1 recipe from
`PbPutRequestWire.lean`, field list driven): its wire content, the bytes protobuf-go writes for it,
protobuf's size formula and what `proto.Unmarshal` makes of bytes, as transparent Lean functions over
`Wire.lean`, with the round trip. Pure (no Go type); the message type over them is `PbUserAddOptions.lean`.

`api/authpb/auth.proto` (proto3):

    message UserAddOptions { bool no_password = 1; }

As `PutRequest`'s (`PbPutRequestWire.lean`'s header): a field written iff not its zero value, in number
order, then the unknown fields verbatim; `int64` as its 64-bit two's complement varint, `bool` as `1`;
the decoder writes each known record, the last one winning, and keeps every other record in the
unknown fields.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The content and its encoding -/

/-- **A `UserAddOptions`'s wire content**: its fields' values and the unknown fields' bytes. -/
structure UserAddOptsC where
  noPassword : Bool
  uf : List w8

/-- A `UserAddOptions`'s fields as `Wire.lean`'s records, in number order. -/
def userAddOptsRecs (c : UserAddOptsC) : List (Nat × Wire.FVal) :=
  boolF 1 c.noPassword

/-- **The bytes protobuf-go writes for a `UserAddOptions` holding `c`.** -/
def userAddOptsEnc (c : UserAddOptsC) : List w8 := Wire.encode (userAddOptsRecs c) c.uf

/-- **protobuf's size of a `UserAddOptions`** (`proto.Size`, the generated `PbModelSize`'s sum). -/
def userAddOptsSize (c : UserAddOptsC) : Nat :=
  (if c.noPassword then 2 else 0) + c.uf.length

/-! ## The encoding's length -/

/-- **The encoding's length is the size.** -/
theorem userAddOptsEnc_length (c : UserAddOptsC) : (userAddOptsEnc c).length = userAddOptsSize c := by
  unfold userAddOptsEnc userAddOptsRecs userAddOptsSize
  simp only [Wire.encode_length, Wire.encFields_append, List.length_append]
  rw [boolF_length 1 (by decide)]

/-- **`userAddOptsEnc` field by field**, as the generated `PbModelAppend` writes it. -/
theorem userAddOptsEnc_unfold (c : UserAddOptsC) :
    userAddOptsEnc c =
      (if c.noPassword then Wire.tag 1 0 ++ varintEnc 1 else []) ++ c.uf := by
  unfold userAddOptsEnc userAddOptsRecs Wire.encode
  try simp only [Wire.encFields_append, List.append_assoc]
  unfold boolF
  cases c.noPassword <;> simp [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload] <;>
    (repeat' split) <;> (try (exfalso; simp_all; done)) <;>
    simp_all [Wire.encFields, Wire.record, Wire.FVal.wt, Wire.FVal.payload]

/-! ## The decoding -/

/-- A known record's value written into the content (`PbModelDecodeField`'s known cases). -/
def userAddOptsApplyK (c : UserAddOptsC) (p : Nat × Wire.FVal) : UserAddOptsC :=
  match p with
  | (1, .varint n) => { c with noPassword := decide (n ≠ 0) }
  | _ => c

/-- **Decoded records and unknown fields merged into `c`**: the records in order, the unknown fields
appended. -/
def userAddOptsMerge (c : UserAddOptsC) (p : List (Nat × Wire.FVal) × List w8) : UserAddOptsC :=
  { p.1.foldl userAddOptsApplyK c with uf := c.uf ++ p.2 }

/-- **`bs` decoded into a `UserAddOptions` holding `c`** (merging), or `none` where it errs. -/
def userAddOptsDecodeInto (c : UserAddOptsC) (bs : List w8) : Option UserAddOptsC :=
  (Wire.decode userAddOptsSchema bs).map (userAddOptsMerge c)

/-- The empty `UserAddOptions` (`UserAddOptions{}`). -/
def userAddOptsEmpty : UserAddOptsC := ⟨false, []⟩

/-- **`proto.Unmarshal` into a `UserAddOptions`**: what it then holds exactly, or `none` where it returns an
error. -/
def userAddOptsDecodeC (bs : List w8) : Option UserAddOptsC := userAddOptsDecodeInto userAddOptsEmpty bs

/-- One record's value, after its tag numbered `num` of wire type `wt` (`PbModelDecodeField`). -/
def userAddOptsStep (c : UserAddOptsC) (num wt : Nat) (bs : List w8) : Option (UserAddOptsC × List w8) :=
  if Wire.known userAddOptsSchema num wt then
    (Wire.readKnown wt bs).map fun p => (userAddOptsApplyK c (num, p.1), p.2)
  else
    (Wire.skipE 10001 num wt bs).map fun r =>
      ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r)

theorem userAddOptsApplyK_uf (c : UserAddOptsC) (p : Nat × Wire.FVal) : (userAddOptsApplyK c p).uf = c.uf := by
  unfold userAddOptsApplyK; split <;> rfl

theorem foldl_userAddOptsApplyK_uf (ks : List (Nat × Wire.FVal)) : ∀ (c : UserAddOptsC) (u : List w8),
    ks.foldl userAddOptsApplyK { c with uf := u } = { ks.foldl userAddOptsApplyK c with uf := u } := by
  induction ks with
  | nil => intro c u; rfl
  | cons p ks ih =>
    intro c u
    simp only [List.foldl_cons]
    have : userAddOptsApplyK { c with uf := u } p = { userAddOptsApplyK c p with uf := u } := by
      unfold userAddOptsApplyK; split <;> rfl
    rw [this, ih]

theorem userAddOptsDecodeInto_nil (c : UserAddOptsC) : userAddOptsDecodeInto c [] = some c := by
  simp [userAddOptsDecodeInto, Wire.decode_nil, userAddOptsMerge]

/-- **The decoder's loop body** (`PbModelDecode`'s), on a non-empty input. -/
theorem userAddOptsDecodeInto_step (c : UserAddOptsC) (bs : List w8) (hne : bs ≠ []) :
    userAddOptsDecodeInto c bs =
      match Wire.readTag (2 ^ 29) bs with
      | none => none
      | some (num, wt, r) =>
        if wt = 4 then none
        else
          match userAddOptsStep c num wt r with
          | none => none
          | some (c', r') => userAddOptsDecodeInto c' r' := by
  unfold userAddOptsDecodeInto
  rw [Wire.decode_step _ _ hne]
  cases ht : Wire.readTag (2 ^ 29) bs with
  | none => rfl
  | some t =>
    obtain ⟨num, wt, r⟩ := t
    simp only
    split
    · rfl
    unfold userAddOptsStep
    split
    · cases hk : Wire.readKnown wt r with
      | none => rfl
      | some q =>
        obtain ⟨v, r'⟩ := q
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, userAddOptsMerge, List.foldl_cons, userAddOptsApplyK_uf]
    · cases hk : Wire.skipE 10001 num wt r with
      | none => rfl
      | some r' =>
        simp only [Option.map_some, Option.map_map]
        congr 1
        funext p
        simp only [Function.comp, userAddOptsMerge, foldl_userAddOptsApplyK_uf, List.append_assoc]

/-- The decoded content's unknown fields are `ufWire` (`Wire.decode_ufWire`). -/
theorem userAddOptsDecodeC_uf {bs : List w8} {c : UserAddOptsC} (h : userAddOptsDecodeC bs = some c) :
    ufWire userAddOptsSchema c.uf := by
  unfold userAddOptsDecodeC userAddOptsDecodeInto at h
  cases hd : Wire.decode userAddOptsSchema bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd, Option.map_some, Option.some.injEq] at h
    subst h
    simpa [userAddOptsMerge, userAddOptsEmpty] using Wire.decode_ufWire (ks := p.1) (uf := p.2) (by rw [hd])

/-! ## The round trip -/
theorem userAddOptsLenF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known userAddOptsSchema num 2)
    (bs : List w8) (hb : bs.length < 2 ^ 64) : ∀ p ∈ lenF num bs, Wire.RecOk userAddOptsSchema p := by
  intro p hp
  unfold lenF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hb⟩

theorem userAddOptsVarF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known userAddOptsSchema num 0)
    (v : Nat) (hv : v < 2 ^ 64) : ∀ p ∈ varF num v, Wire.RecOk userAddOptsSchema p := by
  intro p hp
  unfold varF at hp
  split at hp
  · simp at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, hv⟩

theorem userAddOptsBoolF_ok (num : Nat) (h1 : 1 ≤ num) (h2 : num < 2 ^ 29) (hk : Wire.known userAddOptsSchema num 0)
    (b : Bool) : ∀ p ∈ boolF num b, Wire.RecOk userAddOptsSchema p := by
  intro p hp
  unfold boolF at hp
  split at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h1, h2, hk, by simp [Wire.FVal.Fits]⟩
  · simp at hp

theorem userAddOptsRecs_ok (c : UserAddOptsC)  :
    ∀ p ∈ userAddOptsRecs c, Wire.RecOk userAddOptsSchema p := by
  intro p hp
  simp only [userAddOptsRecs, List.mem_append] at hp
  exact userAddOptsBoolF_ok 1 (by decide) (by decide) (by decide) _ p hp

theorem foldl_userAddOpts_noPassword (c : UserAddOptsC) (b : Bool) :
    (boolF 1 b).foldl userAddOptsApplyK c = if b then { c with noPassword := true } else c := by
  unfold boolF; cases b <;> rfl

/-- **`proto.Unmarshal` decodes a `UserAddOptions`'s encoding back to it** (when its unknown fields are as
the decoder leaves them and its bytes fit). -/
theorem userAddOptsDecodeC_enc (c : UserAddOptsC) (hu : ufWire userAddOptsSchema c.uf)  :
    userAddOptsDecodeC (userAddOptsEnc c) = some c := by
  rw [userAddOptsDecodeC, userAddOptsDecodeInto, userAddOptsEnc, Wire.decode_encode (userAddOptsRecs_ok c ) hu]
  simp only [Option.map_some, Option.some.injEq, userAddOptsMerge, userAddOptsRecs, List.foldl_append,
    foldl_userAddOpts_noPassword]
  rcases c with ⟨f1, u⟩
  simp only [userAddOptsEmpty, List.nil_append]
  cases f1 <;> simp_all

/-- What `userAddOptsStep` leaves is a suffix of its input. -/
theorem userAddOptsStep_drop {c c' : UserAddOptsC} {num wt : Nat} {bs r : List w8}
    (h : userAddOptsStep c num wt bs = some (c', r)) :
    r = bs.drop (bs.length - r.length) ∧ r.length ≤ bs.length := by
  unfold userAddOptsStep at h
  split at h
  · cases hk : Wire.readKnown wt bs with
    | none => simp [hk] at h
    | some p =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.readKnown_drop (v := p.1) (by rw [hk]),
        Nat.le_of_lt (Wire.readKnown_suffix (v := p.1) (by rw [hk]))⟩
  · cases hk : Wire.skipE 10001 num wt bs with
    | none => simp [hk] at h
    | some r' =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨Wire.skip_drop hk, Wire.skip_suffix _ _ _ _ _ _ hk⟩

theorem known_userAddOpts (num wt : Nat) :
    Wire.known userAddOptsSchema num wt = true ↔ num = 1 ∧ wt = 0 := by
  simp only [Wire.known, userAddOptsSchema, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.contains_cons, List.contains_nil]
  constructor <;> intro h <;> omega

/-! ## `userAddOptsStep` field by field (`PbModelDecodeField`'s cases) -/

theorem userAddOptsStep_var (c : UserAddOptsC) (num : Nat) (hn : num = 1)
    (bs : List w8) :
    userAddOptsStep c num 0 bs =
      (Wire.readVarint bs).map fun p => (userAddOptsApplyK c (num, .varint p.1), p.2) := by
  unfold userAddOptsStep
  have : Wire.known userAddOptsSchema num 0 = true := (known_userAddOpts num 0).2 (⟨hn, rfl⟩)
  simp only [this, ite_true, Wire.readKnown]
  cases Wire.readVarint bs <;> rfl

theorem userAddOptsStep_unknown (c : UserAddOptsC) (num wt : Nat) (bs : List w8)
    (h : ¬ (num = 1 ∧ wt = 0)) :
    userAddOptsStep c num wt bs =
      (Wire.skipE 10001 num wt bs).map fun r =>
        ({ c with uf := c.uf ++ Wire.tag num wt ++ bs.take (bs.length - r.length) }, r) := by
  unfold userAddOptsStep
  have : Wire.known userAddOptsSchema num wt = false := by
    cases hk : Wire.known userAddOptsSchema num wt
    · rfl
    · exact absurd ((known_userAddOpts num wt).1 hk) h
  simp only [this, Bool.false_eq_true, ite_false]

/-! ## The decoded content's size -/

/-- **One record**: the content's size grows by at most the bytes it consumed. -/
theorem userAddOptsStep_size {c c1 : UserAddOptsC} {num wt : Nat} {r r1 : List w8}
    (h : userAddOptsStep c num wt r = some (c1, r1)) :
    userAddOptsSize c1 + r1.length ≤ userAddOptsSize c + varintSize (num * 8 + wt) + r.length := by
  have hpos : 1 ≤ varintSize (num * 8 + wt) := varintSize_pos1 _
  by_cases hk : num = 1 ∧ wt = 0
  · obtain ⟨hn, rfl⟩ := hk
    rw [userAddOptsStep_var c num hn] at h
    cases hv : Wire.readVarint r with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨x, r'⟩ := p
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hs, hx⟩ := readVarint_size hv
      have hpx := varintSize_pos1 x
      have hu : uint.nat (BitVec.ofNat 64 x) = x := by
        simp only [uint.nat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
      rcases hn with rfl <;> simp only [userAddOptsApplyK, userAddOptsSize, hu] <;>
        (repeat' split) <;> omega
  · rw [userAddOptsStep_unknown _ _ _ _ hk] at h
    cases hs : Wire.skipE 10001 num wt r with
    | none => simp [hs] at h
    | some r' =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := Wire.skip_suffix _ _ _ _ _ _ hs
      simp only [userAddOptsSize, List.length_append, List.length_take, Wire.tag]
      simp only [varintSize] at hpos ⊢
      omega

/-- **Decoding into a `UserAddOptions`**: its size grows by at most the input's length. -/
theorem userAddOptsDecodeInto_size : ∀ (n : Nat) (bs : List w8) (c c' : UserAddOptsC), bs.length ≤ n →
    userAddOptsDecodeInto c bs = some c' → userAddOptsSize c' ≤ userAddOptsSize c + bs.length := by
  intro n
  induction n with
  | zero =>
    intro bs c c' hn h
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [userAddOptsDecodeInto_nil] at h
    cases h; simp
  | succ n ih =>
    intro bs c c' hn h
    by_cases hne : bs = []
    · subst hne
      rw [userAddOptsDecodeInto_nil] at h
      cases h; simp
    rw [userAddOptsDecodeInto_step c bs hne] at h
    cases ht : Wire.readTag (2 ^ 29) bs with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨num, wt, r⟩ := q
      simp only [ht] at h
      split at h
      · cases h
      cases hst : userAddOptsStep c num wt r with
      | none => simp [hst] at h
      | some p =>
        obtain ⟨c1, r1⟩ := p
        simp only [hst] at h
        obtain ⟨tg, rfl, htv, htval⟩ := Wire.readTag_inv ht
        have htg := varintSize_val_le tg
        rw [htval] at htg
        have h1 : 1 ≤ tg.length := htv.1
        have hstep := userAddOptsStep_size hst
        have hsuf := (userAddOptsStep_drop hst).2
        have := ih r1 c1 c' (by simp only [List.length_append] at hn; omega) h
        simp only [List.length_append]
        omega

/-- **`proto.Unmarshal`'s `UserAddOptions` is no bigger than its bytes.** -/
theorem userAddOptsDecodeC_size {bs : List w8} {c : UserAddOptsC} (h : userAddOptsDecodeC bs = some c) :
    userAddOptsSize c ≤ bs.length := by
  have := userAddOptsDecodeInto_size bs.length bs userAddOptsEmpty c (Nat.le_refl _) h
  simpa [userAddOptsSize, userAddOptsEmpty, lenSize] using this

/-! ## Merging (`PbModelMergeFrom`, `PbModelClone`) -/

/-- **`src` merged into `c`** (protobuf-go's `mergePointer` for a proto3 message): each non-zero field
of `src` overwrites `c`'s (bytes copied), `src`'s unknown fields appended. -/
def userAddOptsMergeC (c src : UserAddOptsC) : UserAddOptsC :=
  ⟨src.noPassword || c.noPassword, c.uf ++ src.uf⟩

/-- A clone (`src` merged into `UserAddOptions{}`) holds exactly `src`. -/
theorem userAddOptsMergeC_empty (src : UserAddOptsC) : userAddOptsMergeC userAddOptsEmpty src = src := by
  rcases src with ⟨f1, u⟩
  simp only [userAddOptsMergeC, userAddOptsEmpty, Bool.or_false, List.nil_append]

end EtcdPb
end EtcdGrove
end Perennial

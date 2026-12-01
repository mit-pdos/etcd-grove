/-
**The WAL's codec, concretely** (`WalEnc.WalCodec`, `Proof/go_etcd_io/etcd/server/v3/storage/WalEncDecode.lean`):
CRC-32C (`hash.crc32.crc32c`, the model of `crc32.Update` over the Castagnoli table,
`Spec/hash/crc32/Model.lean`), the record bytes the WAL's encoder writes (`WalEnc.walRecEnc`,
the transparent wire format of `walpb.Record` at the content `recOf r`) and `proto.Unmarshal`'s view
(`recDecode`, the registered `walpb.Record`'s `wire`, `PbRecord.lean`). Its laws (`walCodec_ok`)
are proved: `dec_enc` from the record type's encoder axiom `recEncC_ok`, the others from the definitions.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecord
public import Spec.hash.crc32.Model

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open WalEnc

/-- **The WAL's codec.** -/
def walCodec : WalCodec where
  crc32c := hash.crc32.crc32c
  encRec := walRecEnc
  decRec := recDecode

/-! ## Byte 9 of a frame's record bytes (W1 type bytes, stage 5, design §43.4 step 1) -/

/-- The decoder's loop at a `Type` field of one byte (tag `0x08`, value `t < 128`) reads it and goes on. -/
theorem decodeLoop_typ (fuel : Nat) (t : w8) (ht : t.toNat < 128) (rest : List w8) :
    Wire.decodeLoop recSchema (fuel + 1) (8#8 :: t :: rest) =
      (Wire.decodeLoop recSchema fuel rest).map fun p => ((1, .varint t.toNat) :: p.1, p.2) := by
  simp [Wire.decodeLoop, Wire.readTag, Wire.readVarint, Wire.readVarintK, Wire.known, Wire.readKnown,
    recSchema, ht]

theorem lastVarint_typ_ne (ks : List (Nat × Wire.FVal)) (v : Nat) (num : Nat) (h : num ≠ 1) :
    Wire.lastVarint ((1, .varint v) :: ks) num = Wire.lastVarint ks num := by
  simp [Wire.lastVarint, Ne.symm h]

theorem lastLen_typ (ks : List (Nat × Wire.FVal)) (v : Nat) (num : Nat) :
    Wire.lastLen ((1, .varint v) :: ks) num = Wire.lastLen ks num := by
  by_cases h : 1 = num <;> simp [Wire.lastLen, h]

theorem lastVarint_typ (ks : List (Nat × Wire.FVal)) (v : Nat) :
    Wire.lastVarint ((1, .varint v) :: ks) 1 = some ((Wire.lastVarint ks 1).getD v) := by
  simp [Wire.lastVarint, List.getLast?_cons]

/-- **`proto.Unmarshal` with the `Type` byte (the record bytes' second, after the tag `0x08`) set to any
one-byte value `t` succeeds exactly when with it set to 0**, and reads the same record but for its type:
`t` and 0 (or the same, a later `Type` field overriding both). Proved from the decoder (`Wire.lean`),
not trusted. -/
theorem walCodec_dec_typ_set (x : List w8) (t : w8) (h8 : x.head? = some 8#8) (ht : t.toNat < 128) :
    (walCodec.decRec (x.set 1 t)).isSome = (walCodec.decRec (x.set 1 0#8)).isSome ∧
    ∀ r r', walCodec.decRec (x.set 1 t) = some r → walCodec.decRec (x.set 1 0#8) = some r' →
      r = r' ∨ (r = { r' with typ := BitVec.ofNat 64 t.toNat } ∧ r'.typ = 0#64) := by
  rcases x with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h8
  · refine ⟨rfl, fun r r' h h' => Or.inl ?_⟩
    simp only [List.set_cons_succ, List.set_nil] at h h'
    rw [h] at h'; exact Option.some.inj h'
  · simp only [List.head?_cons, Option.some.injEq] at h8
    subst h8
    simp only [List.set_cons_succ, List.set_cons_zero]
    show (recDecodeRaw _).isSome = (recDecodeRaw _).isSome ∧ ∀ r r', recDecodeRaw _ = some r →
      recDecodeRaw _ = some r' → _
    simp only [recDecodeRaw, Wire.decode, List.length_cons, decodeLoop_typ _ t ht,
      decodeLoop_typ _ 0#8 (by decide)]
    refine ⟨by cases Wire.decodeLoop recSchema (rest.length + 1 + 1) rest <;> simp, ?_⟩
    intro r r' hr hr'
    cases hD : Wire.decodeLoop recSchema (rest.length + 1 + 1) rest with
    | none => simp [hD] at hr
    | some p =>
      simp only [hD, Option.map_some, Option.some.injEq] at hr hr'
      subst hr hr'
      simp only [lastVarint_typ_ne _ _ 2 (by decide), lastLen_typ, lastVarint_typ]
      cases Wire.lastVarint p.1 1 with
      | some n => left; rfl
      | none => right; simp

/-- **A writer record's encoding starts with its `Type` field** (W1 type bytes, stage 5, `enc_head`; design
§46.1): tag `0x08` and the type as one varint byte (types 1..6). Proved from the encoder, not trusted. -/
theorem walCodec_enc_head (r : WalRec) (ht : TypOk r) :
    (walCodec.encRec r).take 2 = [8#8, BitVec.ofNat 8 r.typ.toNat] := by
  show (recEnc (recOf r)).take 2 = _
  have ht' : uint.nat r.typ < 128 := by simp only [TypOk] at ht; simp [uint.nat]; omega
  simp only [recEnc, recOf, optVarintField, Option.map, Wire.varintEnc_lt128 ht',
    Wire.varintEnc_lt128 (show 1 * 8 < 128 by omega)]
  simp [uint.nat]

/-- **The codec's laws**: `dec_enc` from the record type's encoder axiom `recEncC_ok` (the WAL's
records have no unknown fields, and a record that fits a frame is far below `2^63` bytes). -/
theorem walCodec_ok : walCodec.Ok where
  dec_enc r h := by
    show recDecode (recEnc (recOf r)) = some r
    have hs : recSize (recOf r) < 2 ^ 63 := by
      have : (walCodec.encRec r).length = recSize (recOf r) := recEnc_length (recOf r)
      omega
    rw [recEncC_ok (recOf r) (by rw [recOf_uf]; exact ufWire.nil) hs, recOf_model]
  enc_ne r := walRecEnc_ne r
  crc_nil c := hash.crc32.crc32c_nil c
  dec_zero bs := by
    show recDecode (0#8 :: bs) = none
    simp [recDecode, recDecodeRaw, Wire.decode, Wire.decodeLoop, Wire.readTag, Wire.readVarint, Wire.readVarintK]
  dec_typ0 r ht hl := by
    show recDecode ((recEnc (recOf r)).set 1 0#8) = some _
    let c0 : RecC := ⟨some 0#64, some r.crc, (recOf r).data, []⟩
    have ht' : uint.nat r.typ < 128 := by simp only [TypOk] at ht; simp [uint.nat]; omega
    have heq : (recEnc (recOf r)).set 1 0#8 = recEnc c0 := by
      simp only [recEnc, recOf, c0, optVarintField, Option.map, Wire.varintEnc_lt128 ht',
        Wire.varintEnc_lt128 (show 1 * 8 < 128 by omega), Wire.varintEnc_lt128 (show uint.nat (0#64) < 128 by simp [uint.nat])]
      simp [uint.nat]
    rw [heq]
    have hd : ∀ d, c0.data = some d → d.length < 2 ^ 64 := by
      intro d hd
      have : d.length ≤ (recEnc (recOf r)).length := by
        simp only [c0] at hd
        simp [recEnc, optBytesField, hd]; omega
      have : (recEnc (recOf r)).length < 2 ^ 56 := hl
      omega
    rw [show recDecode (recEnc c0) = recDecodeRaw (recEnc c0) from rfl,
      recDecodeRaw_enc c0 ufWire.nil hd]
    have hdata : (recOf r).data.getD [] = r.data := congrArg WalRec.data (recOf_model r)
    simp only [RecC.model, c0, Option.getD_some, hdata]
  enc_typ0 r ht hn := by
    show (recEnc (recOf r)).set 1 0#8 = recEnc (recOf { r with typ := 0#64 })
    have ht' : uint.nat r.typ < 128 := by simp only [TypOk] at ht; simp [uint.nat]; omega
    have h0 : ¬ ((0#64 : w64) = crcType ∧ r.data = []) := by simp [crcType]
    simp only [recEnc, recOf, hn, h0, ite_false, optVarintField, Option.map, Wire.varintEnc_lt128 ht',
      Wire.varintEnc_lt128 (show 1 * 8 < 128 by omega), Wire.varintEnc_lt128 (show uint.nat (0#64) < 128 by simp [uint.nat])]
    simp [uint.nat]
  dec_typ_set := walCodec_dec_typ_set
  enc_head := walCodec_enc_head

end EtcdGrove
end Perennial

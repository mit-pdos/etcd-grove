/-
The WAL metadata record's bytes as the codec of `walmetadata.go` (the etcd fork's `d60ae0595`) writes and
reads them (#50 7294142029): `walMetaEnc id cid` is `0x08`, `id`'s varint, `0x10`, `cid`'s varint
(`walMetaEnc_bytes`), and protowire's varint reader reads each piece back (`walMeta_read*`). Pure facts
for the proofs of `marshalWALMetadata` and `unmarshalWALMetadata`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs

@[expose] public section

namespace Perennial
namespace EtcdGrove

/-- `walMetaEnc` as the bytes `marshalWALMetadata` appends: `0x08`, `id`'s varint, `0x10`, `cid`'s. -/
theorem walMetaEnc_bytes [GooseExts] (id cid : w64) :
    walMetaEnc id cid = [W8 8] ++ varintEnc (uint.nat id) ++ [W8 16] ++ varintEnc (uint.nat cid) := by
  unfold walMetaEnc WalEnc.optVarintField
  rw [Wire.varintEnc_lt128 (by decide : 1 * 8 < 128), Wire.varintEnc_lt128 (by decide : 2 * 8 < 128)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- A one-byte tag below `0x80` reads back as itself. -/
theorem walMeta_readTag (t : Nat) (ht : t < 128) (rest : List w8) :
    Wire.readVarint (W8 t :: rest) = some (t, rest) := by
  have := Wire.readVarint_varintEnc t rest (by omega)
  rwa [Wire.varintEnc_lt128 ht, List.singleton_append] at this

/-- A 64-bit value's varint reads back as its value. -/
theorem walMeta_readVal (x : w64) (rest : List w8) :
    Wire.readVarint (varintEnc (uint.nat x) ++ rest) = some (uint.nat x, rest) :=
  Wire.readVarint_varintEnc _ rest x.isLt

/-- `W64` of a word's value is the word. -/
theorem walMeta_W64_nat (x : w64) : W64 ((uint.nat x : Nat) : Int) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [W64, BitVec.toNat_ofInt, uint.nat]
  have := x.isLt
  omega

end EtcdGrove
end Perennial

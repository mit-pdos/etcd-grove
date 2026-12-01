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

end EtcdGrove
end Perennial

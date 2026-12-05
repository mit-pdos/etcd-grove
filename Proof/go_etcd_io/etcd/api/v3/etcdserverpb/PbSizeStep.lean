/-
**One field added to a message's running size** (the generated `PbModelSize`s'
`n += ...` statements): the steps of the size proofs that join the running size after each
field (`wp_join`) instead of case-splitting on every field (`KeyValue__PbModelSize.lean`,
`ResponseHeader__PbModelSize.lean`, `PutRequest__PbModelSize.lean`). Each step keeps the
running size `nv` equal to the sum `S` of the fields so far, under the bound `T < 2 ^ 63` on the
message's whole size `T`, and needs `S` plus the field's size to be at most `T`.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire
public import Net.Proof.models_lab.pbcodec.WireDefs

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- A set varint field added to the running size: its tag and its varint. -/
theorem pbSz_varX (T S : Nat) (x nv : w64) (hx : ¬ x = 0) (hle : S + varSize x ≤ T)
    (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = ((S + varSize x : Nat) : Int) := by
  intro hb
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; simp only [hx, ↓reduceIte]
  have h0 := hn hb
  rw [hv] at hle ⊢
  word

/-- A zero varint field: nothing added. -/
theorem pbSz_var0 (T S : Nat) (x nv : w64) (hx : x = 0) (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z nv = ((S + varSize x : Nat) : Int) := by
  intro hb; rw [hn hb, hx]; simp [varSize]

/-- A non-empty `bytes` field added to the running size: its tag, its length's varint and its bytes. -/
theorem pbSz_lenX (T S : Nat) (bs : List w8) (k nv : w64)
    (hkl : bs.length = sint.nat k ∧ 0 ≤ sint.Z k) (hpos : sint.Z (W64 0) < sint.Z k)
    (hle : S + lenSize bs ≤ T) (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) =
      ((S + lenSize bs : Nat) : Int) := by
  intro hb
  have hku : uint.nat k = bs.length := models_lab.pbcodec.uintOfSint _ _ hkl
  have hlen : 0 < bs.length := by rw [hkl.1]; word
  have hne : bs ≠ [] := List.ne_nil_of_length_pos hlen
  have hL : lenSize bs = 1 + varintSize bs.length + bs.length := by
    unfold lenSize; simp only [hne, ↓reduceIte]
  have h0 := hn hb
  rw [hku]
  rw [hL] at hle ⊢
  have hkz : sint.Z k = (bs.length : Int) := by word
  word

/-- An empty `bytes` field: nothing added. -/
theorem pbSz_len0 (T S : Nat) (bs : List w8) (k nv : w64)
    (hkl : bs.length = sint.nat k ∧ 0 ≤ sint.Z k) (hz : ¬ sint.Z (W64 0) < sint.Z k)
    (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z nv = ((S + lenSize bs : Nat) : Int) := by
  intro hb
  have hlen : bs.length = 0 := by rw [hkl.1]; word
  rw [hn hb, List.eq_nil_of_length_eq_zero hlen]
  simp [lenSize]

/-- A set `bool` field added to the running size: its tag and its one-byte varint (`EncodeBool`'s `1`). -/
theorem pbSz_boolX (T S : Nat) (b : Bool) (nv : w64) (hb1 : b = true) (hle : S + (if b then 2 else 0) ≤ T)
    (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (if b then W64 1 else W64 0)) : Int)) =
      ((S + (if b then 2 else 0) : Nat) : Int) := by
  intro hb
  have h1 : varintSize (uint.nat (W64 1)) = 1 := by simp [uint.nat, varintSize, Wire.varintEnc_lt128]
  have h0 := hn hb
  subst hb1
  simp only [↓reduceIte, h1] at hle ⊢
  word

/-- A set `bool` field, `EncodeBool`'s result already `1`. -/
theorem pbSz_boolX' (T S : Nat) (b : Bool) (nv : w64) (hb1 : b = true) (hle : S + (if b then 2 else 0) ≤ T)
    (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 1)) : Int)) =
      ((S + (if b then 2 else 0) : Nat) : Int) := by
  have := pbSz_boolX T S b nv hb1 hle hn
  subst hb1
  simpa only [↓reduceIte] using this

/-- An unset `bool` field: nothing added. -/
theorem pbSz_bool0 (T S : Nat) (b : Bool) (nv : w64) (hb0 : b = false) (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z nv = ((S + (if b then 2 else 0) : Nat) : Int) := by
  intro hb; rw [hn hb, hb0]; simp

/-- The unknown fields' length added to the sum `S` of the fields: the size `T`. -/
theorem pbSz_end (T S : Nat) (uf : List w8) (nv L : w64) (hL : uint.nat L = uf.length)
    (hs : T = S + uf.length) (hn : T < 2 ^ 63 → sint.Z nv = (S : Int)) :
    T < 2 ^ 63 → sint.Z (nv + L) = (T : Int) := by
  intro hb
  have h0 := hn hb
  rw [models_lab.pbcodec.w64OfNat L uf.length hL]
  subst hs
  push_cast at h0 ⊢
  word

end EtcdPb
end EtcdGrove
end Perennial

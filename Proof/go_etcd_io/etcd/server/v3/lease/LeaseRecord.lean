/-
**A lease's record in the `Lease` bucket, and a put into the tracked buckets** (leases T3, L3c,
2026-10-27; `notes/leases-plan.md`). Lean-first (no Rocq counterpart).

`lease.leaseEnc id ttl rem` is what `schema.MustUnsafePutLease` writes for a lease (`proto.Marshal`
of a `leasepb.Lease`: a trusted opaque until 2026-12-03, now protobuf's encoding, proved of the
protobuf model's code, ax-codec), `mvcc.rbSet r n k v` the tracked buckets `r`
(`backend.rbData`) after the put (as `mvcc.rbDel` after a delete). A module of its own, small, so
that the lessor's backend contract (`LessorBackend.lean`), the schema's boundary spec and the
apply package's rest model share them without a change to a widely imported module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Proof.google_golang_org.protobuf.proto.Wire
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Varint

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace lease

/-- **A proto3 `int64` field numbered `num`** (implicit presence, `lease.proto`'s fields): nothing for
`0`, else its tag (wire type 0) and the value's 64 bits as a varint (protobuf-go's `appendInt64`,
`internal/impl/codec_gen.go`: `protowire.AppendVarint(b, uint64(v))`). -/
def p3Int64Field (num : Nat) (v : w64) : GoString :=
  if v = 0 then [] else Wire.tag num 0 ++ varintEnc (uint.nat v)

/-- **A lease's record**: `proto.Marshal` of a `leasepb.Lease` with the id `id`, the TTL `ttl` and the
remaining TTL `rem` and no unknown fields (`schema.MustUnsafePutLease`'s value; the message's internal
state and size cache are caches the encoding does not read): the three `int64` fields in number order
(`lease.proto`: `ID` 1, `TTL` 2, `RemainingTTL` 3). An opaque until 2026-12-03 (ax-codec); now what the
protobuf model's `Marshal` at `*leasepb.Lease` produces, proved of its code
(`proto.MarshalLease.wp_proof`, over the generated `PbModelSize`/`PbModelAppend`). -/
def leaseEnc (id ttl rem : w64) : GoString :=
  p3Int64Field 1 id ++ p3Int64Field 2 ttl ++ p3Int64Field 3 rem

/-- The length of a proto3 `int64` field's bytes: `0` for `0`, else the tag's byte and the varint. -/
theorem p3Int64Field_length (num : Nat) (h : num * 8 < 128) (v : w64) :
    (p3Int64Field num v).length = if v = 0 then 0 else 1 + varintSize (uint.nat v) := by
  unfold p3Int64Field Wire.tag varintSize
  split
  · rfl
  · rw [List.length_append, Nat.add_zero, Wire.varintEnc_lt128 h, List.length_singleton]

/-- A lease's record takes at most 33 bytes (three tags and three 10-byte varints). -/
theorem leaseEnc_length_le (id ttl rem : w64) : (leaseEnc id ttl rem).length ≤ 33 := by
  have h : ∀ (num : Nat), num * 8 < 128 → ∀ v : w64, (p3Int64Field num v).length ≤ 11 := by
    intro num hn v
    rw [p3Int64Field_length num hn v]
    split
    · omega
    · have := varintEnc_length_w64 (uint.nat v) (by word)
      unfold varintSize; omega
  have h1 := h 1 (by decide) id
  have h2 := h 2 (by decide) ttl
  have h3 := h 3 (by decide) rem
  unfold leaseEnc
  simp only [List.length_append]
  omega

theorem p3Int64Field_zero (num : Nat) : p3Int64Field num (W64 0) = [] := by
  unfold p3Int64Field; exact if_pos rfl

theorem p3Int64Field_ne (num : Nat) (v : w64) (h : ¬v = W64 0) :
    p3Int64Field num v = Wire.tag num 0 ++ varintEnc (uint.nat v) := by
  unfold p3Int64Field; exact if_neg h

theorem varintSize_w64_le (v : w64) : varintSize (uint.nat v) ≤ 10 :=
  varintEnc_length_w64 (uint.nat v) (by word)

/-- A lease's record's length, field by field (what `PbModelSize` adds up). -/
theorem leaseEnc_length_eq (id ttl rem : w64) :
    (leaseEnc id ttl rem).length =
      (if id = 0 then 0 else 1 + varintSize (uint.nat id)) +
      (if ttl = 0 then 0 else 1 + varintSize (uint.nat ttl)) +
      (if rem = 0 then 0 else 1 + varintSize (uint.nat rem)) := by
  unfold leaseEnc
  rw [List.length_append, List.length_append, p3Int64Field_length 1 (by decide),
    p3Int64Field_length 2 (by decide), p3Int64Field_length 3 (by decide)]

/-- **The TTL `Grant` gives a lease** asked for `ttl` by a lessor with the minimum `mt`
(`if l.ttl < le.minLeaseTTL { l.ttl = le.minLeaseTTL }`, signed). -/
def grantTTL (mt ttl : w64) : w64 := if sint.Z ttl < sint.Z mt then mt else ttl

/-- **`Grant` only raises the TTL it is asked for** (the lease-expiry plan's R5): a lease asked for
`ttl` gets at least `ttl`, so a positive one. -/
theorem grantTTL_ge (mt ttl : w64) : sint.Z ttl ≤ sint.Z (grantTTL mt ttl) := by
  unfold grantTTL; split <;> omega

theorem grantTTL_pos (mt ttl : w64) (h : 1 ≤ sint.Z ttl) : 1 ≤ sint.Z (grantTTL mt ttl) :=
  by have := grantTTL_ge mt ttl; omega

/-- (#90 pg54, `leaseTTLsMt`'s consumer) **Raising twice is raising once**: a lessor of minimum `mt` recovering a
record it (or a lessor of the same minimum) granted keeps its TTL (`initAndRecover`'s raise, `lessor.go:925-926`). -/
theorem grantTTL_idem (mt ttl : w64) : grantTTL mt (grantTTL mt ttl) = grantTTL mt ttl := by
  unfold grantTTL
  by_cases h : sint.Z ttl < sint.Z mt
  · rw [if_pos h, if_neg (Int.lt_irrefl _)]
  · rw [if_neg h, if_neg h]

end lease

namespace mvcc

/-- The tracked buckets `r` after `n/k := v` (the bucket created if absent, as the backend's
`UnsafePut` leaves it): the lessor's put. -/
def rbSet (r : GMap GoString backend.BktData) (n k v : GoString) : GMap GoString backend.BktData :=
  r.insert n (((r.lookup n).getD ∅).insert k v)

end mvcc

end EtcdGrove
end Perennial

/-
**Bounds on the encoded size of a lease's time-to-live reply with its keys** (#81, the FIT route's design §7,
item 4, #85; 2026-12-06). Lean-first (no Rocq counterpart). Pure: no trust, no spec.

Over pb37's size functions (`leaseTTLRespSize`, `leaseIntRespSize`), for contents with no unknown fields at the
reply's and its header's level (what the lease handler and the gRPC `LeaseTimeToLive` build: every level a
literal): a `LeaseTimeToLiveResponse` holding `n` keys of at most `km` bytes each is at most
`leaseTTLKeysMax n km` (a header's record, three varint fields, one record per key); the peer handler's
`LeaseInternalResponse` wrapping it is that size's record (`msgLen`). Below `2 ^ 32` the former fits a gRPC
message (`grpcMsgMax = 2 ^ 32`) and the latter `proto.Marshal`'s bound `2 ^ 48`.

What the handler still needs (the design's items 1-3): the count and the lengths of the keys a reader reads
(`leaseKeysFrom`): the lessor's keys within the workload's. The workload-level bound is `ReplyBound.lean`'s
(`leaseTTLKeysMax_le_kvReplyMax`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-- **A `LeaseTimeToLiveResponse`'s size bound** at `n` keys of at most `km` bytes each, with no unknown fields:
a header's record (`hdrRecMax`), three varint fields of at most 11 bytes each, and one record per key. -/
def leaseTTLKeysMax (n km : Nat) : Nat := hdrRecMax + 33 + n * (1 + varintSize km + km)

/-- No unknown fields in a `LeaseTimeToLiveResponse` and its header. -/
def leaseTTLRespUfNil (c : LeaseTTLRespC) : Prop := c.uf = [] ∧ ∀ h, c.header = some h → h.uf = []

theorem leaseTTLKeysMax_mono {n n' km : Nat} (h : n ≤ n') : leaseTTLKeysMax n km ≤ leaseTTLKeysMax n' km := by
  have := Nat.mul_le_mul_right (1 + varintSize km + km) h
  unfold leaseTTLKeysMax; omega

/-- One key's record, at most `km` bytes. -/
theorem bytesRecSize_le_of {k : List w8} {km : Nat} (h : k.length ≤ km) :
    bytesRecSize k ≤ 1 + varintSize km + km := by
  have := varintSize_mono km k.length h
  unfold bytesRecSize; omega

/-- **A repeated `bytes` field** of elements of at most `km` bytes: at most the count times one's record. -/
theorem bytesRepSize_le_of (ks : List (List w8)) {km : Nat} (h : ∀ k ∈ ks, k.length ≤ km) :
    bytesRepSize ks ≤ ks.length * (1 + varintSize km + km) := by
  induction ks with
  | nil => simp [bytesRepSize]
  | cons k ks ih =>
    have h1 := bytesRecSize_le_of (h k (List.mem_cons_self ..))
    have h2 := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    simp only [bytesRepSize, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-- **A `LeaseTimeToLiveResponse`** with no unknown fields, its keys of at most `km` bytes: at most
`leaseTTLKeysMax` of its keys' count. -/
theorem leaseTTLRespSize_le (c : LeaseTTLRespC) {km : Nat} (hu : leaseTTLRespUfNil c)
    (hk : ∀ k ∈ c.keys, k.length ≤ km) : leaseTTLRespSize c ≤ leaseTTLKeysMax c.keys.length km := by
  have h1 := optHdrSize_le c.header hu.2
  have := varSize_le c.id; have := varSize_le c.ttl; have := varSize_le c.grantedTtl
  have h2 := bytesRepSize_le_of c.keys hk
  unfold leaseTTLRespSize leaseTTLKeysMax; rw [hu.1, List.length_nil]; omega

/-- **The peer handler's `LeaseInternalResponse`** (no unknown fields) wrapping such a reply: at most the bound's
record. -/
theorem leaseIntRespSize_le (t : LeaseTTLRespC) {km : Nat} (hu : leaseTTLRespUfNil t)
    (hk : ∀ k ∈ t.keys, k.length ≤ km) :
    leaseIntRespSize ⟨some t, []⟩ ≤ msgLen (leaseTTLKeysMax t.keys.length km) := by
  have := msgLen_mono (leaseTTLRespSize_le t hu hk)
  simp only [leaseIntRespSize, Option.map_some, optLenSize, List.length_nil, Nat.add_zero]
  unfold msgLen at this ⊢; omega

/-- A record of a content below `2 ^ 32` is below `2 ^ 33`. -/
theorem msgLen_lt_of_lt32 {x : Nat} (h : x < 2 ^ 32) : msgLen x < 2 ^ 33 := by
  have := varintSize_le_of_lt128 4 x (Nat.lt_of_lt_of_le h (by decide))
  unfold msgLen; omega

/-- **The time-to-live reply below `2 ^ 32`** (a gRPC message's bound, `grpcMsgMax`) when the bound is. -/
theorem leaseTTLRespSize_lt (t : LeaseTTLRespC) {km : Nat} (hu : leaseTTLRespUfNil t)
    (hk : ∀ k ∈ t.keys, k.length ≤ km) (hb : leaseTTLKeysMax t.keys.length km < 2 ^ 32) :
    leaseTTLRespSize t < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (leaseTTLRespSize_le t hu hk) hb

/-- **The peer handler's internal response below `2 ^ 48`** (`proto.Marshal`'s bound) when the bound is below
`2 ^ 32`. -/
theorem leaseIntRespSize_lt (t : LeaseTTLRespC) {km : Nat} (hu : leaseTTLRespUfNil t)
    (hk : ∀ k ∈ t.keys, k.length ≤ km) (hb : leaseTTLKeysMax t.keys.length km < 2 ^ 32) :
    leaseIntRespSize ⟨some t, []⟩ < 2 ^ 48 := by
  have h1 := leaseIntRespSize_le t hu hk
  have h2 := msgLen_lt_of_lt32 hb
  have : (2 : Nat) ^ 33 ≤ 2 ^ 48 := by decide
  omega

end EtcdPb
end EtcdGrove
end Perennial

/-
**Bounds on the encoded size of etcd's KV replies** (#81, the FIT route's step 1, 2026-12-05; design
`grpc/s12f/FIT-A-DESIGN.md` §3). Lean-first (no Rocq counterpart). Pure: no trust, no spec.

Over pb37's size functions (`rangeRespSize`, `putRespSize`, `delRangeRespSize`, `compactRespSize`, `txnRespSize`),
for contents with no unknown fields at any level (what the server's handlers build: every response a literal,
every key-value mvcc's fresh one): a reply's size is at most a header's record (`hdrRecMax`), the per-key-value
record bound (`kvRecMax km vm`, at keys of at most `km` bytes and values of at most `vm`) times the key-values'
count, and a few bytes of scalars; a flat `TxnResponse` (no member a transaction) at most its members' count times
the largest member (`respOpFlatMax`). The workload-level bound (`kvReplyMax`, a KV store within a workload shape) is
the route's step 2's; these lemmas name no workload.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponseWire
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace EtcdPb

/-! ## The bounds -/

/-- **The longest `ResponseHeader` record with no unknown fields**: its tag, its length (one byte), five varints
of at most 11 bytes each. -/
@[word_unfold] def hdrRecMax : Nat := 57

/-- **A `KeyValue`'s size bound** at keys of at most `km` bytes and values of at most `vm` bytes, with no unknown
fields: the two byte fields' records and four varint fields of at most 11 bytes each. -/
def kvSizeMax (km vm : Nat) : Nat := (1 + varintSize km + km) + (1 + varintSize vm + vm) + 44

/-- **A `KeyValue` record's bound** (as an element of a repeated or optional field: tag, length, content). -/
def kvRecMax (km vm : Nat) : Nat := msgLen (kvSizeMax km vm)

/-- **A key-value within (`km`, `vm`)**: its key at most `km` bytes, its value at most `vm`, no unknown fields. -/
def kvIn (km vm : Nat) (k : KvC) : Prop := k.key.length ≤ km ∧ k.value.length ≤ vm ∧ k.uf = []

/-! ## Varints and records -/

/-- A `uint64`'s varint is at most 10 bytes. -/
theorem varintSize_w64_le (x : w64) : varintSize (uint.nat x) ≤ 10 := by
  have h : uint.nat x < 2 ^ 64 := by word
  exact varintSize_le_of_lt128 9 _ (Nat.lt_of_lt_of_le h (by decide))

/-- A proto3 varint field's record is at most 11 bytes. -/
theorem varSize_le (x : w64) : varSize x ≤ 11 := by
  have := varintSize_w64_le x
  unfold varSize; split <;> omega

/-- A `bytes` field of at most `n` bytes. -/
theorem lenSize_le_of (bs : List w8) {n : Nat} (h : bs.length ≤ n) : lenSize bs ≤ 1 + varintSize n + n := by
  have h1 := lenSize_le bs
  have h2 := varintSize_mono n bs.length h
  omega

/-- A record's size is monotone in its content's. -/
theorem msgLen_mono {a b : Nat} (h : a ≤ b) : msgLen a ≤ msgLen b := by
  have := varintSize_mono b a h
  unfold msgLen; omega

/-- A header with no unknown fields is at most 55 bytes. -/
theorem hdrSize_le (c : HdrC) (hu : c.uf = []) : hdrSize c ≤ 55 := by
  have := varSize_le c.clusterId; have := varSize_le c.memberId; have := varSize_le c.revision
  have := varSize_le c.raftTerm; have := varSize_le c.leaderId
  unfold hdrSize; rw [hu, List.length_nil]; omega

/-- **An optional header's record** (no unknown fields) is at most `hdrRecMax`. -/
theorem optHdrSize_le (h : Option HdrC) (hu : ∀ c, h = some c → c.uf = []) :
    optLenSize (h.map hdrSize) ≤ hdrRecMax := by
  cases h with
  | none => simp [optLenSize, hdrRecMax]
  | some c =>
    have hs := hdrSize_le c (hu c rfl)
    have hv : varintSize (hdrSize c) ≤ 0 + 1 := varintSize_le_of_lt128 0 _ (by omega)
    simp only [Option.map_some, optLenSize, hdrRecMax]
    omega

/-- **A key-value within (`km`, `vm`)** is at most `kvSizeMax km vm`. -/
theorem kvSize_le {km vm : Nat} (c : KvC) (h : kvIn km vm c) : kvSize c ≤ kvSizeMax km vm := by
  obtain ⟨hk, hv, hu⟩ := h
  have := lenSize_le_of c.key hk; have := lenSize_le_of c.value hv
  have := varSize_le c.createRevision; have := varSize_le c.modRevision
  have := varSize_le c.version; have := varSize_le c.lease
  unfold kvSize kvSizeMax; rw [hu, List.length_nil]; omega

/-- **A key-value's record** within (`km`, `vm`) is at most `kvRecMax km vm`. -/
theorem kvRecSize_le {km vm : Nat} (c : KvC) (h : kvIn km vm c) : kvRecSize c ≤ kvRecMax km vm := by
  have := msgLen_mono (kvSize_le c h)
  unfold kvRecSize kvRecMax msgLen; unfold msgLen at this; omega

/-- **A repeated `KeyValue` field** within (`km`, `vm`): at most the count times `kvRecMax km vm`. -/
theorem kvRepSize_le {km vm : Nat} (ks : List KvC) (h : ∀ k ∈ ks, kvIn km vm k) :
    kvRepSize ks ≤ ks.length * kvRecMax km vm := by
  induction ks with
  | nil => simp [kvRepSize]
  | cons k ks ih =>
    have h1 := kvRecSize_le k (h k (List.mem_cons_self ..))
    have h2 := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    simp only [kvRepSize, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-- An optional `KeyValue` field within (`km`, `vm`): at most `kvRecMax km vm`. -/
theorem optKvSize_le {km vm : Nat} (o : Option KvC) (h : ∀ k, o = some k → kvIn km vm k) :
    optLenSize (o.map kvSize) ≤ kvRecMax km vm := by
  cases o with
  | none => simp [optLenSize]
  | some k =>
    have := msgLen_mono (kvSize_le k (h k rfl))
    simp only [Option.map_some, optLenSize, kvRecMax, msgLen]; unfold msgLen at this; omega

/-! ## The replies -/

/-- No unknown fields in a `RangeResponse` and its header (its key-values': `kvIn`). -/
def rangeRespUfNil (c : RangeRespC) : Prop := c.uf = [] ∧ ∀ h, c.header = some h → h.uf = []

/-- No unknown fields in a `PutResponse` and its header. -/
def putRespUfNil (c : PutRespC) : Prop := c.uf = [] ∧ ∀ h, c.header = some h → h.uf = []

/-- No unknown fields in a `DeleteRangeResponse` and its header. -/
def delRangeRespUfNil (c : DelRangeRespC) : Prop := c.uf = [] ∧ ∀ h, c.header = some h → h.uf = []

/-- No unknown fields in a `CompactionResponse` and its header. -/
def compactRespUfNil (c : CompactRespC) : Prop := c.uf = [] ∧ ∀ h, c.header = some h → h.uf = []

mutual
/-- **No unknown fields at any level of a `ResponseOp`** (what the server's `executeTxn` builds: every level a
literal, every key-value mvcc's fresh one): its own, its member's and its member's header's, and every key-value's;
a nested transaction's at every level. -/
def respOpUfNil : RespOpC → Prop
  | ⟨none, uf⟩ => uf = []
  | ⟨some (.range r), uf⟩ => uf = [] ∧ rangeRespUfNil r ∧ ∀ k ∈ r.kvs, k.uf = []
  | ⟨some (.put r), uf⟩ => uf = [] ∧ putRespUfNil r ∧ ∀ k, r.prevKv = some k → k.uf = []
  | ⟨some (.delRange r), uf⟩ => uf = [] ∧ delRangeRespUfNil r ∧ ∀ k ∈ r.prevKvs, k.uf = []
  | ⟨some (.txn t), uf⟩ => uf = [] ∧ txnRespUfNil t
/-- **No unknown fields at any level of a `TxnResponse`**: its own, its header's, its members' (`respOpUfNil`). -/
def txnRespUfNil : TxnRespC → Prop
  | .mk h _ rs uf => uf = [] ∧ (∀ hc, h = some hc → hc.uf = []) ∧ respOpsUfNil rs
/-- `respOpUfNil` of each. -/
def respOpsUfNil : List RespOpC → Prop
  | [] => True
  | c :: cs => respOpUfNil c ∧ respOpsUfNil cs
end

theorem respOpsUfNil_nil : respOpsUfNil [] := trivial

theorem respOpsUfNil_snoc : ∀ (cs : List RespOpC) (c : RespOpC), respOpsUfNil cs → respOpUfNil c →
    respOpsUfNil (cs ++ [c])
  | [], _, _, hc => ⟨hc, trivial⟩
  | _ :: cs, c, h, hc => ⟨h.1, respOpsUfNil_snoc cs c h.2 hc⟩

theorem respOpsUfNil_mem : ∀ (cs : List RespOpC), respOpsUfNil cs → ∀ c ∈ cs, respOpUfNil c
  | [], _, _, hc => by cases hc
  | _ :: cs, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact respOpsUfNil_mem cs h.2 c hc

/-- **A `RangeResponse`** (no unknown fields; key-values within (`km`, `vm`)): a header, its key-values, `more`
(2) and `count` (11). -/
theorem rangeRespSize_le {km vm : Nat} (c : RangeRespC) (hu : rangeRespUfNil c)
    (hk : ∀ k ∈ c.kvs, kvIn km vm k) :
    rangeRespSize c ≤ hdrRecMax + c.kvs.length * kvRecMax km vm + 13 := by
  have h1 := optHdrSize_le c.header hu.2
  have h2 := kvRepSize_le c.kvs hk
  have h3 := varSize_le c.count
  have h4 : (if c.more then 2 else 0) ≤ 2 := by split <;> omega
  unfold rangeRespSize; rw [hu.1, List.length_nil]; omega

/-- **A `PutResponse`** (no unknown fields; its previous key-value within (`km`, `vm`)). -/
theorem putRespSize_le {km vm : Nat} (c : PutRespC) (hu : putRespUfNil c)
    (hk : ∀ k, c.prevKv = some k → kvIn km vm k) :
    putRespSize c ≤ hdrRecMax + kvRecMax km vm := by
  have h1 := optHdrSize_le c.header hu.2
  have h2 := optKvSize_le c.prevKv hk
  unfold putRespSize; rw [hu.1, List.length_nil]; omega

/-- **A `DeleteRangeResponse`** (no unknown fields; its previous key-values within (`km`, `vm`)): a header,
`deleted` (11) and the previous key-values. -/
theorem delRangeRespSize_le {km vm : Nat} (c : DelRangeRespC) (hu : delRangeRespUfNil c)
    (hk : ∀ k ∈ c.prevKvs, kvIn km vm k) :
    delRangeRespSize c ≤ hdrRecMax + 11 + c.prevKvs.length * kvRecMax km vm := by
  have h1 := optHdrSize_le c.header hu.2
  have h2 := kvRepSize_le c.prevKvs hk
  have h3 := varSize_le c.deleted
  unfold delRangeRespSize; rw [hu.1, List.length_nil]; omega

/-- **A `CompactionResponse`** (no unknown fields): its header. -/
theorem compactRespSize_le (c : CompactRespC) (hu : compactRespUfNil c) : compactRespSize c ≤ hdrRecMax := by
  have h1 := optHdrSize_le c.header hu.2
  unfold compactRespSize; rw [hu.1, List.length_nil]; omega

/-! ## A flat transaction's reply -/

/-- **A flat `ResponseOp` within (`km`, `vm`), at most `n` key-values**: no unknown fields, its member a range,
put or delete reply (not a transaction's) within the bounds, or none. -/
def respOpFlatIn (km vm n : Nat) (r : RespOpC) : Prop :=
  r.uf = [] ∧
    match r.resp with
    | none => True
    | some (.range c) => rangeRespUfNil c ∧ c.kvs.length ≤ n ∧ ∀ k ∈ c.kvs, kvIn km vm k
    | some (.put c) => putRespUfNil c ∧ ∀ k, c.prevKv = some k → kvIn km vm k
    | some (.delRange c) => delRangeRespUfNil c ∧ c.prevKvs.length ≤ n ∧ ∀ k ∈ c.prevKvs, kvIn km vm k
    | some (.txn _) => False

/-- **The largest flat `ResponseOp`** within (`km`, `vm`), at most `n` key-values: its member's record. -/
def respOpFlatMax (km vm n : Nat) : Nat :=
  msgLen (hdrRecMax + max (n * kvRecMax km vm + 13) (kvRecMax km vm))

/-- A flat `ResponseOp` is at most `respOpFlatMax`. -/
theorem respOpSize_le_flat {km vm n : Nat} (r : RespOpC) (h : respOpFlatIn km vm n r) :
    respOpSize r ≤ respOpFlatMax km vm n := by
  obtain ⟨hu, hr⟩ := h
  rw [respOpSize_eq, hu, List.length_nil, Nat.add_zero]
  unfold respOpFlatMax
  rcases r with ⟨_ | (c | c | c | t), uf⟩
  · simp [respOpUSize]
  · obtain ⟨hcu, hn, hk⟩ := hr
    have h1 := rangeRespSize_le c hcu hk
    have h2 := Nat.mul_le_mul_right (kvRecMax km vm) hn
    simp only [respOpUSize]
    exact msgLen_mono (by omega)
  · obtain ⟨hcu, hk⟩ := hr
    have h1 := putRespSize_le c hcu hk
    simp only [respOpUSize]
    exact msgLen_mono (by omega)
  · obtain ⟨hcu, hn, hk⟩ := hr
    have h1 := delRangeRespSize_le c hcu hk
    have h2 := Nat.mul_le_mul_right (kvRecMax km vm) hn
    simp only [respOpUSize]
    exact msgLen_mono (by omega)
  · exact hr.elim

/-- A repeated flat `ResponseOp` field: at most the count times the largest member's record. -/
theorem respOpsSize_le_flat {km vm n : Nat} (rs : List RespOpC) (h : ∀ r ∈ rs, respOpFlatIn km vm n r) :
    respOpsSize rs ≤ rs.length * msgLen (respOpFlatMax km vm n) := by
  induction rs with
  | nil => simp [respOpsSize]
  | cons r rs ih =>
    have h1 := msgLen_mono (respOpSize_le_flat r (h r (List.mem_cons_self ..)))
    have h2 := ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    simp only [respOpsSize, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **A flat `TxnResponse` within (`km`, `vm`), each member at most `n` key-values**: no unknown fields in it and
its header, every member flat within the bounds. -/
def txnRespFlatIn (km vm n : Nat) (t : TxnRespC) : Prop :=
  t.uf = [] ∧ (∀ h, t.header = some h → h.uf = []) ∧ ∀ r ∈ t.responses, respOpFlatIn km vm n r

/-- **A flat `TxnResponse`**: a header, `succeeded` (2), and its members, each at most `respOpFlatMax`. -/
theorem txnRespSize_le_flat {km vm n : Nat} (t : TxnRespC) (h : txnRespFlatIn km vm n t) :
    txnRespSize t ≤ hdrRecMax + 2 + t.responses.length * msgLen (respOpFlatMax km vm n) := by
  obtain ⟨hu, hh, hr⟩ := h
  have h1 := optHdrSize_le t.header hh
  have h2 := txnBoolSize_le t.succeeded
  have h3 := respOpsSize_le_flat t.responses hr
  rw [txnRespSize_eq, hu, List.length_nil]
  unfold hdrOptSize
  omega

end EtcdPb
end EtcdGrove
end Perennial

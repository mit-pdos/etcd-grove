/-
**`TxnRequest`'s grpc request model as protobuf's codec** (#81 K-a2, step S6 preparation, 2026-12-04; design
`grpc/ka1/DESIGN.md` §2.2, §2.5; survey row 9, blockers A/A'/H): `pbTxnRequest` (`InvKVConn.lean`) restated
over its instance (`etcdserverpb/PbTxnRequest.lean`, `PbTxnRequestOwn.lean`: `TxnRequest` and `RequestOp` one
nested inductive, `TxnReqC`), with the bridge `CodecAtE`, read through `txnReqToM`.

**The model read off the content** (`txnReqToM`/`reqOpToM`/`reqOpsToM`, mutual, by structural recursion, as
the instance's own functions): each comparison by `cmpToM` (its enumerations' codes inverted, its operand read
off the oneof's member), each operation by its member as the old `reqOpAt` reads the struct (a get
`rangeReqToM`, a put `txn.putTxnOp ∘ putReqToM`, a delete `delRangeReqToM`, a nested transaction
recursively; the readings of `KVRequestCodec.lean`). The old model has no `RequestOp` without a member, no
comparison with a code outside the enumerations or an operand of another target's member, and no put that
ignores the value and carries one (`reqOpAt`'s `o.ignoreValue = true → o.val = []`): those are facts of the
content (`txnReqOkM`, recursive), in the encodings' `ok` and in both restated messages.

- `send`: an owned message (the instance's `ownC`: the outer struct owned, its elements frozen), **no unknown
  fields at any level** (`txnReqUfNil`: the old model's `wireLen` is claimed for such messages only), the
  content facts, the bound `txnWireLen t < grpcMsgMax` (which grpc's `Invoke` asks next to `send`), and the
  nesting within protobuf-go's recursion limit (`txnReqDepth c ≤ pbRecursionLimit`, option (1) of #81: at this
  type `marshals` means "encodes and round-trips", its depth part decode-only, so the sender proves it and the
  model meets the strict send clause, `pbTxnRequestU_sendMarshals`; `txnReqDepth_le_model` reads it off the
  model's `txnModelDepth`). The
  recursive size bound `txnReqSize c ≤ txnWireLen (txnReqToM c)` (`txnReqSize_le_wire`) is by mutual
  structural recursion: each level's tags and length prefixes fit in the `wireSlack` each comparison and
  operation counts.
- `recv`: frozen (`∃ c, roC l c ∗ ⌜txnReqToM c = t ∧ txnReqOkM c ∧ txnWireLen t < grpcMsgMax ∧ txnReqDepth c ≤
  pbRecursionLimit⌝`), by the
  instance's freeze law (a hypothesis, `txnReqFreezeLaw`, #37's).

**The compat lemmas are false** (neither is stated):
- *old `send` ⊢ new `send`*: the old message's nested comparisons and operations are plain read-only cells
  (`txnReqAt`: `comparesAt`, `reqOpsAt`), without protobuf's runtime invariant (`pbMsg`, which the instance's
  `ownC` asks of each element: `cmpRoC`, `reqOpsRoC`), and their unknown fields are not pinned (only the outer
  struct's are, the old model's docstring). A frozen message cannot be made of them; as for the frozen replies,
  the producer must build the elements as protobuf's (owned, then frozen). **The producer's route** (the
  client's `Op.toTxnRequest` literals to the new `send`) needs laws the instance does not export:
  `txnReqOwnC_intro` (a struct literal with frozen elements is an owned `TxnRequest`), `reqOpOwnC_intro` (one
  per member), and the freeze laws of `RequestOp` and `Compare` (`reqOpOwnC ⊢ reqOpRoC`, `cmpOwnC ⊢ cmpRoC`;
  `cmpOwnC_intro` exists). Asks for #37.
- *new `recv` ⊢ old `recv`* (`txn.txnRequestIs ∗ txnWireOk`), for the reasons `KVRequestCodec.lean` gives for
  Put, Range and DeleteRange, now at every depth: a nested put's `txn.putRequestIs` holds its size cache in the
  model's own invariant (`inv (nroot .@ "txn.putSizeCache") …`), which the frozen message holds in protobuf's
  (`pbMsg`); a comparison's, a range's and a delete's (`compareIs`, `rangeRequestIs`, `deleteRangeRequestIs`,
  and `txnWireOk`'s deletes) state that the decoded `RangeEnd` is `nil` or not empty, which `roC` does not
  record (a frozen message built by a sender may hold an empty non-`nil` slice).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn
public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-! ## The model read off the content (heap-free) -/

/-- A comparison target's code read back (`CmpTarget.code`'s inverse; any other code read as `VERSION`, which
`cmpOkM` rules out). -/
def cmpTargetOfCode (x : w32) : CmpTarget :=
  if x = W32 1 then .create else if x = W32 2 then .mod else if x = W32 3 then .value
  else if x = W32 4 then .lease else .version

/-- A comparison operator's code read back (`CmpOp.code`'s inverse; any other code read as `EQUAL`). -/
def cmpOpOfCode (x : w32) : CmpOp :=
  if x = W32 1 then .gt else if x = W32 2 then .lt else if x = W32 3 then .neq else .eq

/-- The numeric operand of a comparison's oneof (`0` without one, or for a value). -/
def cmpTUNum : Option CmpTU → w64
  | some (.version v) => v
  | some (.createRevision v) => v
  | some (.modRevision v) => v
  | some (.lease v) => v
  | _ => W64 0

/-- The value operand of a comparison's oneof (empty without one, or for a number). -/
def cmpTUVal : Option CmpTU → GoString
  | some (.value bs) => bs
  | _ => []

/-- **A `*pb.Compare`'s model, read off its content.** -/
def cmpToM (c : CmpC) : CmpModel :=
  { key := c.key, rangeEnd := c.rangeEnd, target := cmpTargetOfCode c.target, op := cmpOpOfCode c.result,
    num := cmpTUNum c.targetUnion, val := cmpTUVal c.targetUnion }

/-- The oneof's member is the target's (or none): `compareUnionAt`'s shape. -/
def cmpTUFits : CmpTarget → Option CmpTU → Prop
  | _, none => True
  | .version, some (.version _) => True
  | .create, some (.createRevision _) => True
  | .mod, some (.modRevision _) => True
  | .value, some (.value _) => True
  | .lease, some (.lease _) => True
  | _, _ => False

/-- **The content facts of a comparison the old model holds**: its codes in the enumerations, its oneof's
member the target's. -/
def cmpOkM (c : CmpC) : Prop :=
  (cmpTargetOfCode c.target).code = c.target ∧ (cmpOpOfCode c.result).code = c.result ∧
    cmpTUFits (cmpTargetOfCode c.target) c.targetUnion

mutual
/-- **A `*pb.TxnRequest`'s model, read off its content.** -/
def txnReqToM : TxnReqC → TxnModel
  | .mk cs ss fs _ => ⟨cs.map cmpToM, reqOpsToM ss, reqOpsToM fs⟩
/-- **A `*pb.RequestOp`'s model, read off its content** (one without a member, which the old model has no
case for, read as an empty nested transaction: `reqOpOkM` rules it out). -/
def reqOpToM : ReqOpC → TxnOp
  | ⟨none, _⟩ => .txn [] [] []
  | ⟨some (.range r), _⟩ => .get (rangeReqToM r)
  | ⟨some (.put r), _⟩ => txn.putTxnOp (putReqToM r)
  | ⟨some (.delRange r), _⟩ => .delete (delRangeReqToM r)
  | ⟨some (.txn t), _⟩ => .txn (txnReqToM t).cmps (txnReqToM t).thenOps (txnReqToM t).elseOps
/-- Each operation's model. -/
def reqOpsToM : List ReqOpC → List TxnOp
  | [] => []
  | c :: cs => reqOpToM c :: reqOpsToM cs
end

mutual
/-- **The content facts the old model holds**, at every level: comparisons `cmpOkM`, every `RequestOp` with a
member, no put that ignores the value and carries one. -/
def txnReqOkM : TxnReqC → Prop
  | .mk cs ss fs _ => (∀ c ∈ cs, cmpOkM c) ∧ reqOpsOkM ss ∧ reqOpsOkM fs
def reqOpOkM : ReqOpC → Prop
  | ⟨none, _⟩ => False
  | ⟨some (.range _), _⟩ => True
  | ⟨some (.put r), _⟩ => r.ignoreValue = true → r.value = []
  | ⟨some (.delRange _), _⟩ => True
  | ⟨some (.txn t), _⟩ => txnReqOkM t
def reqOpsOkM : List ReqOpC → Prop
  | [] => True
  | c :: cs => reqOpOkM c ∧ reqOpsOkM cs
end

/-- **No unknown fields at any level** (the outer request's, each comparison's, each operation's and its
member's, recursively). -/
def txnReqUfNil (t : TxnReqC) : Prop := ∀ p ∈ txnReqLevels t, p.2 = []

theorem txnReqUfOk_of_nil {t : TxnReqC} (h : txnReqUfNil t) : txnReqUfOk t := by
  intro p hp
  rw [h p hp]
  exact ufWire_nil _

/-- **The encodings of a `*pb.TxnRequest` holding `t`** (heap-free): `txnReqEnc` of a content whose model is
`t`, within protobuf's recursion limit (it marshals), with no unknown fields at any level, the old model's
facts (`txnReqOkM`) and the request's bound below grpc's. -/
def txnReqEncU : TxnModel → List w8 → Prop :=
  wireEncRel txnReqToM
    (fun c => txnReqDepth c ≤ pbRecursionLimit ∧ txnReqUfNil c ∧ txnReqOkM c ∧
      txnWireLen (txnReqToM c) < grpcMsgMax)
    txnReqEnc

/-! ## The nesting read off the content -/

mutual
/-- A `RequestOp`'s nesting is at most its operation's. -/
theorem reqOpDepth_le_model : ∀ c : ReqOpC, reqOpDepth c ≤ txnOpDepth (reqOpToM c)
  | ⟨none, _⟩ => by simp [reqOpDepth, reqOpToM, txnOpDepth, txnOpsDepth]
  | ⟨some (.range _), _⟩ => by simp [reqOpDepth, reqOpToM, txnOpDepth]
  | ⟨some (.put r), _⟩ => by
    simp only [reqOpDepth, reqOpToM, txnOpDepth_putTxnOp]; omega
  | ⟨some (.delRange _), _⟩ => by simp [reqOpDepth, reqOpToM, txnOpDepth]
  | ⟨some (.txn t), _⟩ => by
    have h := txnReqDepth_le_model t
    simp only [reqOpDepth, reqOpToM, txnOpDepth_txn]
    change 1 + txnReqDepth t ≤ 1 + txnModelDepth (txnReqToM t)
    omega
/-- **A `TxnRequest`'s nesting is at most its model's** (`txnReqDepth c ≤ txnModelDepth (txnReqToM c)`; equal
when the content meets `txnReqOkM`, `txnReqDepth_eq_model`). -/
theorem txnReqDepth_le_model : ∀ t : TxnReqC, txnReqDepth t ≤ txnModelDepth (txnReqToM t)
  | .mk cs ss fs _ => by
    have h1 := reqOpsDepth_le_model ss
    have h2 := reqOpsDepth_le_model fs
    simp only [txnReqDepth, txnReqToM, txnModelDepth]
    rcases cs with _ | ⟨c, cs⟩ <;> simp only [List.map_nil, List.map_cons, List.isEmpty_nil,
      List.isEmpty_cons, reduceCtorEq, ↓reduceIte] <;> omega
theorem reqOpsDepth_le_model : ∀ cs : List ReqOpC, reqOpsDepth cs ≤ txnOpsDepth (reqOpsToM cs)
  | [] => by simp [reqOpsDepth, reqOpsToM, txnOpsDepth]
  | c :: cs => by
    have h1 := reqOpDepth_le_model c
    have h2 := reqOpsDepth_le_model cs
    simp only [reqOpsDepth, reqOpsToM, txnOpsDepth]; omega
end

mutual
theorem reqOpDepth_ge_model : ∀ c : ReqOpC, reqOpOkM c → txnOpDepth (reqOpToM c) ≤ reqOpDepth c
  | ⟨none, _⟩, h => by simp only [reqOpOkM] at h
  | ⟨some (.range _), _⟩, _ => by simp [reqOpDepth, reqOpToM, txnOpDepth]
  | ⟨some (.put r), _⟩, _ => by
    simp only [reqOpDepth, reqOpToM, txnOpDepth_putTxnOp]; omega
  | ⟨some (.delRange _), _⟩, _ => by simp [reqOpDepth, reqOpToM, txnOpDepth]
  | ⟨some (.txn t), _⟩, h => by
    simp only [reqOpOkM] at h
    have h' := txnReqDepth_ge_model t h
    simp only [reqOpDepth, reqOpToM, txnOpDepth_txn]
    change 1 + txnModelDepth (txnReqToM t) ≤ 1 + txnReqDepth t
    omega
theorem txnReqDepth_ge_model : ∀ t : TxnReqC, txnReqOkM t → txnModelDepth (txnReqToM t) ≤ txnReqDepth t
  | .mk cs ss fs _, h => by
    simp only [txnReqOkM] at h
    have h1 := reqOpsDepth_ge_model ss h.2.1
    have h2 := reqOpsDepth_ge_model fs h.2.2
    simp only [txnReqDepth, txnReqToM, txnModelDepth]
    rcases cs with _ | ⟨c, cs⟩ <;> simp only [List.map_nil, List.map_cons, List.isEmpty_nil,
      List.isEmpty_cons, reduceCtorEq, ↓reduceIte] <;> omega
theorem reqOpsDepth_ge_model : ∀ cs : List ReqOpC, reqOpsOkM cs → txnOpsDepth (reqOpsToM cs) ≤ reqOpsDepth cs
  | [], _ => by simp [reqOpsDepth, reqOpsToM, txnOpsDepth]
  | c :: cs, h => by
    simp only [reqOpsOkM] at h
    have h1 := reqOpDepth_ge_model c h.1
    have h2 := reqOpsDepth_ge_model cs h.2
    simp only [reqOpsDepth, reqOpsToM, txnOpsDepth]; omega
end

/-- **A `TxnRequest`'s nesting is its model's** (`txnReqDepth c = txnModelDepth (txnReqToM c)`), for a content
the old model holds (`txnReqOkM`: a `RequestOp` without a member, read as an empty nested transaction, is
one level shallower than its reading). -/
theorem txnReqDepth_eq_model (t : TxnReqC) (h : txnReqOkM t) : txnReqDepth t = txnModelDepth (txnReqToM t) :=
  Nat.le_antisymm (txnReqDepth_le_model t) (txnReqDepth_ge_model t h)

/-! ## The recursive size bound -/

theorem txnReqCodec_varint5 (n : Nat) (h : n < 2 ^ 35) : varintSize n ≤ 5 :=
  varintSize_le_of_lt128 4 n (Nat.lt_of_lt_of_le h (by decide : (2 : Nat) ^ 35 ≤ 128 ^ (4 + 1)))

theorem txnReqCodec_msgLen_le (n : Nat) (h : n < 2 ^ 35) : msgLen n ≤ n + 6 := by
  have := txnReqCodec_varint5 n h
  unfold msgLen; omega

theorem txnReqCodec_msgLen2_le (n : Nat) (h : n < 2 ^ 34) : msgLen (msgLen n) ≤ n + 12 := by
  have h1 := txnReqCodec_msgLen_le n (by omega)
  have h2 := txnReqCodec_msgLen_le (msgLen n) (by omega)
  omega

theorem txnReqCodec_cmpLenSize64_le (bs : List w8) (h : bs.length < 2 ^ 64) :
    cmpLenSize64 bs ≤ bs.length + 12 := by
  have hv := varintSize_le_of_lt128 9 bs.length (Nat.lt_of_lt_of_le h (by decide))
  unfold cmpLenSize64
  split <;> omega

theorem txnReqCodec_cmpTUSize_le (o : Option CmpTU) (h : (cmpTUVal o).length < 2 ^ 64) :
    cmpTUSize o ≤ (cmpTUVal o).length + 11 := by
  rcases o with _ | (v | v | v | bs | v)
  · simp [cmpTUSize]
  · have := kvReqCodec_varint_le v; simp only [cmpTUSize]; omega
  · have := kvReqCodec_varint_le v; simp only [cmpTUSize]; omega
  · have := kvReqCodec_varint_le v; simp only [cmpTUSize]; omega
  · have hv := varintSize_le_of_lt128 9 bs.length
      (Nat.lt_of_lt_of_le (by simpa [cmpTUVal] using h) (by decide))
    simp only [cmpTUSize, cmpTUVal]; omega
  · have := kvReqCodec_varint_le v; simp only [cmpTUSize]; omega

theorem cmpWireLen_cmpToM (c : CmpC) :
    cmpWireLen (cmpToM c) = c.key.length + c.rangeEnd.length + (cmpTUVal c.targetUnion).length + wireSlack := by
  simp [cmpWireLen, cmpToM]

/-- A comparison's record fits in its bound. -/
theorem cmp_msgLen_le (c : CmpC) (hu : c.uf = []) (hw : cmpWireLen (cmpToM c) < 2 ^ 32) :
    msgLen (cmpSize c) ≤ cmpWireLen (cmpToM c) := by
  rw [cmpWireLen_cmpToM] at hw ⊢
  have h1 := kvReqCodec_varSize_le (W64 (sint.Z c.result))
  have h2 := kvReqCodec_varSize_le (W64 (sint.Z c.target))
  have h3 := kvReqCodec_lenSize_le c.key (by omega)
  have h4 := txnReqCodec_cmpLenSize64_le c.rangeEnd (by omega)
  have h5 := txnReqCodec_cmpTUSize_le c.targetUnion (by omega)
  have hs : cmpSize c ≤ c.key.length + c.rangeEnd.length + (cmpTUVal c.targetUnion).length + 56 := by
    unfold cmpSize; rw [hu]; simp only [List.length_nil]; omega
  have := txnReqCodec_msgLen_le (cmpSize c) (by omega)
  unfold wireSlack; omega

/-- The comparisons' records fit in their bounds. -/
theorem cmps_size_le : ∀ cs : List CmpC, (∀ c ∈ cs, c.uf = []) →
    ((cs.map cmpToM).map cmpWireLen).sum < 2 ^ 32 →
    (cs.map fun c => msgLen (cmpSize c)).sum ≤ ((cs.map cmpToM).map cmpWireLen).sum
  | [], _, _ => by simp
  | c :: cs, hu, hw => by
    simp only [List.map_cons, List.sum_cons] at hw ⊢
    have h1 := cmp_msgLen_le c (hu c (List.mem_cons_self ..)) (by omega)
    have h2 := cmps_size_le cs (fun d hd => hu d (List.mem_cons_of_mem _ hd)) (by omega)
    omega

theorem rangeReqSize_le_slack (r : RangeReqC) (h : r.uf = []) (hw : opWireLen (rangeReqToM r) < 2 ^ 32) :
    rangeReqSize r + 12 ≤ opWireLen (rangeReqToM r) := by
  rw [opWireLen_rangeReqToM] at hw ⊢
  have h1 := kvReqCodec_lenSize_le r.key (by omega)
  have h2 := kvReqCodec_lenSize_le r.rangeEnd (by omega)
  have h3 := kvReqCodec_varSize_le r.limit
  have h4 := kvReqCodec_varSize_le r.revision
  have h5 := kvReqCodec_varSize_le (W64 (sint.Z r.sortOrder))
  have h6 := kvReqCodec_varSize_le (W64 (sint.Z r.sortTarget))
  have h7 := kvReqCodec_varSize_le r.minModRevision
  have h8 := kvReqCodec_varSize_le r.maxModRevision
  have h9 := kvReqCodec_varSize_le r.minCreateRevision
  have h10 := kvReqCodec_varSize_le r.maxCreateRevision
  have b1 := rangeReqBoolSize_le r.serializable
  have b2 := rangeReqBoolSize_le r.keysOnly
  have b3 := rangeReqBoolSize_le r.countOnly
  unfold rangeReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]
  omega

theorem delRangeReqSize_le_slack (r : DelRangeReqC) (h : r.uf = [])
    (hw : opWireLen (delRangeReqToM r) < 2 ^ 32) : delRangeReqSize r + 12 ≤ opWireLen (delRangeReqToM r) := by
  rw [opWireLen_delRangeReqToM] at hw ⊢
  have h1 := kvReqCodec_lenSize_le r.key (by omega)
  have h2 := kvReqCodec_lenSize_le r.rangeEnd (by omega)
  unfold delRangeReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]
  split <;> omega

/-- A put's operation's bound: its key and value (none when it ignores the value) and the fixed part. -/
theorem putTxnOp_wireLen (r : PutReqC) (hv : r.ignoreValue = true → r.value = []) :
    (txn.putTxnOp (putReqToM r)).wireLen = r.key.length + r.value.length + wireSlack := by
  unfold txn.putTxnOp
  by_cases hiv : r.ignoreValue = true
  · have h0 := hv hiv
    simp [putReqToM, txn.putOpOf, hiv, h0, TxnOp.wireLen]
  · by_cases hil : r.ignoreLease = true
    · simp [putReqToM, txn.putOpOf, hiv, hil, TxnOp.wireLen]
    · simp [putReqToM, txn.putOpOf, hiv, hil, TxnOp.wireLen]

theorem putReqSize_le_slack (r : PutReqC) (h : r.uf = []) (hw : r.key.length + r.value.length < 2 ^ 32) :
    putReqSize r + 12 ≤ r.key.length + r.value.length + wireSlack := by
  have h1 := kvReqCodec_lenSize_le r.key (by omega)
  have h2 := kvReqCodec_lenSize_le r.value (by omega)
  have h3 := kvReqCodec_varint_le r.lease
  unfold putReqSize wireSlack
  rw [h]; simp only [List.length_nil]
  split <;> split <;> split <;> split <;> omega

theorem txnWireLen_txnReqToM (t : TxnReqC) :
    txnWireLen (txnReqToM t) = ((t.compare.map cmpToM).map cmpWireLen).sum +
      ((reqOpsToM t.success).map TxnOp.wireLen).sum + ((reqOpsToM t.failure).map TxnOp.wireLen).sum := by
  rcases t with ⟨cs, ss, fs, uf⟩
  simp [txnWireLen, txnReqToM, TxnReqC.compare, TxnReqC.success, TxnReqC.failure]

theorem reqOpsToM_wireLen_cons (c : ReqOpC) (cs : List ReqOpC) :
    ((reqOpsToM (c :: cs)).map TxnOp.wireLen).sum =
      (reqOpToM c).wireLen + ((reqOpsToM cs).map TxnOp.wireLen).sum := by
  simp [reqOpsToM]

mutual
/-- **A `RequestOp`'s record fits in its operation's bound** (by structural recursion). -/
theorem reqOp_msgLen_le : ∀ c : ReqOpC, (∀ p ∈ reqOpLevels c, p.2 = []) → reqOpOkM c →
    (reqOpToM c).wireLen < 2 ^ 32 → msgLen (reqOpSize c) ≤ (reqOpToM c).wireLen
  | ⟨none, _⟩, _, hok, _ => by simp only [reqOpOkM] at hok
  | ⟨some (.range r), uf⟩, hn, _, hw => by
    have hu : uf = [] := hn (reqOpSchema, uf) (by simp [reqOpLevels])
    have hr : r.uf = [] := hn (rangeReqSchema, r.uf) (by simp [reqOpLevels])
    simp only [reqOpToM, TxnOp.wireLen] at hw ⊢
    simp only [reqOpSize, hu, List.length_nil, Nat.add_zero]
    have h1 := rangeReqSize_le_slack r hr hw
    have h2 := txnReqCodec_msgLen2_le (rangeReqSize r) (by omega)
    omega
  | ⟨some (.put r), uf⟩, hn, hok, hw => by
    have hu : uf = [] := hn (reqOpSchema, uf) (by simp [reqOpLevels])
    have hr : r.uf = [] := hn (putReqSchema, r.uf) (by simp [reqOpLevels])
    simp only [reqOpOkM] at hok
    simp only [reqOpToM] at hw ⊢
    rw [putTxnOp_wireLen r hok] at hw ⊢
    simp only [reqOpSize, hu, List.length_nil, Nat.add_zero]
    have h1 := putReqSize_le_slack r hr (by unfold wireSlack at hw; omega)
    have h2 := txnReqCodec_msgLen2_le (putReqSize r) (by unfold wireSlack at h1; omega)
    omega
  | ⟨some (.delRange r), uf⟩, hn, _, hw => by
    have hu : uf = [] := hn (reqOpSchema, uf) (by simp [reqOpLevels])
    have hr : r.uf = [] := hn (delRangeReqSchema, r.uf) (by simp [reqOpLevels])
    simp only [reqOpToM, TxnOp.wireLen] at hw ⊢
    simp only [reqOpSize, hu, List.length_nil, Nat.add_zero]
    have h1 := delRangeReqSize_le_slack r hr hw
    have h2 := txnReqCodec_msgLen2_le (delRangeReqSize r) (by omega)
    omega
  | ⟨some (.txn t), uf⟩, hn, hok, hw => by
    have hu : uf = [] := hn (reqOpSchema, uf) (by simp [reqOpLevels])
    have ht : ∀ p ∈ txnReqLevels t, p.2 = [] := fun p hp => hn p (by
      simp only [reqOpLevels]; exact List.mem_cons_of_mem _ hp)
    simp only [reqOpOkM] at hok
    have he : (reqOpToM ⟨some (.txn t), uf⟩).wireLen = txnWireLen (txnReqToM t) + wireSlack := by
      simp only [reqOpToM, TxnOp.wireLen_txn, txnWireLen]
    rw [he] at hw ⊢
    simp only [reqOpSize, hu, List.length_nil, Nat.add_zero]
    have h1 := txnReq_size_le t ht hok (by unfold wireSlack at hw; omega)
    have h2 := txnReqCodec_msgLen2_le (txnReqSize t) (by unfold wireSlack at hw; omega)
    unfold wireSlack; omega
/-- **A `TxnRequest`'s size is within its model's bound.** -/
theorem txnReq_size_le : ∀ t : TxnReqC, (∀ p ∈ txnReqLevels t, p.2 = []) → txnReqOkM t →
    txnWireLen (txnReqToM t) < 2 ^ 32 → txnReqSize t ≤ txnWireLen (txnReqToM t)
  | .mk cs ss fs uf, hn, hok, hw => by
    have hu : uf = [] := hn (txnReqSchema, uf) (by rw [txnReqLevels_eq]; exact List.mem_cons_self ..)
    have hc : ∀ c ∈ cs, c.uf = [] := fun c hc => hn (cmpSchema, c.uf) (by
      rw [txnReqLevels_eq]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun c : CmpC => (cmpSchema, c.uf)) hc))))
    have hs : ∀ p ∈ reqOpsLevels ss, p.2 = [] := fun p hp => hn p (by
      rw [txnReqLevels_eq]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hp)))
    have hf : ∀ p ∈ reqOpsLevels fs, p.2 = [] := fun p hp => hn p (by
      rw [txnReqLevels_eq]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    simp only [txnReqOkM] at hok
    have hw' := hw
    rw [txnWireLen_txnReqToM] at hw' ⊢
    simp only [TxnReqC.compare, TxnReqC.success, TxnReqC.failure] at hw' ⊢
    simp only [txnReqSize, hu, List.length_nil, Nat.add_zero]
    have h1 := cmps_size_le cs hc (by omega)
    have h2 := reqOps_size_le ss hs hok.2.1 (by omega)
    have h3 := reqOps_size_le fs hf hok.2.2 (by omega)
    omega
/-- **The operations' records fit in their bounds.** -/
theorem reqOps_size_le : ∀ cs : List ReqOpC, (∀ p ∈ reqOpsLevels cs, p.2 = []) → reqOpsOkM cs →
    ((reqOpsToM cs).map TxnOp.wireLen).sum < 2 ^ 32 →
    reqOpsSize cs ≤ ((reqOpsToM cs).map TxnOp.wireLen).sum
  | [], _, _, _ => by simp [reqOpsSize, reqOpsToM]
  | c :: cs, hn, hok, hw => by
    simp only [reqOpsOkM] at hok
    rw [reqOpsToM_wireLen_cons] at hw ⊢
    simp only [reqOpsSize]
    have h1 := reqOp_msgLen_le c (fun p hp => hn p (by
      simp only [reqOpsLevels]; exact List.mem_append_left _ hp)) hok.1 (by omega)
    have h2 := reqOps_size_le cs (fun p hp => hn p (by
      simp only [reqOpsLevels]; exact List.mem_append_right _ hp)) hok.2 (by omega)
    omega
end

/-- **The recursive size bound** (the codec's `size c ≤ wireLen m`). -/
theorem txnReqSize_le_wire (c : TxnReqC) (hn : txnReqUfNil c) (hok : txnReqOkM c)
    (hw : txnWireLen (txnReqToM c) < grpcMsgMax) : txnReqSize c ≤ txnWireLen (txnReqToM c) :=
  txnReq_size_le c hn hok (by unfold grpcMsgMax at hw; exact hw)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode

theorem pbTxnReqO_ownC_eq : (pbTxnReqO (GF := GF)).ownC = txnReqOwnC := rfl

theorem pbHeld_txnReq_own (l : Loc) (c : TxnReqC) :
    pbHeld (pbTxnReqC (GF := GF)) pbTxnReqO PbHold.own l c = txnReqOwnC l c := rfl

/-! ## The restated model -/

/-- **A sender's `*TxnRequest` holding the transaction `t`** (restated): owned (the instance's `ownC`), no
unknown fields at any level, the old model's content facts, its encoding's bound below grpc's, and its nesting
within protobuf-go's recursion limit. At this type the instance's `marshals` means "encodes and round-trips":
its depth part is decode-only (protobuf-go's `Marshal` does not check the recursion limit; it marshals a
10001-deep `TxnRequest`), so a content nested too deep does not make `Marshal` refuse, and the sender proves
its content marshals (`pbTxnRequestU_sendMarshals`, the strict send clause; coordinator-E, #81 7427255871). -/
def txnReqSendU (l : Loc) (t : TxnModel) : IProp GF :=
  iprop(∃ c : TxnReqC, (pbTxnReqO (GF := GF)).ownC l c ∗
    ⌜txnReqToM c = t ∧ txnReqUfNil c ∧ txnReqOkM c ∧ txnWireLen t < grpcMsgMax ∧
      txnReqDepth c ≤ pbRecursionLimit⌝)

/-- **A received `*TxnRequest` holding the transaction `t`** (restated): frozen, the old model's content
facts, its encoding's bound below grpc's, its nesting within protobuf-go's recursion limit (the decoder's:
every encoding the wire relates to `t` is of such a content). -/
def txnReqRecvU (l : Loc) (t : TxnModel) : IProp GF :=
  iprop(∃ c : TxnReqC, (pbTxnReqC (GF := GF)).data.roC l c ∗
    ⌜txnReqToM c = t ∧ txnReqOkM c ∧ txnWireLen t < grpcMsgMax ∧ txnReqDepth c ≤ pbRecursionLimit⌝)

instance txnReqRecvU_persistent (l : Loc) (t : TxnModel) : Persistent (txnReqRecvU (GF := GF) l t) := by
  unfold txnReqRecvU; simp only [pbTxnReqC_roC]; infer_instance

/-- **`pbTxnRequest` restated over the instance.** -/
def pbTxnRequestU : ProtoMsg GF :=
  { pbTxnRequest with send := txnReqSendU, recv := txnReqRecvU,
                      recv_persistent := fun l t => txnReqRecvU_persistent l t }

theorem pbTxnRequestU_send : (pbTxnRequestU (GF := GF)).send = txnReqSendU := rfl

/-- **`TxnRequest`'s freeze law** (#37's, to come). -/
abbrev txnReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : TxnReqC), (pbTxnReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbTxnReqC (GF := GF)).data.roC l c

/-! ## The bridge -/

/-- **The restated `pbTxnRequest`'s sends marshal** (the strict send clause, `SendMarshalsW`, at the identity
projection): a sender's content is within the recursion limit (`txnReqSendU`), which `Marshal` does not
check (no `PbMarshalFailOk` at this instance). -/
theorem pbTxnRequestU_sendMarshals :
    (pbTxnRequestU (GF := GF)).SendMarshalsW (fun m => m) txnReqEncU pbTxnReqC pbTxnReqO txnReqToM := by
  intro l m
  rw [pbTxnRequestU_send]
  unfold txnReqSendU
  simp only [pbTxnReqO_ownC_eq]
  iintro ⟨%c, Hc, %Hv⟩
  obtain ⟨rfl, hn, hok, hw, hd⟩ := Hv
  iexists PbHold.own, c
  rw [pbHeld_txnReq_own]
  isplitr
  · ipureintro
    exact ⟨rfl, hd, ⟨c, rfl, ⟨hd, hn, hok, hw⟩, rfl⟩, fun _ => txnReqSize_le_wire c hn hok hw⟩
  isplitl [Hc]
  · iexact Hc
  · iintro H
    iexists c
    isplitl [H]
    · iexact H
    · ipureintro; exact ⟨rfl, hn, hok, hw, hd⟩

/-- **The restated `pbTxnRequest` is protobuf's codec at `pbTxnReqC`** (given the instance's freeze law). -/
theorem pbTxnRequestU_codecAt (hfz : txnReqFreezeLaw (GF := GF)) :
    (pbTxnRequestU (GF := GF)).CodecAtE txnReqEncU pbTxnReqC pbTxnReqO txnReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- soundness
    rintro m bs ⟨c, rfl, ⟨hd, hn, -, -⟩, rfl⟩
    exact ⟨c, rfl, hd, (pbTxnReqC_ufValid c).2 (txnReqUfOk_of_nil hn), rfl⟩
  · -- the sender's message: owned, comes back; its content marshals
    exact ProtoMsg.sendMarshalsW_send pbTxnRequestU_sendMarshals
  · -- a blank message is any owned message
    intro l
    change iprop(l ↦ (zero_val etcdserverpb.TxnRequest)) ⊢ txnReqAny l
    unfold txnReqAny
    iintro H; iexists _; iexact H
  · -- an owned message is any owned message
    intro l
    exact .rfl
  · -- the decoded message: owned, frozen by the instance's law
    intro l c _ huniq henc
    obtain ⟨c', hc', ⟨hd', hn', hok', hw'⟩, heq⟩ := henc
    have hcc : c' = c := huniq c' hd' ((pbTxnReqC_ufValid c').2 (txnReqUfOk_of_nil hn')) heq.symm
    subst hcc
    have hf : txnReqOwnC (GF := GF) l c' ⊢ |={⊤}=> txnReqRoC l c' := hfz l c'
    change txnReqOwnC l c' ⊢ |={⊤}=> iprop(txnReqRecvU l (txnReqToM c') ∗ True)
    iintro H
    imod hf $$ H with Hr
    imodintro
    isplitl
    · unfold txnReqRecvU
      simp only [pbTxnReqC_roC]
      iexists c'
      iframe Hr
      ipureintro; exact ⟨rfl, hok', hw', hd'⟩
    · ipureintro; trivial

end defs

end EtcdGrove
end Perennial

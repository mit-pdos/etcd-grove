/-
The server's requests and responses (`etcdserverpb`, names-only types with their fields) as
pure values: what a `*pb.RangeRequest`, `*pb.PutRequest`, `*pb.DeleteRangeRequest`,
`*pb.Compare` and `*pb.TxnRequest` denote in the client's transaction model
(`cache/v3/InvEtcdTxn.lean`: `TxnModel`, `TxnOp`, `CmpModel`, `OpFull`), and what the
responses hold. All the predicates are persistent: the server reads its requests and builds
its responses, and hands them on read-only. Lean-first; see `notes/decisions.md`, "The
server's txn: the two models meet, the sole writer as tokens".

**`OpFull` reused** for the three requests: a range request is a get's `OpFull` (`rangeOpOf`:
operation type `1`, the key, the range end, the revision, the limit, the sort, serializable,
keys-only, count-only and the four revision filters, exactly the fields `Op.toRangeRequest`
sends), a put request a put's (`putOpOf`: type `2`, key, value, lease, `PrevKv`,
`IgnoreValue`, `IgnoreLease`), a delete request a delete's (`deleteOpOf`: type `3`, key, range
end, `PrevKv`); the fields a request does not have are `OpFull.newOp`'s. So a server-side
statement is in the client's own terms (`rangeIn`, `rangeSel`, `kvFilterOk`, `rangeKvsOk`,
`effSortOrder`, `inRange`), and the model's `runTxn` applies as it is. *Rejected:* a record of
the request's fields (a second vocabulary, and a translation to `OpFull` in every statement).

**The range end** (`rangeEndOf`): the client model's `inRange key rangeEnd` reads `[]` as the
key alone and `[0]` as every key from `key` on. The server (`mkGteRange`) turns `[0]` into the
empty non-nil slice, and mvcc reads `end == nil` as the key alone and a non-nil empty `end` as
no upper bound (`treeIndex.Range`/`unsafeVisit`'s `len(end) > 0`; mvcc's `rangeAnswers` with
`endNil` and `inRange k [] _`). A request's `RangeEnd` thus denotes: `[]` if the slice is
`nil`, `[0]` if it is empty but not `nil` (no upper bound, as mvcc reads it), its contents
otherwise; on a request decoded from the wire (protobuf-go decodes an empty proto3 `bytes`
field as `nil`) the denotation is the client's. A comparison's range end is read the same way
(`applyCompare` also calls `mkGteRange`). **The predicates hold of a `nil` or non-empty `RangeEnd`
only** (`⌜esl = slice.nil ∨ e ≠ []⌝`, the last conjunct; nomode N1b-4, SpecPlan's `endsOk`): what
protobuf-go decodes (an empty proto3 `bytes` field is `nil`), so the denotation is the contents
(`rangeEndOf_ok`), the one byte `"\x00"` is `[0]` (every key from the key on, as `mkGteRange`, the
auth store's `isOpenEnded` and the watch read it), and the wire keeps it
(`notes/axiom-review/n1b4-gotest/`). A non-`nil` empty end, which only a request built in the
process can have and which Go itself reads two ways (mvcc: no upper bound; the auth checks: the key
alone), is outside them.

**Sort** (`rangeOpOf`): `sortSet` iff the order or the target is not zero (the client sends both
zero when it sets no sort); `OpFull.effSortOrder` then is the server's: no order and a target
other than the key is ascending, ascending by key is the default. Enumeration values outside
the protobuf's (a target above `VALUE`: the server panics; an order above `DESCEND`: it does not
sort) are the specs' business.

**Puts in a transaction** (`putTxnOp`): the server's put, total: `IgnoreValue` keeps the key's
value whatever `Value` is, `IgnoreLease` keeps its lease whatever `Lease` is (`put`); the
client's `txnOpOf` is partial because the client rejects the other combinations, which the
server does not see.

**The key's length** (2026-10-14, unit A2): each request's (and comparison's) `Key` slice is
shorter than `2 ^ 63 - 1` (`⌜sint.Z ksl.len < 2 ^ 63 - 1⌝`, the last conjunct): true of every
slice in memory, but not of the model's `make`, and the auth store's permission checks need it
(`adt.NewBytesAffinePoint`'s `make([]byte, len(key)+1)`). The decoding states it (grpc's `recv`,
`pbutil.MustUnmarshalMessage`); a proof that builds a request shows it.

**Transactions** (`txnRequestIs rt t`): the comparisons (`comparesIs`, each a `compareIs`: the
client's `compareAt` with the server's range end) and the two branches' `RequestOp`s, each
(`requestOpIs`) not nil and holding in its `Request` oneof the wrapper of its operation's kind
with a non-nil request: a range (`TxnOp.get`), a put (`putTxnOp`), a delete, or a nested
transaction (`TxnOp.txn`, recursively). An empty oneof (`Request == nil`) denotes nothing:
`executeTxn` dereferences the response `newTxnResp` left `nil` for it (the gRPC layer rejects
such requests). A range in a transaction is a `TxnOp.get` whatever its `Revision`: the model's
get reads the transaction's state; a range at another revision is the specs' premise.

**Responses** (`rangeResponseIs`, `putResponseIs`, `deleteRangeResponseIs`): the header (not
nil) and its revision, and the fields the server sets, read-only; the key-values as `kvIs` (the
server's own copy of the cache's `kvValAt`, without the cache's assumptions). A transaction's
response (`txnResponseIs`, mirroring `TxnOpResult`) is in `InvTxn.lean` (unit 3: it names the
server's range model, `RangeModel.lean`, which imports this file).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Base
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxn
public import Proof.go_etcd_io.raft.v3.ProjSimps
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrUf
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace txn

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## The requests, purely -/

/-- What a request's range end `RangeEnd` (the slice `sl` with contents `e`) denotes in the
client model's `inRange`: the key alone (`[]`) if `sl` is `nil`; every key from the key on
(`[0]`) if it is empty and not `nil` (as mvcc reads it, after `mkGteRange`); `[key, e)`
otherwise (`[0]` itself included: `mkGteRange` makes it the empty non-nil slice). -/
def rangeEndOf (sl : GoSlice) (e : GoString) : GoString :=
  if sl = slice.nil then [] else if e = [] then [W8 0] else e

/-- **The range end of a decoded request is its contents** (the predicates' last conjunct, see the
file header): a `nil` slice has none, a non-empty one is read as it is. -/
theorem rangeEndOf_ok (sl : GoSlice) (e : GoString) (hl : e.length = sint.nat sl.len)
    (h : sl = slice.nil ∨ e ≠ []) : rangeEndOf sl e = e := by
  unfold rangeEndOf
  by_cases h1 : sl = slice.nil
  · subst h1
    simp only [↓reduceIte]
    have : e.length = 0 := by rw [hl]; rfl
    exact (List.length_eq_zero_iff.1 this).symm
  · have h2 : e ≠ [] := h.resolve_left h1
    simp [h1, h2]

/-- The get a `*pb.RangeRequest` with these fields denotes (`re`: its `rangeEndOf`). -/
def rangeOpOf (key re : GoString) (rev limit : w64) (order target : w32)
    (serializable keysOnly countOnly : Bool) (minMod maxMod minCreate maxCreate : w64) : OpFull :=
  { OpFull.newOp with
    base := { OpModel.zero with
      countOnly := countOnly, sortSet := decide (order ≠ W32 0 ∨ target ≠ W32 0), limit := limit,
      minModRev := minMod, maxModRev := maxMod, minCreateRev := minCreate,
      maxCreateRev := maxCreate, rangeEnd := re, rev := rev, serializable := serializable },
    t := W64 1, key := key, keysOnly := keysOnly, rangeEndSet := decide (re ≠ []),
    sortTarget := W64 (sint.Z target), sortOrder := W64 (sint.Z order) }

/-- The put a `*pb.PutRequest` with these fields denotes. -/
def putOpOf (key value : GoString) (lease : w64) (prevKv ignoreValue ignoreLease : Bool) :
    OpFull :=
  { OpFull.newOp with
    base := { OpModel.zero with prevKV := prevKv },
    t := W64 2, key := key, val := value, leaseID := lease, ignoreValue := ignoreValue,
    ignoreLease := ignoreLease }

/-- The delete a `*pb.DeleteRangeRequest` with these fields denotes (`re`: its `rangeEndOf`). -/
def deleteOpOf (key re : GoString) (prevKv : Bool) : OpFull :=
  { OpFull.newOp with
    base := { OpModel.zero with prevKV := prevKv, rangeEnd := re },
    t := W64 3, key := key, rangeEndSet := decide (re ≠ []) }

proj_simps Perennial.EtcdGrove.txn.rangeOpOf Perennial.EtcdGrove.txn.putOpOf
  Perennial.EtcdGrove.txn.deleteOpOf

/-- **The server's put** (`put`, total): `IgnoreValue` keeps the key's value, `IgnoreLease` its
lease, whatever the request's value and lease are. -/
def putTxnOp (o : OpFull) : TxnOp :=
  if o.ignoreValue then .putIgnVal o.key (if o.ignoreLease then none else some o.leaseID)
  else if o.ignoreLease then .putKeep o.key o.val
  else .put o.key o.val o.leaseID

/-- **An operation of a transaction as the wire has it** (the auth plan's E3e, 2026-10-27): a get's,
a put's and a delete's `OpFull`, a nested transaction's comparisons and branches. Unlike `TxnOp`
(the client's model, which `putTxnOp` maps a put to), a put keeps its whole request, its `PrevKv`
included, which the auth layer's checks read (`checkPutAuth`: with `PrevKv`, a read of the key too);
`toOp` forgets it. -/
inductive TxnOpW where
  | get (o : OpFull)
  | put (o : OpFull)
  | delete (o : OpFull)
  | txn (cmps : List CmpModel) (thenOps elseOps : List TxnOpW)

/-- **A `*pb.TxnRequest` as the wire has it** (`TxnOpW`'s operations). -/
structure TxnModelW where
  cmps : List CmpModel
  thenOps : List TxnOpW
  elseOps : List TxnOpW

mutual
/-- The model's operation (`TxnOp`) of a wire operation: a put's `putTxnOp`. -/
def TxnOpW.toOp : TxnOpW → TxnOp
  | .get o => .get o
  | .put o => putTxnOp o
  | .delete o => .delete o
  | .txn cs ts es => .txn cs (TxnOpW.toOps ts) (TxnOpW.toOps es)

/-- The model's operations of wire operations, in order. -/
def TxnOpW.toOps : List TxnOpW → List TxnOp
  | [] => []
  | op :: ops => op.toOp :: TxnOpW.toOps ops
end

/-- The model's transaction (`TxnModel`) of a wire transaction. -/
def TxnModelW.toModel (t : TxnModelW) : TxnModel :=
  { cmps := t.cmps, thenOps := TxnOpW.toOps t.thenOps, elseOps := TxnOpW.toOps t.elseOps }

theorem TxnOpW.toOps_eq_map : ∀ l : List TxnOpW, TxnOpW.toOps l = l.map TxnOpW.toOp
  | [] => rfl
  | op :: ops => by simp only [TxnOpW.toOps, List.map_cons, TxnOpW.toOps_eq_map ops]

theorem TxnOpW.toOps_append (l l' : List TxnOpW) :
    TxnOpW.toOps (l ++ l') = TxnOpW.toOps l ++ TxnOpW.toOps l' := by
  simp only [TxnOpW.toOps_eq_map, List.map_append]

/-- **A put's request names the lease `0` under `IgnoreLease`** (kvscw P5, #84, 2026-12-06): what
`checkPutRequest` (`api/v3rpc/key.go:189`, `ErrGRPCLeaseProvided`) checks of every put of a request
before it is proposed. The model's `putKeep`/`putIgnVal _ none` forget the request's lease, which
`checkLease` still looks up; this fact makes the lookup the one of the lease `0` (skipped). -/
def putWireOk (o : OpFull) : Prop := o.ignoreLease = true → o.leaseID = W64 0

mutual
/-- **Every put of a wire operation, at any depth, is `putWireOk`.** -/
def TxnOpW.wireOk : TxnOpW → Prop
  | .put o => putWireOk o
  | .txn _ ts es => TxnOpW.opsWireOk ts ∧ TxnOpW.opsWireOk es
  | _ => True

/-- Every wire operation `wireOk`. -/
def TxnOpW.opsWireOk : List TxnOpW → Prop
  | [] => True
  | op :: ops => op.wireOk ∧ TxnOpW.opsWireOk ops
end

/-- **Every put of a wire transaction, at any depth, names the lease `0` under `IgnoreLease`**
(`putWireOk`; kvscw P5). -/
def TxnModelW.wireOk (t : TxnModelW) : Prop := TxnOpW.opsWireOk t.thenOps ∧ TxnOpW.opsWireOk t.elseOps

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ## The requests in the heap -/

/-- The `*pb.RangeRequest` `r` (not nil) denotes the get `o`: its fields, read-only; its range end
`nil` or not empty (see the file header). -/
def rangeRequestIs (r : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜r ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (k e : GoString) (rev limit : w64)
      (order target : w32) (ser ko co : Bool) (minM maxM minC maxC : w64),
    structFieldRef etcdserverpb.RangeRequest go!"Key" r ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.RangeRequest go!"RangeEnd" r ↦□ esl ∗ esl ↦*□ e ∗
    structFieldRef etcdserverpb.RangeRequest go!"Limit" r ↦□ limit ∗
    structFieldRef etcdserverpb.RangeRequest go!"Revision" r ↦□ rev ∗
    structFieldRef etcdserverpb.RangeRequest go!"SortOrder" r ↦□ order ∗
    structFieldRef etcdserverpb.RangeRequest go!"SortTarget" r ↦□ target ∗
    structFieldRef etcdserverpb.RangeRequest go!"Serializable" r ↦□ ser ∗
    structFieldRef etcdserverpb.RangeRequest go!"KeysOnly" r ↦□ ko ∗
    structFieldRef etcdserverpb.RangeRequest go!"CountOnly" r ↦□ co ∗
    structFieldRef etcdserverpb.RangeRequest go!"MinModRevision" r ↦□ minM ∗
    structFieldRef etcdserverpb.RangeRequest go!"MaxModRevision" r ↦□ maxM ∗
    structFieldRef etcdserverpb.RangeRequest go!"MinCreateRevision" r ↦□ minC ∗
    structFieldRef etcdserverpb.RangeRequest go!"MaxCreateRevision" r ↦□ maxC ∗
    ⌜o = rangeOpOf k (rangeEndOf esl e) rev limit order target ser ko co minM maxM minC maxC⌝ ∗
    ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝ ∗ ⌜esl = slice.nil ∨ e ≠ []⌝)

instance rangeRequestIs_persistent (r : Loc) (o : OpFull) :
    Persistent (rangeRequestIs (GF := GF) r o) := by
  unfold rangeRequestIs; infer_instance

/-- The `*pb.PutRequest` `p` (not nil) denotes the put `o`: its fields, read-only. Its hidden cells
(`state`, and `sizeCache`, which `proto.Size` stores atomically) are in protobuf's own invariant
(`pbCacheInv`, as a frozen message's: `EtcdPb.putReqRoC`) at the message's own unknown fields
(`pbUfRo`: the size it caches counts them), so that `proto.Size(p)` keeps the request
persistent. (Until 2026-12-22 the size cache alone was in an invariant of this predicate, which no frozen
message could share; `notes/specs-only/ledger.md`.) -/
def putRequestIs (p : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (ksl vsl : GoSlice) (k v : GoString) (lease : w64) (pk iv il : Bool),
    structFieldRef etcdserverpb.PutRequest go!"Key" p ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.PutRequest go!"Value" p ↦□ vsl ∗ vsl ↦*□ v ∗
    structFieldRef etcdserverpb.PutRequest go!"Lease" p ↦□ lease ∗
    structFieldRef etcdserverpb.PutRequest go!"PrevKv" p ↦□ pk ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreValue" p ↦□ iv ∗
    structFieldRef etcdserverpb.PutRequest go!"IgnoreLease" p ↦□ il ∗
    (∃ uf : List w8, (∃ γ : GName, pbCacheInv etcdserverpb.PutRequest p uf γ) ∗
      EtcdPb.pbUfRo etcdserverpb.PutRequest p uf) ∗
    ⌜o = putOpOf k v lease pk iv il⌝ ∗ ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝)

instance putRequestIs_persistent (p : Loc) (o : OpFull) :
    Persistent (putRequestIs (GF := GF) p o) := by
  unfold putRequestIs; infer_instance

/-- The `*pb.DeleteRangeRequest` `d` (not nil) denotes the delete `o`: its fields,
read-only. -/
def deleteRangeRequestIs (d : Loc) (o : OpFull) : IProp GF :=
  iprop(⌜d ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (k e : GoString) (pk : Bool),
    structFieldRef etcdserverpb.DeleteRangeRequest go!"Key" d ↦□ ksl ∗ ksl ↦*□ k ∗
    structFieldRef etcdserverpb.DeleteRangeRequest go!"RangeEnd" d ↦□ esl ∗ esl ↦*□ e ∗
    structFieldRef etcdserverpb.DeleteRangeRequest go!"PrevKv" d ↦□ pk ∗
    ⌜o = deleteOpOf k (rangeEndOf esl e) pk⌝ ∗ ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝ ∗
    ⌜esl = slice.nil ∨ e ≠ []⌝)

instance deleteRangeRequestIs_persistent (d : Loc) (o : OpFull) :
    Persistent (deleteRangeRequestIs (GF := GF) d o) := by
  unfold deleteRangeRequestIs; infer_instance

/-- The `*pb.Compare` `c` (not nil) denotes the comparison `cm`: the client's `compareAt`
(the target, the operator, the key, the operand), with the range end as the server reads it
(`rangeEndOf`). Comparisons with a target or an operator outside the protobuf's enumeration, or
an operand of another target's type, denote nothing; the operand's wrapper is not a typed `nil`
(`compareKV` would read none: `tv != nil`; protobuf never decodes one). -/
def compareIs (c : Loc) (cm : CmpModel) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ ∃ (ksl esl : GoSlice) (e : GoString) (u : GoInterface),
    structFieldRef etcdserverpb.Compare go!"Result" c ↦□ cm.op.code ∗
    structFieldRef etcdserverpb.Compare go!"Target" c ↦□ cm.target.code ∗
    structFieldRef etcdserverpb.Compare go!"Key" c ↦□ ksl ∗ ksl ↦*□ cm.key ∗
    structFieldRef etcdserverpb.Compare go!"RangeEnd" c ↦□ esl ∗ esl ↦*□ e ∗
    ⌜cm.rangeEnd = rangeEndOf esl e⌝ ∗
    structFieldRef etcdserverpb.Compare go!"TargetUnion" c ↦□ u ∗ compareUnionAt u cm ∗
    ⌜∀ (t : go.GoType) (w : Loc), u = interface.mkOk t #w → w ≠ null⌝ ∗
    ⌜sint.Z ksl.len < 2 ^ 63 - 1⌝ ∗ ⌜esl = slice.nil ∨ e ≠ []⌝)

instance compareIs_persistent (c : Loc) (cm : CmpModel) :
    Persistent (compareIs (GF := GF) c cm) := by
  unfold compareIs; infer_instance

/-- The `*pb.Compare`s `ps` denote, in order, the comparisons `cms`. -/
def comparesIs (ps : List Loc) (cms : List CmpModel) : IProp GF :=
  iprop(⌜ps.length = cms.length⌝ ∗
    □ ∀ (i : Nat) (p : Loc) (cm : CmpModel), ⌜ps[i]? = some p⌝ -∗ ⌜cms[i]? = some cm⌝ -∗
      compareIs p cm)

instance comparesIs_persistent (ps : List Loc) (cms : List CmpModel) :
    Persistent (comparesIs (GF := GF) ps cms) := by
  unfold comparesIs; infer_instance

mutual
/-- **The `*pb.RequestOp` `p` denotes the operation `op`** (read-only): not nil, its `Request`
oneof the wrapper of the operation's kind, holding a non-nil request that denotes it; a nested
transaction recursively (`txnFieldsIs`). A put's request names the lease `0` under `IgnoreLease`
(`putWireOk`, kvscw P5, #84, 2026-12-06: `checkPutRequest`'s, which every proposer's request passed; the
apply has it of a decoded entry from the KV invariant, `apply.rqOk`). -/
def requestOpIs (p : Loc) : TxnOp → IProp GF
  | .txn cs ts es => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
        structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
        comparesIs cps cs ∗
        structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
        requestOpsIs sps ts ∗
        structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
        requestOpsIs fps es))
  | op => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (u : GoInterface) (w r : Loc) (o : OpFull),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□ u ∗
      ((⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w ∧
          op = .get o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
        rangeRequestIs r o) ∨
       (⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w ∧
          op = putTxnOp o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
        putRequestIs r o ∗ ⌜putWireOk o⌝) ∨
       (⌜u = interface.mkOk
            (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w ∧
          op = .delete o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
        deleteRangeRequestIs r o))))

/-- The `*pb.RequestOp`s `ps` denote, in order, the operations `ops`. -/
def requestOpsIs : List Loc → List TxnOp → IProp GF
  | [], [] => iprop(True)
  | p :: ps, op :: ops => iprop(requestOpIs p op ∗ requestOpsIs ps ops)
  | _, _ => iprop(False)

end

/-- The fields of the `*pb.TxnRequest` `r` (read-only): its comparisons denote `cs`, its
`Success` and `Failure` operations `ts` and `es`. -/
def txnFieldsIs (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) : IProp GF :=
  iprop(∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
    structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
    comparesIs cps cs ∗
    structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
    requestOpsIs sps ts ∗
    structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
    requestOpsIs fps es)
instance requestOpIs_persistent (p : Loc) (op : TxnOp) :
    Persistent (requestOpIs (GF := GF) p op) := by
  cases op <;> unfold requestOpIs <;> infer_instance

instance requestOpsIs_persistent (ps : List Loc) (ops : List TxnOp) :
    Persistent (requestOpsIs (GF := GF) ps ops) := by
  induction ops generalizing ps with
  | nil => cases ps <;> unfold requestOpsIs <;> infer_instance
  | cons op ops ih => cases ps <;> unfold requestOpsIs <;> infer_instance

instance txnFieldsIs_persistent (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) :
    Persistent (txnFieldsIs (GF := GF) r cs ts es) := by
  unfold txnFieldsIs; infer_instance

/-- **The `*pb.TxnRequest` `rt` denotes the transaction `t`** (read-only; not nil). -/
def txnRequestIs (rt : Loc) (t : TxnModel) : IProp GF :=
  iprop(⌜rt ≠ null⌝ ∗ txnFieldsIs rt t.cmps t.thenOps t.elseOps)

instance txnRequestIs_persistent (rt : Loc) (t : TxnModel) :
    Persistent (txnRequestIs (GF := GF) rt t) := by
  unfold txnRequestIs; infer_instance

mutual
/-- **`requestOpIs` without the wire fact** (kvscw P5, #84, 2026-12-06: `requestOpIs` until P5): what a
receiver of any sender's request has (the codec registry's `pbTxnRequest.recv`: a sender may set `IgnoreLease`
with a lease, which `checkPutRequest` then refuses). -/
def requestOpIs0 (p : Loc) : TxnOp → IProp GF
  | .txn cs ts es => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
        structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
        comparesIs cps cs ∗
        structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
        requestOpsIs0 sps ts ∗
        structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
        requestOpsIs0 fps es))
  | op => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (u : GoInterface) (w r : Loc) (o : OpFull),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□ u ∗
      ((⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w ∧
          op = .get o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
        rangeRequestIs r o) ∨
       (⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w ∧
          op = putTxnOp o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
        putRequestIs r o) ∨
       (⌜u = interface.mkOk
            (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w ∧
          op = .delete o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
        deleteRangeRequestIs r o))))

/-- The `*pb.RequestOp`s `ps` denote, in order, the operations `ops`. -/
def requestOpsIs0 : List Loc → List TxnOp → IProp GF
  | [], [] => iprop(True)
  | p :: ps, op :: ops => iprop(requestOpIs0 p op ∗ requestOpsIs0 ps ops)
  | _, _ => iprop(False)

end

/-- The fields of the `*pb.TxnRequest` `r` (read-only): its comparisons denote `cs`, its
`Success` and `Failure` operations `ts` and `es`. -/
def txnFieldsIs0 (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) : IProp GF :=
  iprop(∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
    structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
    comparesIs cps cs ∗
    structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
    requestOpsIs0 sps ts ∗
    structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
    requestOpsIs0 fps es)
instance requestOpIs0_persistent (p : Loc) (op : TxnOp) :
    Persistent (requestOpIs0 (GF := GF) p op) := by
  cases op <;> unfold requestOpIs0 <;> infer_instance

instance requestOpsIs0_persistent (ps : List Loc) (ops : List TxnOp) :
    Persistent (requestOpsIs0 (GF := GF) ps ops) := by
  induction ops generalizing ps with
  | nil => cases ps <;> unfold requestOpsIs0 <;> infer_instance
  | cons op ops ih => cases ps <;> unfold requestOpsIs0 <;> infer_instance

instance txnFieldsIs0_persistent (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) :
    Persistent (txnFieldsIs0 (GF := GF) r cs ts es) := by
  unfold txnFieldsIs0; infer_instance

/-- **`txnRequestIs` without the wire fact** (`requestOpIs0`'s; kvscw P5). -/
def txnRequestIs0 (rt : Loc) (t : TxnModel) : IProp GF :=
  iprop(⌜rt ≠ null⌝ ∗ txnFieldsIs0 rt t.cmps t.thenOps t.elseOps)

instance txnRequestIs0_persistent (rt : Loc) (t : TxnModel) :
    Persistent (txnRequestIs0 (GF := GF) rt t) := by
  unfold txnRequestIs0 txnFieldsIs0; infer_instance

mutual
/-- **The `*pb.RequestOp` `p` denotes the wire operation `op`** (read-only; E3e): as
`requestOpIs`, with the request the wrapper holds (a put's whole `OpFull`, its `PrevKv` included)
pinned by the heap. -/
def requestOpIsW (p : Loc) : TxnOpW → IProp GF
  | .txn cs ts es => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
        structFieldRef etcdserverpb.TxnRequest go!"Compare" r ↦□ csl ∗ csl ↦*□ cps ∗
        comparesIs cps cs ∗
        structFieldRef etcdserverpb.TxnRequest go!"Success" r ↦□ ssl ∗ ssl ↦*□ sps ∗
        requestOpsIsW sps ts ∗
        structFieldRef etcdserverpb.TxnRequest go!"Failure" r ↦□ fsl ∗ fsl ↦*□ fps ∗
        requestOpsIsW fps es))
  | .get o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
      rangeRequestIs r o))
  | .put o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
      putRequestIs r o))
  | .delete o => iprop(□ (⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
      deleteRangeRequestIs r o))

/-- The `*pb.RequestOp`s `ps` denote, in order, the wire operations `ops`. -/
def requestOpsIsW : List Loc → List TxnOpW → IProp GF
  | [], [] => iprop(True)
  | p :: ps, op :: ops => iprop(requestOpIsW p op ∗ requestOpsIsW ps ops)
  | _, _ => iprop(False)
end

instance requestOpIsW_persistent (p : Loc) (op : TxnOpW) :
    Persistent (requestOpIsW (GF := GF) p op) := by
  cases op <;> unfold requestOpIsW <;> infer_instance

instance requestOpsIsW_persistent (ps : List Loc) (ops : List TxnOpW) :
    Persistent (requestOpsIsW (GF := GF) ps ops) := by
  induction ops generalizing ps with
  | nil => cases ps <;> unfold requestOpsIsW <;> infer_instance
  | cons op ops ih => cases ps <;> unfold requestOpsIsW <;> infer_instance

/-- **The `*pb.TxnRequest` `rt` denotes the wire transaction `t`** (read-only; not nil; E3e): as
`txnRequestIs`, each put's whole request pinned. -/
def txnRequestIsW (rt : Loc) (t : TxnModelW) : IProp GF :=
  iprop(⌜rt ≠ null⌝ ∗ ∃ (csl ssl fsl : GoSlice) (cps sps fps : List Loc),
    structFieldRef etcdserverpb.TxnRequest go!"Compare" rt ↦□ csl ∗ csl ↦*□ cps ∗
    comparesIs cps t.cmps ∗
    structFieldRef etcdserverpb.TxnRequest go!"Success" rt ↦□ ssl ∗ ssl ↦*□ sps ∗
    requestOpsIsW sps t.thenOps ∗
    structFieldRef etcdserverpb.TxnRequest go!"Failure" rt ↦□ fsl ∗ fsl ↦*□ fps ∗
    requestOpsIsW fps t.elseOps)

instance txnRequestIsW_persistent (rt : Loc) (t : TxnModelW) :
    Persistent (txnRequestIsW (GF := GF) rt t) := by
  unfold txnRequestIsW; infer_instance

/-! ## The requests with every level's unknown fields (F1's real fix, #84, 2026-12-06)

`proto.Marshal` reads (and copies) each message's hidden `unknownFields`, which the predicates above do not own. A
request the server decoded holds fresh such cells at every level; the proposers' specs and the gRPC request models'
`recv` take these forms, so that `proto.MarshalIRR`'s pre owns every level's (`apply.irrMarshalExtraIs`). Each is the
predicate above (the definition it unfolds to) and the unknown fields read-only at some value: a message's own
(`EtcdPb.pbUfRo`), or a transaction's whole tree (`EtcdPb.txnReqUfRo`, the decoder side's per-level tree, which follows
the same pointer cells itself: its comparisons', its operations', each operation's request's, nested transactions'). -/

/-- **`putRequestIs` and the request's unknown fields.** -/
def putRequestIsU (p : Loc) (o : OpFull) : IProp GF :=
  iprop(putRequestIs p o ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.PutRequest p u)

instance putRequestIsU_persistent (p : Loc) (o : OpFull) :
    Persistent (putRequestIsU (GF := GF) p o) := by
  unfold putRequestIsU; infer_instance

/-- **`deleteRangeRequestIs` and the request's unknown fields.** -/
def deleteRangeRequestIsU (d : Loc) (o : OpFull) : IProp GF :=
  iprop(deleteRangeRequestIs d o ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.DeleteRangeRequest d u)

instance deleteRangeRequestIsU_persistent (d : Loc) (o : OpFull) :
    Persistent (deleteRangeRequestIsU (GF := GF) d o) := by
  unfold deleteRangeRequestIsU; infer_instance

/-- **`txnRequestIs` and every level's unknown fields** (`EtcdPb.txnReqUfRo`, at some content). -/
def txnRequestIsU (rt : Loc) (t : TxnModel) : IProp GF :=
  iprop(txnRequestIs rt t ∗ ∃ c : EtcdPb.TxnReqC, EtcdPb.txnReqUfRo rt c)

instance txnRequestIsU_persistent (rt : Loc) (t : TxnModel) :
    Persistent (txnRequestIsU (GF := GF) rt t) := by
  unfold txnRequestIsU
  have : ∀ c, Persistent (EtcdPb.txnReqUfRo (GF := GF) rt c) := fun c => EtcdPb.txnReqUfRo_pers rt c
  infer_instance

/-- **`txnRequestIs0` and every level's unknown fields** (`txnRequestIsU` without the wire fact; kvscw P5):
what the codec registry's `pbTxnRequest.recv` gives a receiver of any sender's request. -/
def txnRequestIs0U (rt : Loc) (t : TxnModel) : IProp GF :=
  iprop(txnRequestIs0 rt t ∗ ∃ c : EtcdPb.TxnReqC, EtcdPb.txnReqUfRo rt c)

instance txnRequestIs0U_persistent (rt : Loc) (t : TxnModel) :
    Persistent (txnRequestIs0U (GF := GF) rt t) := by
  unfold txnRequestIs0U
  have : ∀ c, Persistent (EtcdPb.txnReqUfRo (GF := GF) rt c) := fun c => EtcdPb.txnReqUfRo_pers rt c
  infer_instance

/-! ## The responses -/

/-- The `*mvccpb.KeyValue` `l` holds `v` (its fields, read-only; as the cache's `kvValAt`), and
`l` is not `nil` (the fields' points-tos do not say it: a caller branching on `KV == nil` needs it;
the last conjunct, so that a pattern naming the fields before it is unchanged). -/
def kvIs (l : Loc) (v : EtcdKv) : IProp GF :=
  iprop(∃ keySl valSl : GoSlice,
    structFieldRef mvccpb.KeyValue go!"Key" l ↦□ keySl ∗ keySl ↦*□ v.key ∗
    structFieldRef mvccpb.KeyValue go!"CreateRevision" l ↦□ v.createRev ∗
    structFieldRef mvccpb.KeyValue go!"ModRevision" l ↦□ v.modRev ∗
    structFieldRef mvccpb.KeyValue go!"Version" l ↦□ v.version ∗
    structFieldRef mvccpb.KeyValue go!"Value" l ↦□ valSl ∗ valSl ↦*□ v.value ∗
    structFieldRef mvccpb.KeyValue go!"Lease" l ↦□ v.lease ∗ ⌜l ≠ null⌝)

instance kvIs_persistent (l : Loc) (v : EtcdKv) : Persistent (kvIs (GF := GF) l v) := by
  unfold kvIs; infer_instance

/-- The `*mvccpb.KeyValue`s `ps` hold, in order, the key-values `kvs` (read-only). -/
def kvsIs (ps : List Loc) (kvs : List EtcdKv) : IProp GF :=
  iprop(⌜ps.length = kvs.length⌝ ∗
    □ ∀ (i : Nat) (p : Loc) (v : EtcdKv), ⌜ps[i]? = some p⌝ -∗ ⌜kvs[i]? = some v⌝ -∗ kvIs p v)

instance kvsIs_persistent (ps : List Loc) (kvs : List EtcdKv) :
    Persistent (kvsIs (GF := GF) ps kvs) := by
  unfold kvsIs; infer_instance

/-- **The `*pb.RangeResponse` `resp`** (not nil, read-only): header revision `rev`, the
key-values `kvs`, `More`, `Count`. -/
def rangeResponseIs (resp : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64) :
    IProp GF :=
  iprop(⌜resp ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeResponse go!"Header" resp ↦□ h ∗ ⌜h ≠ null⌝ ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦□ sl ∗ sl ↦*□ ps ∗ kvsIs ps kvs ∗
    structFieldRef etcdserverpb.RangeResponse go!"More" resp ↦□ more ∗
    structFieldRef etcdserverpb.RangeResponse go!"Count" resp ↦□ count)

instance rangeResponseIs_persistent (resp : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool)
    (count : w64) : Persistent (rangeResponseIs (GF := GF) resp rev kvs more count) := by
  unfold rangeResponseIs; infer_instance

/-- **The response header at the field `hf`, its four id fields owned** (not persistent; beside a
response's read-only predicate, `putResponseIs`, ...): the header the field points to, not nil,
its `ClusterId`, `MemberId`, `RaftTerm` and `LeaderId` owned (any values: the txn package's
`&pb.ResponseHeader{}` leaves them `0`). The gRPC layer's `header.fill` writes them
(`v3rpc.hdrW`); the txn package, which allocates the header, hands them over through the apply
thread's result (2026-10-12, the request path's unit 3a). -/
def respHdrOwn (hf : Loc) : IProp GF :=
  iprop(∃ h : Loc, hf ↦□ h ∗ ⌜h ≠ null⌝ ∗ ∃ (c m t l : w64),
    structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" h ↦ c ∗
    structFieldRef etcdserverpb.ResponseHeader go!"MemberId" h ↦ m ∗
    structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" h ↦ t ∗
    structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" h ↦ l)

/-- **The `*pb.PutResponse` `resp`** (not nil, read-only): header revision `rev`, and the
previous key-value `prev` (`PrevKv`: nil for `none`). -/
def putResponseIs (resp : Loc) (rev : w64) (prev : Option EtcdKv) : IProp GF :=
  iprop(⌜resp ≠ null⌝ ∗ ∃ (h pk : Loc),
    structFieldRef etcdserverpb.PutResponse go!"Header" resp ↦□ h ∗ ⌜h ≠ null⌝ ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
    structFieldRef etcdserverpb.PutResponse go!"PrevKv" resp ↦□ pk ∗
    match prev with
    | none => iprop(⌜pk = null⌝)
    | some v => iprop(⌜pk ≠ null⌝ ∗ kvIs pk v))

instance putResponseIs_persistent (resp : Loc) (rev : w64) (prev : Option EtcdKv) :
    Persistent (putResponseIs (GF := GF) resp rev prev) := by
  unfold putResponseIs; cases prev <;> infer_instance

/-- **The `*pb.DeleteRangeResponse` `resp`** (not nil, read-only): header revision `rev`,
`Deleted` the number `n`, the previous key-values `prevs` (`PrevKvs`). -/
def deleteRangeResponseIs (resp : Loc) (rev : w64) (n : Nat) (prevs : List EtcdKv) :
    IProp GF :=
  iprop(⌜resp ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" resp ↦□ h ∗ ⌜h ≠ null⌝ ∗
    structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" resp ↦□ W64 (n : Int) ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" resp ↦□ sl ∗ sl ↦*□ ps ∗
    kvsIs ps prevs)

instance deleteRangeResponseIs_persistent (resp : Loc) (rev : w64) (n : Nat)
    (prevs : List EtcdKv) : Persistent (deleteRangeResponseIs (GF := GF) resp rev n prevs) := by
  unfold deleteRangeResponseIs; infer_instance

end defs

/-! ## Reading the request predicates -/

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode

theorem requestOpsIs_length :
    ∀ (ps : List Loc) (ops : List TxnOp), requestOpsIs (GF := GF) ps ops ⊢ ⌜ps.length = ops.length⌝
  | [], [] => by iintro -; ipureintro; rfl
  | _ :: ps, _ :: ops => by
    unfold requestOpsIs
    iintro ⟨-, H⟩
    ihave %h := requestOpsIs_length ps ops $$ H
    ipureintro; simp [h]
  | [], _ :: _ => by unfold requestOpsIs; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold requestOpsIs; iintro H; iexfalso; iexact H

/-- The `i`-th request of the list. -/
theorem requestOpsIs_elem :
    ∀ (ps : List Loc) (ops : List TxnOp) (i : Nat) (p : Loc), ps[i]? = some p →
      requestOpsIs (GF := GF) ps ops ⊢ ∃ op, ⌜ops[i]? = some op⌝ ∗ requestOpIs p op
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, _ => by unfold requestOpsIs; iintro H; iexfalso; iexact H
  | q :: ps, op :: ops, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold requestOpsIs
    iintro ⟨H, -⟩
    iexists op
    iframe H
    ipureintro; rfl
  | q :: ps, op :: ops, i + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    unfold requestOpsIs
    iintro ⟨-, H⟩
    iapply requestOpsIs_elem ps ops i p h $$ H

/-- The `i`-th request of the list (`requestOpsIs0`). -/
theorem requestOpsIs0_elem :
    ∀ (ps : List Loc) (ops : List TxnOp) (i : Nat) (p : Loc), ps[i]? = some p →
      requestOpsIs0 (GF := GF) ps ops ⊢ ∃ op, ⌜ops[i]? = some op⌝ ∗ requestOpIs0 p op
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, _ => by unfold requestOpsIs0; iintro H; iexfalso; iexact H
  | q :: ps, op :: ops, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold requestOpsIs0
    iintro ⟨H, -⟩
    iexists op
    iframe H
    ipureintro; rfl
  | q :: ps, op :: ops, i + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    unfold requestOpsIs0
    iintro ⟨-, H⟩
    iapply requestOpsIs0_elem ps ops i p h $$ H

/-- A `*pb.RequestOp` of `requestOpIs`: not nil, its `Request` oneof read-only, one of the four
wrappers, holding a non-nil request. -/
theorem requestOpIs_req (p : Loc) (op : TxnOp) :
    requestOpIs (GF := GF) p op ⊢ ⌜p ≠ null⌝ ∗ ∃ (u : GoInterface) (w : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□ u ∗
      ((⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w⌝ ∗
          ∃ (r : Loc) (o : OpFull),
          structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
          rangeRequestIs r o) ∨
       (⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w⌝ ∗
          ∃ (r : Loc) (o : OpFull),
          structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
          putRequestIs r o) ∨
       (⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w⌝ ∗
          ∃ (r : Loc) (o : OpFull),
          structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
          deleteRangeRequestIs r o) ∨
       ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w⌝) := by
  cases op
  case txn cs ts es =>
    unfold requestOpIs
    iintro #H
    icases H with ⟨%Hp, %w, %r, #Hu, -⟩
    isplitr; · ipureintro; exact Hp
    iexists _, w
    iframe Hu
    iright; iright; iright; ipureintro; rfl
  all_goals
    unfold requestOpIs
    iintro #H
    icases H with ⟨%Hp, %u, %w, %r, %o, #Hu, H⟩
    isplitr; · ipureintro; exact Hp
    iexists u, w
    iframe Hu
    icases H with (⟨⟨%Hu', -⟩, #Hw, #Hr⟩ | ⟨⟨%Hu', -⟩, #Hw, #Hr, -⟩ | ⟨⟨%Hu', -⟩, #Hw, #Hr⟩)
    · ileft; isplitr; · ipureintro; exact Hu'
      iexists r, o; iframe #
    · iright; ileft; isplitr; · ipureintro; exact Hu'
      iexists r, o; iframe #
    · iright; iright; ileft; isplitr; · ipureintro; exact Hu'
      iexists r, o; iframe #

/-- A nested transaction request op. -/
theorem requestOpIs_txn (p : Loc) (cs : List CmpModel) (ts es : List TxnOp) :
    requestOpIs (GF := GF) p (.txn cs ts es) ⊢ ⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗
      txnRequestIs r { cmps := cs, thenOps := ts, elseOps := es } := by
  unfold requestOpIs
  iintro #⟨%Hp, %w, %r, #Hu, #Hw, %Hr, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs,
    #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
  isplitl []; · ipureintro; exact Hp
  iexists w, r
  iframe Hu Hw
  unfold txnRequestIs txnFieldsIs
  isplitl []; · ipureintro; exact Hr
  iexists csl, ssl, fsl, cps, sps, fps
  iframe Hc Hcs Hcm Hs Hss Hsm Hf Hfs Hfm

/-- A `*pb.RequestOp`'s four kinds, as a type switch on its `Request` sees them. -/
theorem requestOpIs_cases (p : Loc) (op : TxnOp) :
    requestOpIs (GF := GF) p op ⊢ ⌜p ≠ null⌝ ∗
      ((∃ (w r : Loc) (o : OpFull), ⌜op = .get o⌝ ∗
          structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
            (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w :
              GoInterface) ∗
          structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
          rangeRequestIs r o) ∨
       (∃ (w r : Loc) (o : OpFull), ⌜op = putTxnOp o ∧ putWireOk o⌝ ∗
          structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
            (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w :
              GoInterface) ∗
          structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
          putRequestIs r o) ∨
       (∃ (w r : Loc) (o : OpFull), ⌜op = .delete o⌝ ∗
          structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
            (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w :
              GoInterface) ∗
          structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
          deleteRangeRequestIs r o) ∨
       (∃ (w r : Loc) (cs : List CmpModel) (ts es : List TxnOp), ⌜op = .txn cs ts es⌝ ∗
          structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
            (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
              GoInterface) ∗
          structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗
          txnRequestIs r { cmps := cs, thenOps := ts, elseOps := es })) := by
  cases op
  case txn cs ts es =>
    unfold requestOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #H1, #H2, #H3, #H4,
      #H5, #H6, #H7, #H8, #H9⟩
    isplitl []
    · ipureintro; exact Hpn
    iright; iright; iright
    iexists w, r, cs, ts, es
    isplitl []
    · ipureintro; rfl
    iframe HR Hw
    unfold txnRequestIs txnFieldsIs
    isplitl []
    · ipureintro; exact Hrn
    iexists csl, ssl, fsl, cps, sps, fps
    iframe #
  all_goals
    unfold requestOpIs
    iintro #⟨%Hpn, %u, %w, %r, %o, #HR, (⟨%Hu, #Hw, #Hr⟩ | ⟨%Hu, #Hw, #Hr, %Hz⟩ | ⟨%Hu, #Hw, #Hr⟩)⟩
    all_goals
      obtain ⟨rfl, hop⟩ := Hu
      isplitl []
      · ipureintro; exact Hpn
    · ileft; iexists w, r, o; iframe #; ipureintro; exact hop
    · iright; ileft; iexists w, r, o; iframe #; ipureintro; exact ⟨hop, Hz⟩
    · iright; iright; ileft; iexists w, r, o; iframe #; ipureintro; exact hop

/-! ## The wire transaction and the model's (E3e) -/

theorem requestOpsIsW_length :
    ∀ (ps : List Loc) (ops : List TxnOpW), requestOpsIsW (GF := GF) ps ops ⊢ ⌜ps.length = ops.length⌝
  | [], [] => by iintro -; ipureintro; rfl
  | _ :: ps, _ :: ops => by
    simp only [requestOpsIsW]
    iintro ⟨-, H⟩
    ihave %h := requestOpsIsW_length ps ops $$ H
    ipureintro; simp [h]
  | [], _ :: _ => by unfold requestOpsIsW; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold requestOpsIsW; iintro H; iexfalso; iexact H

/-- The `i`-th wire operation of the list. -/
theorem requestOpsIsW_elem :
    ∀ (ps : List Loc) (ops : List TxnOpW) (i : Nat) (p : Loc), ps[i]? = some p →
      requestOpsIsW (GF := GF) ps ops ⊢ ∃ op, ⌜ops[i]? = some op⌝ ∗ requestOpIsW p op
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, _ => by unfold requestOpsIsW; iintro H; iexfalso; iexact H
  | q :: ps, op :: ops, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [requestOpsIsW]
    iintro ⟨H, -⟩
    iexists op
    iframe H
    ipureintro; rfl
  | q :: ps, op :: ops, i + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    simp only [requestOpsIsW]
    iintro ⟨-, H⟩
    iapply requestOpsIsW_elem ps ops i p h $$ H

/-- A nested transaction's wire operation: its `TxnRequest`'s `txnRequestIsW`. -/
theorem requestOpIsW_txn (p : Loc) (cs : List CmpModel) (ts es : List TxnOpW) :
    requestOpIsW (GF := GF) p (.txn cs ts es) ⊢ ⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.RequestOp_RequestTxn go!"RequestTxn" w ↦□ r ∗
      txnRequestIsW r { cmps := cs, thenOps := ts, elseOps := es } := by
  unfold requestOpIsW
  iintro #⟨%Hp, %w, %r, #Hu, #Hw, %Hr, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs,
    #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
  isplitl []; · ipureintro; exact Hp
  iexists w, r
  iframe Hu Hw
  unfold txnRequestIsW
  isplitl []; · ipureintro; exact Hr
  iexists csl, ssl, fsl, cps, sps, fps
  iframe Hc Hcs Hcm Hs Hss Hsm Hf Hfs Hfm

theorem putTxnOp_ne_txn (o : OpFull) (cs : List CmpModel) (ts es : List TxnOp) :
    putTxnOp o ≠ .txn cs ts es := by
  unfold putTxnOp; split <;> (try split) <;> simp

/-- `requestOpIs` of an operation that is not a nested transaction (the definition's second case). -/
theorem requestOpIs_nontxn (p : Loc) (op : TxnOp) (hnt : ∀ cs ts es, op ≠ .txn cs ts es) :
    requestOpIs (GF := GF) p op = iprop(□ (⌜p ≠ null⌝ ∗ ∃ (u : GoInterface) (w r : Loc) (o : OpFull),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□ u ∗
      ((⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w ∧
          op = .get o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
        rangeRequestIs r o) ∨
       (⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w ∧
          op = putTxnOp o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
        putRequestIs r o ∗ ⌜putWireOk o⌝) ∨
       (⌜u = interface.mkOk
            (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w ∧
          op = .delete o⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
        deleteRangeRequestIs r o)))) := by
  cases op with
  | txn cs ts es => exact absurd rfl (hnt cs ts es)
  | _ => rfl

/-- A non-transaction operation's wire operation. -/
theorem requestOpIs_W_nontxn (p : Loc) (op : TxnOp) (hnt : ∀ cs ts es, op ≠ .txn cs ts es) :
    requestOpIs (GF := GF) p op ⊢ ∃ ow : TxnOpW, ⌜ow.toOp = op ∧ ow.wireOk⌝ ∗ requestOpIsW p ow := by
  rw [requestOpIs_nontxn p op hnt]
  iintro #⟨%Hpn, %u, %w, %r, %o, #Hu, H⟩
  icases H with (⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr, %Hz⟩ | ⟨%Hc, #Hw, #Hr⟩)
  · obtain ⟨rfl, rfl⟩ := Hc
    iexists .get o
    isplitr; · ipureintro; exact ⟨rfl, trivial⟩
    unfold requestOpIsW
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe Hu Hw Hr
  · obtain ⟨rfl, rfl⟩ := Hc
    iexists .put o
    isplitr; · ipureintro; exact ⟨rfl, Hz⟩
    unfold requestOpIsW
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe Hu Hw Hr
  · obtain ⟨rfl, rfl⟩ := Hc
    iexists .delete o
    isplitr; · ipureintro; exact ⟨rfl, trivial⟩
    unfold requestOpIsW
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe Hu Hw Hr

mutual
/-- **A wire operation denotes its model's operation** (`requestOpIs` of `toOp`), when its puts name
the lease `0` under `IgnoreLease` (`wireOk`, kvscw P5). -/
theorem requestOpIsW_plain : ∀ (p : Loc) (op : TxnOpW), op.wireOk →
    requestOpIsW (GF := GF) p op ⊢ requestOpIs p op.toOp
  | p, .get o, _ => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    unfold requestOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists _, w, r, o
    iframe HR
    ileft
    iframe Hw Hr
    ipureintro; exact ⟨rfl, rfl⟩
  | p, .put o, hz => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    rw [requestOpIs_nontxn p _ (putTxnOp_ne_txn o)]
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists _, w, r, o
    iframe HR
    iright; ileft
    iframe Hw Hr
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · ipureintro; exact hz
  | p, .delete o, _ => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    unfold requestOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists _, w, r, o
    iframe HR
    iright; iright
    iframe Hw Hr
    ipureintro; exact ⟨rfl, rfl⟩
  | p, .txn cs ts es, hz => by
    unfold requestOpIsW
    simp only [TxnOpW.toOp]
    unfold requestOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm,
      #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
    ihave #Hsm' := requestOpsIsW_plain sps ts hz.1 $$ Hsm
    ihave #Hfm' := requestOpsIsW_plain fps es hz.2 $$ Hfm
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe HR Hw
    isplitr; · ipureintro; exact Hrn
    iexists csl, ssl, fsl, cps, sps, fps
    iframe #

/-- Wire operations denote their model's operations. -/
theorem requestOpsIsW_plain : ∀ (ps : List Loc) (ops : List TxnOpW), TxnOpW.opsWireOk ops →
    requestOpsIsW (GF := GF) ps ops ⊢ requestOpsIs ps (TxnOpW.toOps ops)
  | [], [], _ => by
    unfold requestOpsIsW
    simp only [TxnOpW.toOps]
    unfold requestOpsIs
    iintro -; itrivial
  | [], _ :: _, _ => by unfold requestOpsIsW; iintro H; iexfalso; iexact H
  | _ :: _, [], _ => by unfold requestOpsIsW; iintro H; iexfalso; iexact H
  | p :: ps, op :: ops, hz => by
    unfold requestOpsIsW
    simp only [TxnOpW.toOps]
    unfold requestOpsIs
    iintro ⟨H, Hs⟩
    isplitl [H]
    · iapply requestOpIsW_plain p op hz.1 $$ H
    · iapply requestOpsIsW_plain ps ops hz.2 $$ Hs
end

mutual
/-- **An operation's request, as the wire has it** (`requestOpIsW`, with the put's `PrevKv`): the
heap holds one whose model is the operation. -/
theorem requestOpIs_W : ∀ (p : Loc) (op : TxnOp),
    requestOpIs (GF := GF) p op ⊢ ∃ ow : TxnOpW, ⌜ow.toOp = op ∧ ow.wireOk⌝ ∗ requestOpIsW p ow
  | p, .get o => requestOpIs_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .put k v l => requestOpIs_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .putKeep k v => requestOpIs_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .putIgnVal k l => requestOpIs_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .delete o => requestOpIs_W_nontxn p _ (by intro _ _ _ h; cases h)
  | p, .txn cs ts es => by
    unfold requestOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm,
      #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
    ihave #⟨%ts', ⟨%Hts, %Hzt⟩, #Hsm'⟩ := requestOpsIs_W sps ts $$ Hsm
    ihave #⟨%es', ⟨%Hes, %Hze⟩, #Hfm'⟩ := requestOpsIs_W fps es $$ Hfm
    iexists .txn cs ts' es'
    isplitr; · ipureintro; exact ⟨by simp only [TxnOpW.toOp, Hts, Hes], Hzt, Hze⟩
    unfold requestOpIsW
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe HR Hw
    isplitr; · ipureintro; exact Hrn
    iexists csl, ssl, fsl, cps, sps, fps
    iframe #

/-- Operations' requests, as the wire has them. -/
theorem requestOpsIs_W : ∀ (ps : List Loc) (ops : List TxnOp),
    requestOpsIs (GF := GF) ps ops ⊢ ∃ ows : List TxnOpW,
      ⌜TxnOpW.toOps ows = ops ∧ TxnOpW.opsWireOk ows⌝ ∗ requestOpsIsW ps ows
  | [], [] => by
    unfold requestOpsIs
    iintro -
    iexists []
    isplitr; · ipureintro; exact ⟨rfl, trivial⟩
    unfold requestOpsIsW; itrivial
  | [], _ :: _ => by unfold requestOpsIs; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold requestOpsIs; iintro H; iexfalso; iexact H
  | p :: ps, op :: ops => by
    unfold requestOpsIs
    iintro ⟨H, Hs⟩
    ihave ⟨%ow, ⟨%How, %Hz⟩, H'⟩ := requestOpIs_W p op $$ H
    ihave ⟨%ows, ⟨%Hows, %Hzs⟩, Hs'⟩ := requestOpsIs_W ps ops $$ Hs
    iexists ow :: ows
    isplitr; · ipureintro; exact ⟨by simp only [TxnOpW.toOps, How, Hows], Hz, Hzs⟩
    simp only [requestOpsIsW]
    iframe H' Hs'
end

/-- **A wire transaction denotes its model** (`txnRequestIs` of `toModel`), when its puts name the
lease `0` under `IgnoreLease` (`wireOk`, kvscw P5). -/
theorem txnRequestIsW_plain (rt : Loc) (t : TxnModelW) (hz : t.wireOk) :
    txnRequestIsW (GF := GF) rt t ⊢ txnRequestIs rt t.toModel := by
  unfold txnRequestIsW txnRequestIs txnFieldsIs
  iintro #⟨%Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs,
    #Hfm⟩
  ihave #Hsm' := requestOpsIsW_plain sps t.thenOps hz.1 $$ Hsm
  ihave #Hfm' := requestOpsIsW_plain fps t.elseOps hz.2 $$ Hfm
  simp only [TxnModelW.toModel]
  isplitr; · ipureintro; exact Hrn
  iexists csl, ssl, fsl, cps, sps, fps
  iframe #

/-- **A transaction's request, as the wire has it** (`txnRequestIsW`): the heap holds one whose
model is the transaction, its puts `wireOk` (E3e: what a proposer of `irrTxn` needs; kvscw P5 the
`wireOk`, which `apply.rqOk` keeps). -/
theorem txnRequestIs_Wz (rt : Loc) (t : TxnModel) :
    txnRequestIs (GF := GF) rt t ⊢ ∃ tw : TxnModelW, ⌜tw.toModel = t ∧ tw.wireOk⌝ ∗ txnRequestIsW rt tw := by
  obtain ⟨cs, ts, es⟩ := t
  unfold txnRequestIs txnFieldsIs
  iintro #⟨%Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs,
    #Hfm⟩
  ihave #⟨%ts', ⟨%Hts, %Hzt⟩, #Hsm'⟩ := requestOpsIs_W sps ts $$ Hsm
  ihave #⟨%es', ⟨%Hes, %Hze⟩, #Hfm'⟩ := requestOpsIs_W fps es $$ Hfm
  iexists { cmps := cs, thenOps := ts', elseOps := es' }
  isplitr; · ipureintro; exact ⟨by simp only [TxnModelW.toModel, Hts, Hes], Hzt, Hze⟩
  unfold txnRequestIsW
  isplitr; · ipureintro; exact Hrn
  iexists csl, ssl, fsl, cps, sps, fps
  iframe #

/-- **A transaction's request, as the wire has it** (`txnRequestIsW`): the heap holds one whose
model is the transaction (E3e: what a proposer of `irrTxn` needs). `txnRequestIs_Wz` also gives its
puts' `wireOk`. -/
theorem txnRequestIs_W (rt : Loc) (t : TxnModel) :
    txnRequestIs (GF := GF) rt t ⊢ ∃ tw : TxnModelW, ⌜tw.toModel = t⌝ ∗ txnRequestIsW rt tw := by
  iintro #H
  ihave #⟨%tw, ⟨%Ht, -⟩, #HW⟩ := txnRequestIs_Wz rt t $$ H
  iexists tw
  iframe HW
  ipureintro; exact Ht

mutual
/-- **`requestOpIs` gives `requestOpIs0`** (the wire fact dropped; kvscw P5). -/
theorem requestOpIs_weak : ∀ (p : Loc) (op : TxnOp), requestOpIs (GF := GF) p op ⊢ requestOpIs0 p op
  | p, .txn cs ts es => by
    unfold requestOpIs requestOpIs0
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm,
      #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
    ihave #Hsm' := requestOpsIs_weak sps ts $$ Hsm
    ihave #Hfm' := requestOpsIs_weak fps es $$ Hfm
    imodintro
    isplitr; · ipureintro; exact Hpn
    iexists w, r
    iframe HR Hw
    isplitr; · ipureintro; exact Hrn
    iexists csl, ssl, fsl, cps, sps, fps
    iframe #
  | p, .get o => by
    unfold requestOpIs requestOpIs0
    iintro #⟨%Hpn, %u, %w, %r, %o', #HR, (⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr, -⟩ | ⟨%Hc, #Hw, #Hr⟩)⟩ <;>
      (imodintro; isplitr; · ipureintro; exact Hpn) <;> iexists u, w, r, o' <;> iframe HR
    · ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; iright; iframe Hw Hr; ipureintro; exact Hc
  | p, .put k v l => by
    unfold requestOpIs requestOpIs0
    iintro #⟨%Hpn, %u, %w, %r, %o', #HR, (⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr, -⟩ | ⟨%Hc, #Hw, #Hr⟩)⟩ <;>
      (imodintro; isplitr; · ipureintro; exact Hpn) <;> iexists u, w, r, o' <;> iframe HR
    · ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; iright; iframe Hw Hr; ipureintro; exact Hc
  | p, .putKeep k v => by
    unfold requestOpIs requestOpIs0
    iintro #⟨%Hpn, %u, %w, %r, %o', #HR, (⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr, -⟩ | ⟨%Hc, #Hw, #Hr⟩)⟩ <;>
      (imodintro; isplitr; · ipureintro; exact Hpn) <;> iexists u, w, r, o' <;> iframe HR
    · ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; iright; iframe Hw Hr; ipureintro; exact Hc
  | p, .putIgnVal k l => by
    unfold requestOpIs requestOpIs0
    iintro #⟨%Hpn, %u, %w, %r, %o', #HR, (⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr, -⟩ | ⟨%Hc, #Hw, #Hr⟩)⟩ <;>
      (imodintro; isplitr; · ipureintro; exact Hpn) <;> iexists u, w, r, o' <;> iframe HR
    · ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; iright; iframe Hw Hr; ipureintro; exact Hc
  | p, .delete o => by
    unfold requestOpIs requestOpIs0
    iintro #⟨%Hpn, %u, %w, %r, %o', #HR, (⟨%Hc, #Hw, #Hr⟩ | ⟨%Hc, #Hw, #Hr, -⟩ | ⟨%Hc, #Hw, #Hr⟩)⟩ <;>
      (imodintro; isplitr; · ipureintro; exact Hpn) <;> iexists u, w, r, o' <;> iframe HR
    · ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; ileft; iframe Hw Hr; ipureintro; exact Hc
    · iright; iright; iframe Hw Hr; ipureintro; exact Hc

/-- `requestOpsIs` gives `requestOpsIs0`. -/
theorem requestOpsIs_weak : ∀ (ps : List Loc) (ops : List TxnOp),
    requestOpsIs (GF := GF) ps ops ⊢ requestOpsIs0 ps ops
  | [], [] => by unfold requestOpsIs requestOpsIs0; iintro -; itrivial
  | [], _ :: _ => by unfold requestOpsIs; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold requestOpsIs; iintro H; iexfalso; iexact H
  | p :: ps, op :: ops => by
    unfold requestOpsIs requestOpsIs0
    iintro ⟨H, Hs⟩
    isplitl [H]
    · iapply requestOpIs_weak p op $$ H
    · iapply requestOpsIs_weak ps ops $$ Hs
end

/-- `txnFieldsIs` gives `txnFieldsIs0`. -/
theorem txnFieldsIs_weak (r : Loc) (cs : List CmpModel) (ts es : List TxnOp) :
    txnFieldsIs (GF := GF) r cs ts es ⊢ txnFieldsIs0 r cs ts es := by
  unfold txnFieldsIs txnFieldsIs0
  iintro #⟨%csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
  ihave #Hsm' := requestOpsIs_weak sps ts $$ Hsm
  ihave #Hfm' := requestOpsIs_weak fps es $$ Hfm
  iexists csl, ssl, fsl, cps, sps, fps
  iframe #

/-- `txnRequestIs` gives `txnRequestIs0`. -/
theorem txnRequestIs_weak (rt : Loc) (t : TxnModel) :
    txnRequestIs (GF := GF) rt t ⊢ txnRequestIs0 rt t := by
  unfold txnRequestIs txnRequestIs0
  iintro #⟨%Hrn, #H⟩
  isplitr; · ipureintro; exact Hrn
  iapply txnFieldsIs_weak $$ H

/-- The forms with the unknown fields give the plain ones (the definitions they unfold to). -/
theorem putRequestIsU_base (p : Loc) (o : OpFull) : putRequestIsU (GF := GF) p o ⊢ putRequestIs p o := by
  unfold putRequestIsU; iintro ⟨H, -⟩; iexact H

theorem deleteRangeRequestIsU_base (d : Loc) (o : OpFull) :
    deleteRangeRequestIsU (GF := GF) d o ⊢ deleteRangeRequestIs d o := by
  unfold deleteRangeRequestIsU; iintro ⟨H, -⟩; iexact H

theorem txnRequestIsU_base (rt : Loc) (t : TxnModel) : txnRequestIsU (GF := GF) rt t ⊢ txnRequestIs rt t := by
  unfold txnRequestIsU; iintro ⟨H, -⟩; iexact H

/-- `txnRequestIsU` gives `txnRequestIs0U` (the wire fact dropped; kvscw P5). -/
theorem txnRequestIsU_weak (rt : Loc) (t : TxnModel) : txnRequestIsU (GF := GF) rt t ⊢ txnRequestIs0U rt t := by
  unfold txnRequestIsU txnRequestIs0U
  iintro #⟨#H, #Hu⟩
  isplitr
  · iapply txnRequestIs_weak $$ H
  · iexact Hu

end lemmas

end txn
end EtcdGrove
end Perennial

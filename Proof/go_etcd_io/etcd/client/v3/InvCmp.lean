/-
The vocabulary of `clientv3`'s comparisons (`client/v3/compare.go`), as a transaction's `If`
takes them: the model `CmpModel` of a `Cmp`, the predicate `cmpAt` relating a `Cmp` value to it,
and the models of the builders (`Value`, `Version`, `CreateRevision`, `ModRevision`,
`LeaseValue`, `Compare`, `Cmp.WithRange`, `Cmp.WithPrefix`). Lean-first (no Rocq counterpart).
What a comparison *means* (`cmpHolds`, etcd's rule) is in `InvEtcdTxn.lean`.

**`Cmp` models.** A `Cmp` is a pointer to a `pb.Compare`; `cmpAt c m` says that its fields hold,
for good (read-only), `m`'s key, range end, target, result (the comparison operator) and operand
(`TargetUnion`, a oneof: a `*pb.Compare_Value`, `_Version`, `_CreateRevision`, `_ModRevision` or
`_Lease` wrapper matching the target, or nil, which etcd reads as the empty value or `0`). The
fields are stated one by one (as `kvValAt` does for `mvccpb.KeyValue`), not as a struct
points-to: the message's opaque protobuf state is never read.

**`proto.Clone`.** `Compare(cmp, ...)` and `Cmp.WithRange`/`WithPrefix` clone the comparison
(`cmp.Clone()`, `cloneCompare`, protobuf's `proto.Clone`, which Goose does not translate) before
writing the clone: `compareOwn p m` is a clone's fields, owned. `proto.Clone`'s specification
(of a `*pb.Compare`) is the trust boundary (`Proof/google_golang_org/protobuf/proto/Clone.lean`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvOp
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompare

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## The model -/

/-- `pb.Compare_CompareTarget`: what a comparison reads of a key. -/
inductive CmpTarget where
  | version | create | mod | value | lease
  deriving DecidableEq

/-- `pb.Compare_CompareTarget`'s values (`VERSION = 0`, ..., `LEASE = 4`). -/
def CmpTarget.code : CmpTarget → w32
  | .version => W32 0 | .create => W32 1 | .mod => W32 2 | .value => W32 3 | .lease => W32 4

/-- `pb.Compare_CompareResult`: the comparison operator. -/
inductive CmpOp where
  | eq | gt | lt | neq
  deriving DecidableEq

/-- `pb.Compare_CompareResult`'s values (`EQUAL = 0`, `GREATER = 1`, `LESS = 2`,
`NOT_EQUAL = 3`). -/
def CmpOp.code : CmpOp → w32
  | .eq => W32 0 | .gt => W32 1 | .lt => W32 2 | .neq => W32 3

/-- `Compare(cmp, result, v)`'s `result` string: `"="`, `"!="`, `">"`, `"<"` (anything else
panics). -/
def cmpOpOf (result : GoString) : Option CmpOp :=
  if result = go!"=" then some .eq
  else if result = go!"!=" then some .neq
  else if result = go!">" then some .gt
  else if result = go!"<" then some .lt
  else none

/-- A comparison (`clientv3.Cmp`, a `pb.Compare`): the key, the range end (empty: the key alone;
`[0]`: every key from `key` on; otherwise `[key, rangeEnd)`), the target, the operator, and the
operand: `num` for a version, revision or lease comparison, `val` for a value comparison. -/
structure CmpModel where
  key : GoString
  rangeEnd : GoString
  target : CmpTarget
  op : CmpOp
  num : w64
  val : GoString

/-- `Value(key)`, `Version(key)`, `CreateRevision(key)`, `ModRevision(key)`, `LeaseValue(key)`:
`&pb.Compare{Key: []byte(key), Target: target}` (operator `EQUAL`, no operand). -/
def cmpKeyM (t : CmpTarget) (key : GoString) : CmpModel :=
  { key := key, rangeEnd := [], target := t, op := .eq, num := W64 0, val := [] }

/-- `Compare`'s operand `v` (an `any`). -/
inductive CmpArg where
  | num (n : w64)
  | str (s : GoString)

/-- `Compare(cmp, result, v)`: the comparison `cmp` with operator `op` and operand `v`. -/
def compareM (m : CmpModel) (op : CmpOp) : CmpArg → CmpModel
  | .num n => { m with op := op, num := n, val := [] }
  | .str s => { m with op := op, num := W64 0, val := s }

/-- `cmp.WithRange(end)` -/
def cmpWithRangeM (endKey : GoString) (m : CmpModel) : CmpModel := { m with rangeEnd := endKey }

/-- `cmp.WithPrefix()`: the keys with prefix `key` (`getPrefix(key)`: every key from `"\x00"`...
for an empty key, `[0]`). -/
def cmpWithPrefixM (m : CmpModel) : CmpModel := { m with rangeEnd := prefixRangeEnd m.key }

/-! ## A comparison's model read off its content (heap-free; moved down from `TxnReqCodec.lean`) -/

section content
open EtcdPb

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

end content

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `Compare(cmp, result, v)`'s operand: for a value comparison a `string`; for a lease
comparison an `int64`, an `int` or a `LeaseID` (`mustInt64orLeaseID`); for the others an `int64`
or an `int` (`mustInt64`). Anything else panics. -/
def cmpArgOf (t : CmpTarget) (v : GoInterface) (x : CmpArg) : Prop :=
  match t with
  | .value => ∃ s : GoString, v = interface.mkOk go.string #s ∧ x = .str s
  | .lease => ∃ n : w64, (v = interface.mkOk go.int64 #n ∨ v = interface.mkOk go.int #n ∨
      v = interface.mkOk go_etcd_io.etcd.client.v3.LeaseID.ty #n) ∧ x = .num n
  | _ => ∃ n : w64, (v = interface.mkOk go.int64 #n ∨ v = interface.mkOk go.int #n) ∧ x = .num n

/-- The comparison's operand `u` (`TargetUnion`, read-only): nil (etcd reads the empty value or
`0`), or the wrapper of the target's type holding `m`'s operand. The operand the target does not
read is pinned (`num = 0` for a value comparison, `val = []` for the others: N1b-4's axiom review,
`notes/axiom-review/n1b4-marshalirr.md`): the wire has no bits for it, so without the pin one heap
held two models, and `proto.MarshalIRR`'s exact decoding was `False`. -/
def compareUnionAt (u : GoInterface) (m : CmpModel) : IProp GF :=
  match m.target with
  | .value => iprop(⌜m.num = W64 0⌝ ∗ (⌜u = interface.nil ∧ m.val = []⌝ ∨
      ∃ (w : Loc) (vsl : GoSlice),
        ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Value.ty) #w⌝ ∗
        structFieldRef etcdserverpb.Compare_Value go!"Value" w ↦□ vsl ∗ vsl ↦*□ m.val))
  | .version => iprop(⌜m.val = []⌝ ∗ (⌜u = interface.nil ∧ m.num = W64 0⌝ ∨
      ∃ w : Loc, ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Version.ty) #w⌝ ∗
        structFieldRef etcdserverpb.Compare_Version go!"Version" w ↦□ m.num))
  | .create => iprop(⌜m.val = []⌝ ∗ (⌜u = interface.nil ∧ m.num = W64 0⌝ ∨
      ∃ w : Loc,
        ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_CreateRevision.ty) #w⌝ ∗
        structFieldRef etcdserverpb.Compare_CreateRevision go!"CreateRevision" w ↦□ m.num))
  | .mod => iprop(⌜m.val = []⌝ ∗ (⌜u = interface.nil ∧ m.num = W64 0⌝ ∨
      ∃ w : Loc,
        ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_ModRevision.ty) #w⌝ ∗
        structFieldRef etcdserverpb.Compare_ModRevision go!"ModRevision" w ↦□ m.num))
  | .lease => iprop(⌜m.val = []⌝ ∗ (⌜u = interface.nil ∧ m.num = W64 0⌝ ∨
      ∃ w : Loc, ⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.Compare_Lease.ty) #w⌝ ∗
        structFieldRef etcdserverpb.Compare_Lease go!"Lease" w ↦□ m.num))

/-- **The operand a comparison's target does not read is zero** (`compareUnionAt`'s pin). -/
def CmpModel.wireNorm (m : CmpModel) : Prop :=
  match m.target with
  | .value => m.num = W64 0
  | .version => m.val = []
  | .create => m.val = []
  | .mod => m.val = []
  | .lease => m.val = []

instance compareUnionAt_persistent (u : GoInterface) (m : CmpModel) :
    Persistent (compareUnionAt (GF := GF) u m) := by
  unfold compareUnionAt; split <;> infer_instance

theorem compareUnionAt_wireNorm (u : GoInterface) (m : CmpModel) :
    compareUnionAt (GF := GF) u m ⊢ ⌜m.wireNorm⌝ := by
  unfold compareUnionAt CmpModel.wireNorm
  rcases m with ⟨key, re, target, op, num, val⟩
  cases target <;> iintro ⟨%h, -⟩ <;> ipureintro <;> exact h

/-- The `*pb.Compare` `p` holds `m`, for good (its fields read-only; the byte slices and the
operand's wrapper too). -/
def compareAt (p : Loc) (m : CmpModel) : IProp GF :=
  iprop(∃ (ksl esl : GoSlice) (u : GoInterface),
    structFieldRef etcdserverpb.Compare go!"Result" p ↦□ m.op.code ∗
    structFieldRef etcdserverpb.Compare go!"Target" p ↦□ m.target.code ∗
    structFieldRef etcdserverpb.Compare go!"Key" p ↦□ ksl ∗ ksl ↦*□ m.key ∗
    structFieldRef etcdserverpb.Compare go!"RangeEnd" p ↦□ esl ∗ esl ↦*□ m.rangeEnd ∗
    structFieldRef etcdserverpb.Compare go!"TargetUnion" p ↦□ u ∗ compareUnionAt u m)

instance compareAt_persistent (p : Loc) (m : CmpModel) : Persistent (compareAt (GF := GF) p m) := by
  unfold compareAt; infer_instance

/-- A clone of a comparison holding `m` (`proto.Clone`'s result): the fields it writes
(`Result`, `TargetUnion`, `RangeEnd`) owned, the others and the contents read-only. -/
def compareOwn (p : Loc) (m : CmpModel) : IProp GF :=
  iprop(∃ (ksl esl : GoSlice) (u : GoInterface),
    structFieldRef etcdserverpb.Compare go!"Result" p ↦ m.op.code ∗
    structFieldRef etcdserverpb.Compare go!"Target" p ↦□ m.target.code ∗
    structFieldRef etcdserverpb.Compare go!"Key" p ↦□ ksl ∗ ksl ↦*□ m.key ∗
    structFieldRef etcdserverpb.Compare go!"RangeEnd" p ↦ esl ∗ esl ↦*□ m.rangeEnd ∗
    structFieldRef etcdserverpb.Compare go!"TargetUnion" p ↦ u ∗ compareUnionAt u m)

/-! ### Frozen comparisons (freeze at birth, #81 S6's producer side, 2026-12-05) -/

open EtcdPb in
open EtcdPb Iris.ProofMode in
/-- A frozen oneof whose member is its target's holds `compareUnionAt` of the operands read off it. -/
theorem cmpTUAt_compareUnionAt (iv : GoInterface) (T : CmpTarget) (tu : Option CmpTU)
    (key re : GoString) (op : CmpOp) (h : cmpTUFits T tu) :
    cmpTUAt (GF := GF) iv DFrac.discard DFrac.discard tu ⊢
      compareUnionAt iv ⟨key, re, T, op, cmpTUNum tu, cmpTUVal tu⟩ := by
  rcases tu with _ | (v | v | v | bs | v) <;> cases T <;> (try simp only [cmpTUFits] at h) <;>
    unfold cmpTUAt compareUnionAt <;> dsimp only [cmpTUNum, cmpTUVal]
  all_goals first
    | (iintro %Hiv
       isplitl []
       · ipureintro; rfl
       ileft; ipureintro; exact ⟨Hiv, rfl⟩)
    | (iintro ⟨%p, %Hiv, #Hf⟩
       isplitl []
       · ipureintro; rfl
       iright; iexists p; iframe Hf; ipureintro; exact Hiv.1)
    | (iintro ⟨%p, %s, %Hiv, #Hf, #Hs⟩
       isplitl []
       · ipureintro; rfl
       iright; iexists p, s; iframe Hf Hs; ipureintro; exact Hiv.1)

open EtcdPb Iris.ProofMode in
/-- **A frozen comparison holds its old view** (`cmpOkM`: its codes in the enumerations, its oneof's member
its target's). -/
theorem cmpRoC_compareAt (q : Loc) (x : CmpC) (h : cmpOkM x) :
    cmpRoC (GF := GF) q x ⊢ ⌜q ≠ null⌝ ∗ compareAt q (cmpToM x) := by
  obtain ⟨ht, hr, hf⟩ := h
  unfold cmpRoC cmpCells cmpFields compareAt
  dsimp only [cmpToM]
  rw [hr, ht]
  iintro ⟨%hq, ⟨%s3, %s4, %iv, ⟨#HR, #HT, #HK, #HE, #HU⟩, #Hk, #He, #Htu⟩, -, -⟩
  isplitl []
  · ipureintro; exact hq
  iexists s3, s4, iv
  iframe HR HT HK Hk HE He HU
  iapply cmpTUAt_compareUnionAt iv (cmpTargetOfCode x.target) x.targetUnion x.key x.rangeEnd
    (cmpOpOfCode x.result) hf
  iexact Htu

open EtcdPb in
/-- **The `*pb.Compare` `p` holds `m`, frozen as protobuf's message** (`cmpRoC`, read-only for good, with
protobuf's runtime state), with no unknown fields and the content facts of the old view (`cmpOkM`). Every
comparison the client builds is one (the constructors' literals, frozen; `Compare`'s and `WithRange`'s/
`WithPrefix`'s clones, written then frozen): `notes/specs-only/ledger.md`, "Txn requests frozen at birth". -/
def compareFrozenAt (p : Loc) (m : CmpModel) : IProp GF :=
  iprop(∃ c : CmpC, cmpRoC p c ∗ ⌜cmpToM c = m ∧ cmpOkM c ∧ c.uf = []⌝)

instance compareFrozenAt_persistent (p : Loc) (m : CmpModel) :
    Persistent (compareFrozenAt (GF := GF) p m) := by
  unfold compareFrozenAt; infer_instance

open EtcdPb in
/-- **A clone of a comparison holding `m`, owned** (`proto.Clone`'s result at `pbCmpC`: `cmpOwnC`), with no
unknown fields and the content facts of the old view. -/
def compareOwnFresh (p : Loc) (m : CmpModel) : IProp GF :=
  iprop(∃ c : CmpC, cmpOwnC p c ∗ ⌜cmpToM c = m ∧ cmpOkM c ∧ c.uf = []⌝)

open EtcdPb Iris.ProofMode in
/-- **A frozen comparison holds its old view.** -/
theorem compareFrozenAt_compareAt (p : Loc) (m : CmpModel) :
    compareFrozenAt (GF := GF) p m ⊢ ⌜p ≠ null⌝ ∗ compareAt p m := by
  unfold compareFrozenAt
  iintro ⟨%c, #H, %hc⟩
  obtain ⟨rfl, hok, -⟩ := hc
  iapply cmpRoC_compareAt p c hok
  iexact H

/-- The `Cmp` value `c` is a comparison modelled by `m` (its `*pb.Compare` is not nil), frozen
(`compareFrozenAt`; until 2026-12-05 the plain read-only cells, `compareAt`). -/
def cmpAt (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel) : IProp GF :=
  iprop(⌜c.c' ≠ null⌝ ∗ compareFrozenAt c.c' m)

instance cmpAt_persistent (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel) :
    Persistent (cmpAt (GF := GF) c m) := by
  unfold cmpAt; infer_instance

open Iris.ProofMode in
/-- **A `Cmp`'s old view** (the read-only cells). -/
theorem cmpAt_compareAt (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel) :
    cmpAt (GF := GF) c m ⊢ ⌜c.c' ≠ null⌝ ∗ compareAt c.c' m := by
  unfold cmpAt
  iintro ⟨%hn, #H⟩
  ihave ⟨-, #H'⟩ := compareFrozenAt_compareAt c.c' m $$ H
  isplitl []
  · ipureintro; exact hn
  iexact H'

/-- The `[]Cmp` slice `sl` (read-only) holds comparisons modelled by `ms`, in order. -/
def cmpsAt (sl : GoSlice) (ms : List CmpModel) : IProp GF :=
  iprop(∃ cs : List go_etcd_io.etcd.client.v3.Cmp, sl ↦*□ cs ∗ ⌜cs.length = ms.length⌝ ∗
    □ ∀ (i : Nat) (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel), ⌜cs[i]? = some c⌝ -∗
      ⌜ms[i]? = some m⌝ -∗ cmpAt c m)

instance cmpsAt_persistent (sl : GoSlice) (ms : List CmpModel) :
    Persistent (cmpsAt (GF := GF) sl ms) := by
  unfold cmpsAt; infer_instance

open Iris.ProofMode in
/-- No comparisons: the nil slice. -/
theorem cmpsAt_nil : ⊢ cmpsAt (GF := GF) slice.nil [] := by
  unfold cmpsAt
  iexists ([] : List go_etcd_io.etcd.client.v3.Cmp)
  isplitl
  · iapply ownSlice_nil
  isplitl
  · ipureintro; rfl
  imodintro
  iintro %i %c %m %Hc %Hm
  simp at Hc

/-- The `[]Op` slice `sl` (read-only) holds operations modelled by `os`, in order. -/
def opsAt (sl : GoSlice) (os : List OpFull) : IProp GF :=
  iprop(∃ vs : List go_etcd_io.etcd.client.v3.Op, sl ↦*□ vs ∗ ⌜vs.length = os.length⌝ ∗
    □ ∀ (i : Nat) (v : go_etcd_io.etcd.client.v3.Op) (o : OpFull), ⌜vs[i]? = some v⌝ -∗
      ⌜os[i]? = some o⌝ -∗ opFullAt v o)

instance opsAt_persistent (sl : GoSlice) (os : List OpFull) :
    Persistent (opsAt (GF := GF) sl os) := by
  unfold opsAt; infer_instance

end defs

end EtcdGrove
end Perennial

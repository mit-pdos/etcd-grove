/-
**`mvccpb.KeyValue`'s objects** (#37 S4.1, 2026-12-03): what `PutResponse`'s model
(`etcdserverpb/PbPutResponse.lean`) holds of its `PrevKv` field, as `ResponseHeader`'s
(`etcdserverpb/PbRespHeader.lean`), with two `bytes` fields (as `PutRequest`'s).

- `kvCells l c`: the six visible fields and the key's and value's bytes frozen at `c`'s: the carrier of
  `pbMsg`'s size-cache flag (`PbLevelCells`).
- `kvRoC l c`: a frozen `*KeyValue` holding exactly `c`; `kvRoC_agree`: two frozen views agree.
- `kvFresh l c`: its size cache fresh for good (`pbFresh`).
- `kvDecSt l c`: owned whole while decoded or merged into; `kvDecSt_freeze` freezes it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValueWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeader
public import GeneratedProof.go_etcd_io.etcd.api.v3.mvccpb

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType mvccpb.KeyValue :=
  ⟨mvccpb.KeyValue.ty⟩

theorem pbSchemaOf_keyValue [GooseExts] [GoGlobalContext] :
    pbSchemaOf mvccpb.KeyValue.ty = [] := by
  unfold pbSchemaOf mvccpb.KeyValue.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*KeyValue`'s six visible fields at `dq`**, the key and value slices `ks`, `vs`. -/
def kvFields (l : Loc) (dq : DFrac) (ks vs : GoSlice) (c : KvC) : IProp GF :=
  iprop(l.[mvccpb.KeyValue, go!"Key"] ↦{dq} ks ∗
    l.[mvccpb.KeyValue, go!"CreateRevision"] ↦{dq} c.createRevision ∗
    l.[mvccpb.KeyValue, go!"ModRevision"] ↦{dq} c.modRevision ∗
    l.[mvccpb.KeyValue, go!"Version"] ↦{dq} c.version ∗
    l.[mvccpb.KeyValue, go!"Value"] ↦{dq} vs ∗
    l.[mvccpb.KeyValue, go!"Lease"] ↦{dq} c.lease)

/-- The visible fields frozen at `c`'s: the carrier of the size cache's flag. -/
def kvCells (l : Loc) (c : KvC) : IProp GF :=
  iprop(∃ ks vs : GoSlice, kvFields l DFrac.discard ks vs c ∗ ks ↦*□ c.key ∗ vs ↦*□ c.value)

instance kvCells_persistent (l : Loc) (c : KvC) : Persistent (kvCells (GF := GF) l c) := by
  unfold kvCells kvFields; infer_instance

instance kvCells_timeless (l : Loc) (c : KvC) : Timeless (kvCells (GF := GF) l c) := by
  unfold kvCells kvFields; infer_instance

open Iris.ProofMode in
theorem kvCells_agree (l : Loc) (c1 c2 : KvC) :
    kvCells (GF := GF) l c1 ⊢ kvCells l c2 -∗
      ⌜c1.key = c2.key ∧ c1.createRevision = c2.createRevision ∧ c1.modRevision = c2.modRevision ∧
        c1.version = c2.version ∧ c1.value = c2.value ∧ c1.lease = c2.lease⌝ := by
  unfold kvCells kvFields
  iintro ⟨%ks, %vs, ⟨H1, H2, H3, H4, H5, H6⟩, Hk, Hv⟩ ⟨%ks', %vs', ⟨H1', H2', H3', H4', H5', H6'⟩, Hk', Hv'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ H5 H5'
  ihave %h6 := typedPointsto_agree_wand _ _ _ _ _ $$ H6 H6'
  subst h1 h5
  ihave %e1 := ownSlice_agree _ _ _ _ _ $$ Hk Hk'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ Hv Hv'
  ipureintro; exact ⟨e1, h2, h3, h4, e2, h6⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_keyValue [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF mvccpb.KeyValue where
  cells l uf n := iprop(∃ c : KvC, kvCells l c ∗ ⌜c.uf = uf ∧ kvSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := kvCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Ha
    unfold kvSize
    rw [a1, a2, a3, a4, a5, a6, h1.1, h2.1]

theorem pbCells_keyValue [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) mvccpb.KeyValue l uf n =
      iprop(∃ c : KvC, kvCells l c ∗ ⌜c.uf = uf ∧ kvSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The store of a `KeyValue`** (`Store.lean`): each `bytes` field `nil` if empty. -/
def kvTree (k : KvC) : VTree :=
  .strct mvccpb.KeyValue.ty
    [(go!"Key", go.GoType.SliceType go.byte), (go!"CreateRevision", go.int64),
     (go!"ModRevision", go.int64), (go!"Version", go.int64),
     (go!"Value", go.GoType.SliceType go.byte), (go!"Lease", go.int64)]
    [bytesTree go.byte k.key, .leaf #k.createRevision, .leaf #k.modRevision, .leaf #k.version,
     bytesTree go.byte k.value, .leaf #k.lease]

/-- An optional `KeyValue` field's store: a pointer to the sub-message's store, or nil. -/
def optKvTree : Option KvC → VTree
  | none => .leaf #(null : Loc)
  | some k => .ptr mvccpb.KeyValue.ty (kvTree k)

/-- **A frozen `*KeyValue` holding exactly `c`.** -/
def kvRoC (l : Loc) (c : KvC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ kvCells l c ∗ pbMsg mvccpb.KeyValue l c.uf ∗
    ⌜ufWire kvSchema c.uf⌝)

instance kvRoC_persistent (l : Loc) (c : KvC) : Persistent (kvRoC (GF := GF) l c) := by
  unfold kvRoC; infer_instance

/-- **Its size cache is fresh, for good.** -/
def kvFresh (l : Loc) (c : KvC) : IProp GF :=
  pbFresh mvccpb.KeyValue l c.uf (kvSize c)

instance kvFresh_persistent (l : Loc) (c : KvC) : Persistent (kvFresh (GF := GF) l c) := by
  unfold kvFresh; infer_instance

open Iris.ProofMode in
theorem kvRoC_cells (l : Loc) (c : KvC) :
    kvRoC (GF := GF) l c ⊢ pbCells mvccpb.KeyValue l c.uf (kvSize c) := by
  rw [pbCells_keyValue]
  unfold kvRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **Two frozen views of one `KeyValue` hold the same content.** -/
theorem kvRoC_agree (l : Loc) (c1 c2 : KvC) :
    kvRoC (GF := GF) l c1 ⊢ kvRoC l c2 -∗ ⌜c1 = c2⌝ := by
  unfold kvRoC pbMsg
  iintro ⟨-, H1, ⟨-, ⟨%us, HU, HUs⟩, -⟩, -⟩ ⟨-, H2, ⟨-, ⟨%us', HU', HUs'⟩, -⟩, -⟩
  ihave %Ha := kvCells_agree l c1 c2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Ha
  rcases c1 with ⟨_, _, _, _, _, _, _⟩
  rcases c2 with ⟨_, _, _, _, _, _, _⟩
  simp_all

/-- **A `*KeyValue` at `l` holding `c` while it is decoded or merged into**, owned whole, its
key with its capacity (the decoder's own copy: a receiver may append to it), its unknown fields' slice nil if they
are empty (the decoder resets the message first and appends only a record its schema does not know). -/
def kvDecSt (l : Loc) (c : KvC) : IProp GF :=
  iprop(∃ v : mvccpb.KeyValue,
    l ↦ v ∗ v.Key' ↦* c.key ∗ v.Value' ↦* c.value ∗
    ⌜v.CreateRevision' = c.createRevision ∧ v.ModRevision' = c.modRevision ∧ v.Version' = c.version ∧
      v.Lease' = c.lease ∧ (c.uf = [] → v.unknownFields' = slice.nil)⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1) ∗
    ownSliceCap w8 v.Key' (DFrac.own 1))

open Iris.ProofMode in
/-- **A decoded `KeyValue`, frozen** (its unknown fields valid). -/
theorem kvDecSt_freeze (l : Loc) (c : KvC) (hu : ufWire kvSchema c.uf) (E : CoPset) :
    kvDecSt (GF := GF) l c ⊢ |={E}=> kvRoC l c := by
  unfold kvDecSt kvRoC kvCells kvFields
  iintro ⟨%v, Hl, Hk, Hv, %Hvs, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, a2, a3, a4, vs, a6, us, sc⟩
  obtain ⟨h2, h3, h4, h6, -⟩ := Hvs
  simp only at h2 h3 h4 h6 ⊢
  subst h2 h3 h4 h6
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CreateRevision with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ModRevision with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Version with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Value with #H5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Lease with #H6
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod pbMsg_alloc mvccpb.KeyValue l st sc us c.uf E
    (by show ufWire (pbSchemaOf mvccpb.KeyValue.ty) c.uf
        rw [pbSchemaOf_keyValue]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ks, vs
    isplitr
    · isplitr; · iexact H1
      isplitr; · iexact H2
      isplitr; · iexact H3
      isplitr; · iexact H4
      isplitr; · iexact H5
      iexact H6
    isplitr; · iexact Hk
    iexact Hv
  isplitr
  · iexact Hpb
  ipureintro; exact hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial

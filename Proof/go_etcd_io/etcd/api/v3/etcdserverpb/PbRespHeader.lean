/-
**`etcdserverpb.ResponseHeader`'s objects** (#37 S4.1, 2026-12-03): what `PutResponse`'s model
(`PbPutResponse.lean`) holds of its `Header` field, as `PutRequest`'s (`PbPutRequest.lean`), for a
message that is only ever a sub-message here (no `PbTypeC` of its own: S4.2 adds one if a gRPC method
returns it alone).

- `hdrCells l c`: the five visible fields frozen at `c`'s: the carrier of `pbMsg`'s size-cache flag
  (`PbLevelCells`).
- `hdrRoC l c`: a frozen `*ResponseHeader` holding exactly `c` (cells, `pbMsg`, the unknown fields valid at
  `respHeaderSchema`); `hdrRoC_agree`: two frozen views of one object hold the same content (what the
  parent's carrier needs, `PbPutResponse.lean`).
- `hdrFresh l c`: its size cache fresh for good (`pbFresh`).
- `hdrDecSt l c`: owned whole while decoded or merged into; `hdrDecSt_freeze` freezes it (allocating
  `pbMsg`'s invariant: an update).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.ResponseHeader :=
  ⟨etcdserverpb.ResponseHeader.ty⟩

/-- `ufWire` at any schema implies it at the empty one (every record routed). -/
theorem ufWire_nilSchema {s : FieldSchema} {uf : List w8} (h : ufWire s uf) : ufWire [] uf := by
  induction h with
  | nil => exact .nil
  | cons num wt tag v rest ht hv _ _ ih =>
    exact .cons num wt tag v rest ht hv (fun p hp => by simp at hp) ih

theorem pbSchemaOf_respHeader [GooseExts] [GoGlobalContext] :
    pbSchemaOf etcdserverpb.ResponseHeader.ty = [] := by
  unfold pbSchemaOf etcdserverpb.ResponseHeader.ty go_etcd_io.raft.v3.raftpb.Entry.ty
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

/-- **A `*ResponseHeader`'s five visible fields at `dq`.** -/
def hdrFields (l : Loc) (dq : DFrac) (c : HdrC) : IProp GF :=
  iprop(l.[etcdserverpb.ResponseHeader, go!"ClusterId"] ↦{dq} c.clusterId ∗
    l.[etcdserverpb.ResponseHeader, go!"MemberId"] ↦{dq} c.memberId ∗
    l.[etcdserverpb.ResponseHeader, go!"Revision"] ↦{dq} c.revision ∗
    l.[etcdserverpb.ResponseHeader, go!"RaftTerm"] ↦{dq} c.raftTerm ∗
    l.[etcdserverpb.ResponseHeader, go!"LeaderId"] ↦{dq} c.leaderId)

/-- The visible fields frozen at `c`'s: the carrier of the size cache's flag. -/
def hdrCells (l : Loc) (c : HdrC) : IProp GF := hdrFields l DFrac.discard c

instance hdrCells_persistent (l : Loc) (c : HdrC) : Persistent (hdrCells (GF := GF) l c) := by
  unfold hdrCells hdrFields; infer_instance

instance hdrCells_timeless (l : Loc) (c : HdrC) : Timeless (hdrCells (GF := GF) l c) := by
  unfold hdrCells hdrFields; infer_instance

open Iris.ProofMode in
theorem hdrCells_agree (l : Loc) (c1 c2 : HdrC) :
    hdrCells (GF := GF) l c1 ⊢ hdrCells l c2 -∗
      ⌜c1.clusterId = c2.clusterId ∧ c1.memberId = c2.memberId ∧ c1.revision = c2.revision ∧
        c1.raftTerm = c2.raftTerm ∧ c1.leaderId = c2.leaderId⌝ := by
  unfold hdrCells hdrFields
  iintro ⟨H1, H2, H3, H4, H5⟩ ⟨H1', H2', H3', H4', H5'⟩
  ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H1'
  ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ H2 H2'
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 H3'
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ H4 H4'
  ihave %h5 := typedPointsto_agree_wand _ _ _ _ _ $$ H5 H5'
  ipureintro; exact ⟨h1, h2, h3, h4, h5⟩

end defs

open Iris.ProofMode in
instance pbLevelCells_respHeader [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.ResponseHeader where
  cells l uf n := iprop(∃ c : HdrC, hdrCells l c ∗ ⌜c.uf = uf ∧ hdrSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    iintro ⟨%c1, H1, %h1⟩ ⟨%c2, H2, %h2⟩
    ihave %Ha := hdrCells_agree l c1 c2 $$ H1 H2
    ipureintro
    rw [← h1.2, ← h2.2]
    obtain ⟨a1, a2, a3, a4, a5⟩ := Ha
    unfold hdrSize
    rw [a1, a2, a3, a4, a5, h1.1, h2.1]

theorem pbCells_respHeader [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.ResponseHeader l uf n =
      iprop(∃ c : HdrC, hdrCells l c ∗ ⌜c.uf = uf ∧ hdrSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The store of a `ResponseHeader`** (`Store.lean`; a sub-message's, inside its parent's `tree`). -/
def hdrTree (h : HdrC) : VTree :=
  .strct etcdserverpb.ResponseHeader.ty
    [(go!"ClusterId", go.uint64), (go!"MemberId", go.uint64), (go!"Revision", go.int64),
     (go!"RaftTerm", go.uint64), (go!"LeaderId", go.uint64)]
    [.leaf #h.clusterId, .leaf #h.memberId, .leaf #h.revision, .leaf #h.raftTerm, .leaf #h.leaderId]

/-- An optional `ResponseHeader` field's store: a pointer to the sub-message's store, or nil. -/
def optHdrTree : Option HdrC → VTree
  | none => .leaf #(null : Loc)
  | some h => .ptr etcdserverpb.ResponseHeader.ty (hdrTree h)

/-- **A frozen `*ResponseHeader` holding exactly `c`.** -/
def hdrRoC (l : Loc) (c : HdrC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ hdrCells l c ∗ pbMsg etcdserverpb.ResponseHeader l c.uf ∗
    ⌜ufWire respHeaderSchema c.uf⌝)

instance hdrRoC_persistent (l : Loc) (c : HdrC) : Persistent (hdrRoC (GF := GF) l c) := by
  unfold hdrRoC; infer_instance

/-- **Its size cache is fresh, for good.** -/
def hdrFresh (l : Loc) (c : HdrC) : IProp GF :=
  pbFresh etcdserverpb.ResponseHeader l c.uf (hdrSize c)

instance hdrFresh_persistent (l : Loc) (c : HdrC) : Persistent (hdrFresh (GF := GF) l c) := by
  unfold hdrFresh; infer_instance

open Iris.ProofMode in
theorem hdrRoC_cells (l : Loc) (c : HdrC) :
    hdrRoC (GF := GF) l c ⊢ pbCells etcdserverpb.ResponseHeader l c.uf (hdrSize c) := by
  rw [pbCells_respHeader]
  unfold hdrRoC
  iintro ⟨-, #Hc, -, -⟩
  iexists c
  iframe Hc
  ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
/-- **Two frozen views of one `ResponseHeader` hold the same content.** -/
theorem hdrRoC_agree (l : Loc) (c1 c2 : HdrC) :
    hdrRoC (GF := GF) l c1 ⊢ hdrRoC l c2 -∗ ⌜c1 = c2⌝ := by
  unfold hdrRoC pbMsg
  iintro ⟨-, H1, ⟨-, ⟨%us, HU, HUs⟩, -⟩, -⟩ ⟨-, H2, ⟨-, ⟨%us', HU', HUs'⟩, -⟩, -⟩
  ihave %Ha := hdrCells_agree l c1 c2 $$ H1 H2
  ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
  subst hu
  ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
  ipureintro
  obtain ⟨a1, a2, a3, a4, a5⟩ := Ha
  rcases c1 with ⟨_, _, _, _, _, _⟩
  rcases c2 with ⟨_, _, _, _, _, _⟩
  simp_all

/-- **A `*ResponseHeader` at `l` holding `c` while it is decoded or merged into**, owned whole. -/
def hdrDecSt (l : Loc) (c : HdrC) : IProp GF :=
  iprop(∃ v : etcdserverpb.ResponseHeader,
    l ↦ v ∗
    ⌜v.ClusterId' = c.clusterId ∧ v.MemberId' = c.memberId ∧ v.Revision' = c.revision ∧
      v.RaftTerm' = c.raftTerm ∧ v.LeaderId' = c.leaderId⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **A decoded `ResponseHeader`, frozen** (its unknown fields valid). -/
theorem hdrDecSt_freeze (l : Loc) (c : HdrC) (hu : ufWire respHeaderSchema c.uf) (E : CoPset) :
    hdrDecSt (GF := GF) l c ⊢ |={E}=> hdrRoC l c := by
  unfold hdrDecSt hdrRoC hdrCells hdrFields
  iintro ⟨%v, Hl, %Hv, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, a2, a3, a4, a5, us, sc⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hv
  simp only at h1 h2 h3 h4 h5 ⊢
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClusterId with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MemberId with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Revision with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RaftTerm with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LeaderId with #H5
  imod pbMsg_alloc etcdserverpb.ResponseHeader l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.ResponseHeader.ty) c.uf
        rw [pbSchemaOf_respHeader]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · isplitr; · iexact H1
    isplitr; · iexact H2
    isplitr; · iexact H3
    isplitr; · iexact H4
    iexact H5
  isplitr
  · iexact Hpb
  ipureintro; exact hu

end defs2

end EtcdPb
end EtcdGrove
end Perennial

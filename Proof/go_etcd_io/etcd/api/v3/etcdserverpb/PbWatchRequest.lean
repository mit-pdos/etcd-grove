/-
**`etcdserverpb.WatchRequest` as a protobuf message type at its wire content** (#37 S4.3 batch G, 2026-12-04):
`RequestOp`'s objects (`PbTxnRequest.lean`, `PbTxnRequestOwn.lean`, `PbTxnRequestFresh.lean`, batch E) without the
recursion, over `PbWatchRequestWire.lean`: batch C's oneof shape with message members (the member's wrapper's
field, then the member's object).

- **The carrier** (`watchReqFz`, `watchReqCells`, `PbLevelCells`): the `RequestUnion` field `↦□`, the member's
  wrapper's field `↦□` and the member's frozen fields and unknown fields, so that two carriers at one location
  agree on the size (`watchReqUFz_agree`, by the members' distinct wrapper types).
- **Frozen** (`watchReqRoC`): the `RequestUnion` field `↦□`, the member frozen (`roC` of its type), the hidden
  fields in `pbMsg`. **The witness** (`watchReqFresh`): the level's flag and the member's witness.
- **Owned** (`watchReqOwnP`): the struct at `1`, its member frozen, its unknown fields at some fraction.
- **Decoding** (`watchReqDecSt`): the struct, the member's wrapper and the member (decoded in place) owned whole;
  frozen at the end (`watchReqDecSt_freeze`).
- **Decoded** (`watchReqDecC`, the `decC`; 2026-12-04): a create member owned whole (`watchReqUDecC`), a cancel or
  progress member frozen; `PbOwnedOk`'s first law freezes the create member (`watchReqDecC_own`), and
  `watchReqDecC_elim` gives the server the create request as `WatchCreateRequest`'s own `ownC` (`watchReqSrv`). A typed-nil wrapper or a nil member pointer (which the encoder
  writes as an empty message) is the object of no content: no decoder or `Clone` makes one.
- **The model** (`pbWatchReqM`): the content; it always marshals (its nesting is two).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequestWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCreateRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchCancelRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchProgressRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

instance [GooseExts] [GoGlobalContext] : PbGoType etcdserverpb.WatchRequest :=
  ⟨etcdserverpb.WatchRequest.ty⟩

section schemas
variable [GooseExts] [GoGlobalContext]

theorem pbSchemaOf_watchReq : pbSchemaOf etcdserverpb.WatchRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.WatchRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_watchCreateReq : pbSchemaOf etcdserverpb.WatchCreateRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.WatchCreateRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_watchCancelReq : pbSchemaOf etcdserverpb.WatchCancelRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.WatchCancelRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_watchProgressReq : pbSchemaOf etcdserverpb.WatchProgressRequest.ty = [] := by
  unfold pbSchemaOf etcdserverpb.WatchProgressRequest.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

end schemas

namespace EtcdPb

/-! ## The oneof's member types are distinct -/

section tys
variable [GooseExts] [GoGlobalContext]

abbrev watchReqTyC := go.GoType.PointerType etcdserverpb.WatchRequest_CreateRequest.ty
abbrev watchReqTyX := go.GoType.PointerType etcdserverpb.WatchRequest_CancelRequest.ty
abbrev watchReqTyP := go.GoType.PointerType etcdserverpb.WatchRequest_ProgressRequest.ty

theorem watchReqTy_CX : (watchReqTyC = watchReqTyX) = False := by
  unfold watchReqTyC watchReqTyX etcdserverpb.WatchRequest_CreateRequest.ty
    etcdserverpb.WatchRequest_CancelRequest.ty; simp
theorem watchReqTy_CP : (watchReqTyC = watchReqTyP) = False := by
  unfold watchReqTyC watchReqTyP etcdserverpb.WatchRequest_CreateRequest.ty
    etcdserverpb.WatchRequest_ProgressRequest.ty; simp
theorem watchReqTy_XC : (watchReqTyX = watchReqTyC) = False := by
  unfold watchReqTyX watchReqTyC etcdserverpb.WatchRequest_CancelRequest.ty
    etcdserverpb.WatchRequest_CreateRequest.ty; simp
theorem watchReqTy_XP : (watchReqTyX = watchReqTyP) = False := by
  unfold watchReqTyX watchReqTyP etcdserverpb.WatchRequest_CancelRequest.ty
    etcdserverpb.WatchRequest_ProgressRequest.ty; simp
theorem watchReqTy_PC : (watchReqTyP = watchReqTyC) = False := by
  unfold watchReqTyP watchReqTyC etcdserverpb.WatchRequest_ProgressRequest.ty
    etcdserverpb.WatchRequest_CreateRequest.ty; simp
theorem watchReqTy_PX : (watchReqTyP = watchReqTyX) = False := by
  unfold watchReqTyP watchReqTyX etcdserverpb.WatchRequest_ProgressRequest.ty
    etcdserverpb.WatchRequest_CancelRequest.ty; simp

end tys

macro "watchReq_ty_absurd" h:ident : tactic =>
  `(tactic| (exfalso; simp only [watchReqTy_CX, watchReqTy_CP, watchReqTy_XC, watchReqTy_XP, watchReqTy_PC,
      watchReqTy_PX] at $h:ident))

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-! ## The carrier -/

/-- **A frozen member's fields and unknown fields** (the carrier's view of the member). -/
def watchCreateReqFz (p : Loc) (r : WatchCreateReqC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ watchCreateReqCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.WatchCreateRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)
def watchCancelReqFz (p : Loc) (r : WatchCancelReqC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ watchCancelReqCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.WatchCancelRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)
def watchProgressReqFz (p : Loc) (r : WatchProgressReqC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ watchProgressReqCells p r ∗
    ∃ us : GoSlice, p.[etcdserverpb.WatchProgressRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ r.uf)

instance watchCreateReqFz_persistent (p : Loc) (r : WatchCreateReqC) :
    Persistent (watchCreateReqFz (GF := GF) p r) := by unfold watchCreateReqFz; infer_instance
instance watchCancelReqFz_persistent (p : Loc) (r : WatchCancelReqC) :
    Persistent (watchCancelReqFz (GF := GF) p r) := by unfold watchCancelReqFz; infer_instance
instance watchProgressReqFz_persistent (p : Loc) (r : WatchProgressReqC) :
    Persistent (watchProgressReqFz (GF := GF) p r) := by unfold watchProgressReqFz; infer_instance
instance watchCreateReqFz_timeless (p : Loc) (r : WatchCreateReqC) :
    Timeless (watchCreateReqFz (GF := GF) p r) := by unfold watchCreateReqFz; infer_instance
instance watchCancelReqFz_timeless (p : Loc) (r : WatchCancelReqC) :
    Timeless (watchCancelReqFz (GF := GF) p r) := by unfold watchCancelReqFz; infer_instance
instance watchProgressReqFz_timeless (p : Loc) (r : WatchProgressReqC) :
    Timeless (watchProgressReqFz (GF := GF) p r) := by unfold watchProgressReqFz; infer_instance

theorem watchCreateReqFz_agree (p : Loc) (r1 r2 : WatchCreateReqC) :
    watchCreateReqFz (GF := GF) p r1 ⊢ watchCreateReqFz p r2 -∗ ⌜watchCreateReqSize r1 = watchCreateReqSize r2⌝ := by
  unfold watchCreateReqFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := watchCreateReqCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro; exact watchCreateReqSize_congr r1 r2 h e2

theorem watchCancelReqFz_agree (p : Loc) (r1 r2 : WatchCancelReqC) :
    watchCancelReqFz (GF := GF) p r1 ⊢ watchCancelReqFz p r2 -∗ ⌜watchCancelReqSize r1 = watchCancelReqSize r2⌝ := by
  unfold watchCancelReqFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := watchCancelReqCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro; exact watchCancelReqSize_congr r1 r2 h e2

theorem watchProgressReqFz_agree (p : Loc) (r1 r2 : WatchProgressReqC) :
    watchProgressReqFz (GF := GF) p r1 ⊢ watchProgressReqFz p r2 -∗
      ⌜watchProgressReqSize r1 = watchProgressReqSize r2⌝ := by
  unfold watchProgressReqFz
  iintro ⟨-, H1, %us1, HU1, HB1⟩ ⟨-, H2, %us2, HU2, HB2⟩
  ihave %h := watchProgressReqCells_agree p r1 r2 $$ H1 H2
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HU1 HU2
  subst e
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HB1 HB2
  ipureintro; exact watchProgressReqSize_congr r1 r2 h e2

/-- **The oneof's member's carrier view**: `nil`, or a non-nil wrapper whose field holds the member. -/
def watchReqUFz (iv : GoInterface) : Option WatchReqU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.create r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyC #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦□ q ∗ watchCreateReqFz q r)
  | some (.cancel r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyX #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦□ q ∗ watchCancelReqFz q r)
  | some (.progress r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦□ q ∗ watchProgressReqFz q r)

instance watchReqUFz_persistent (iv : GoInterface) (o : Option WatchReqU) :
    Persistent (watchReqUFz (GF := GF) iv o) := by
  rcases o with _ | (r | r | r) <;> simp only [watchReqUFz] <;> infer_instance
instance watchReqUFz_timeless (iv : GoInterface) (o : Option WatchReqU) :
    Timeless (watchReqUFz (GF := GF) iv o) := by
  rcases o with _ | (r | r | r) <;> simp only [watchReqUFz] <;> infer_instance

/-- **A `WatchRequest` level's cells**: its `RequestUnion` field frozen, with its member's carrier view. -/
def watchReqCells (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(∃ iv : GoInterface, l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ watchReqUFz iv c.req)

instance watchReqCells_persistent (l : Loc) (c : WatchReqC) : Persistent (watchReqCells (GF := GF) l c) := by
  unfold watchReqCells; infer_instance
instance watchReqCells_timeless (l : Loc) (c : WatchReqC) : Timeless (watchReqCells (GF := GF) l c) := by
  unfold watchReqCells; infer_instance

/-- **Two carrier views of the oneof agree on the member's size.** -/
theorem watchReqUFz_agree (iv : GoInterface) (o1 o2 : Option WatchReqU) :
    watchReqUFz (GF := GF) iv o1 ⊢ watchReqUFz iv o2 -∗ ⌜watchReqUSize o1 = watchReqUSize o2⌝ := by
  rcases o1 with _ | (r1 | r1 | r1) <;> rcases o2 with _ | (r2 | r2 | r2)
  · simp only [watchReqUFz]; iintro _ _; ipureintro; simp
  all_goals first
    | (simp only [watchReqUFz]; iintro %h1 ⟨%w, %q, %h2, -, -⟩; exfalso; simp [h1] at h2)
    | (simp only [watchReqUFz]; iintro ⟨%w, %q, %h2, -, -⟩ %h1; exfalso; simp [h1] at h2)
    | skip
  · simp only [watchReqUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := watchCreateReqFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [watchReqUSize, a]
  · simp only [watchReqUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); watchReq_ty_absurd hT
  · simp only [watchReqUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); watchReq_ty_absurd hT
  · simp only [watchReqUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); watchReq_ty_absurd hT
  · simp only [watchReqUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := watchCancelReqFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [watchReqUSize, a]
  · simp only [watchReqUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); watchReq_ty_absurd hT
  · simp only [watchReqUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); watchReq_ty_absurd hT
  · simp only [watchReqUFz]; iintro ⟨%w1, %q1, %h1, -, -⟩ ⟨%w2, %q2, %h2, -, -⟩
    obtain ⟨hT, -⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1); watchReq_ty_absurd hT
  · simp only [watchReqUFz]
    iintro ⟨%w1, %q1, %h1, HW1, HQ1⟩ ⟨%w2, %q2, %h2, HW2, HQ2⟩
    obtain ⟨-, hw⟩ := mkOk_inj (sem := sem) (h1.1.symm.trans h2.1)
    subst hw
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW1 HW2
    subst e
    ihave %a := watchProgressReqFz_agree q1 r1 r2 $$ HQ1 HQ2
    ipureintro; simp [watchReqUSize, a]

end defs

open Iris.ProofMode in
/-- **`WatchRequest`'s carrier**: its `RequestUnion` field frozen with its member's carrier view, at a content of
size `n` with unknown fields `uf`. -/
instance pbLevelCells_watchReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] :
    PbLevelCells GF etcdserverpb.WatchRequest where
  cells l uf n := iprop(∃ c : WatchReqC, watchReqCells l c ∗ ⌜c.uf = uf ∧ watchReqSize c = n⌝)
  cells_persistent _ _ _ := by infer_instance
  cells_timeless _ _ _ := by infer_instance
  cells_agree l uf n m := by
    unfold watchReqCells
    iintro ⟨%c1, ⟨%iv1, H1, U1⟩, %h1⟩ ⟨%c2, ⟨%iv2, H2, U2⟩, %h2⟩
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ H1 H2
    subst e
    ihave %a := watchReqUFz_agree iv1 c1.req c2.req $$ U1 U2
    ipureintro
    rw [← h1.2, ← h2.2, watchReqSize, watchReqSize, a, h1.1, h2.1]

theorem pbCells_watchReq [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC}
    {GF : BundledGFunctors} [HeapGS hlc GF] [go.Semantics] (l : Loc) (uf : List w8) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.WatchRequest l uf n =
      iprop(∃ c : WatchReqC, watchReqCells l c ∗ ⌜c.uf = uf ∧ watchReqSize c = n⌝) := rfl

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode

/-! ## The frozen object -/

/-- **The oneof frozen at its member**: `nil`, or a non-nil wrapper whose field `↦□` a frozen member. -/
def watchReqURo (iv : GoInterface) : Option WatchReqU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.create r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyC #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦□ q ∗ watchCreateReqRoC q r)
  | some (.cancel r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyX #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦□ q ∗ watchCancelReqRoC q r)
  | some (.progress r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦□ q ∗ watchProgressReqRoC q r)

instance watchReqURo_persistent (iv : GoInterface) (o : Option WatchReqU) :
    Persistent (watchReqURo (GF := GF) iv o) := by
  rcases o with _ | (r | r | r) <;> simp only [watchReqURo] <;> infer_instance

/-- **A frozen `*WatchRequest` holding exactly `c`**: its `RequestUnion` field frozen at its member (frozen),
its hidden fields in `pbMsg`. -/
def watchReqRoC (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ (∃ iv : GoInterface, l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗
      watchReqURo iv c.req) ∗ pbMsg etcdserverpb.WatchRequest l c.uf ∗ ⌜ufWire watchReqSchema c.uf⌝)

instance watchReqRoC_persistent (l : Loc) (c : WatchReqC) : Persistent (watchReqRoC (GF := GF) l c) := by
  unfold watchReqRoC; infer_instance

/-- A frozen `WatchRequest`'s `RequestUnion` field at its frozen member. -/
def watchReqSubs (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(∃ iv : GoInterface, l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ watchReqURo iv c.req)

theorem watchReqRoC_eq (l : Loc) (c : WatchReqC) :
    watchReqRoC (GF := GF) l c = iprop(⌜l ≠ null⌝ ∗ watchReqSubs l c ∗ pbMsg etcdserverpb.WatchRequest l c.uf ∗
      ⌜ufWire watchReqSchema c.uf⌝) := rfl

/-! ### A frozen object's carrier view and validity -/

theorem watchCreateReqRoC_fz (q : Loc) (r : WatchCreateReqC) : watchCreateReqRoC (GF := GF) q r ⊢ watchCreateReqFz q r := by
  unfold watchCreateReqRoC watchCreateReqFz pbMsg
  iintro ⟨%h, #Hc, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  iframe Hc; iexists us; iframe HU HB
theorem watchCancelReqRoC_fz (q : Loc) (r : WatchCancelReqC) : watchCancelReqRoC (GF := GF) q r ⊢ watchCancelReqFz q r := by
  unfold watchCancelReqRoC watchCancelReqFz pbMsg
  iintro ⟨%h, #Hc, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  iframe Hc; iexists us; iframe HU HB
theorem watchProgressReqRoC_fz (q : Loc) (r : WatchProgressReqC) :
    watchProgressReqRoC (GF := GF) q r ⊢ watchProgressReqFz q r := by
  unfold watchProgressReqRoC watchProgressReqFz pbMsg
  iintro ⟨%h, #Hc, ⟨-, ⟨%us, #HU, #HB⟩, -⟩, -⟩
  isplitr; · ipureintro; exact h
  iframe Hc; iexists us; iframe HU HB

theorem watchReqURo_fz (iv : GoInterface) (o : Option WatchReqU) : watchReqURo (GF := GF) iv o ⊢ watchReqUFz iv o := by
  rcases o with _ | (r | r | r)
  · simp only [watchReqURo, watchReqUFz]; exact .rfl
  · simp only [watchReqURo, watchReqUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply watchCreateReqRoC_fz; iexact HQ
  · simp only [watchReqURo, watchReqUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply watchCancelReqRoC_fz; iexact HQ
  · simp only [watchReqURo, watchReqUFz]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    iexists w, q; iframe HW
    isplitr; · ipureintro; exact h
    iapply watchProgressReqRoC_fz; iexact HQ

/-- A frozen `WatchRequest`'s visible fields are its carrier at its size. -/
theorem watchReqRoC_cells (l : Loc) (c : WatchReqC) :
    watchReqRoC (GF := GF) l c ⊢ pbCells etcdserverpb.WatchRequest l c.uf (watchReqSize c) := by
  rw [pbCells_watchReq]
  unfold watchReqRoC
  iintro ⟨-, ⟨%iv, #HR, #HO⟩, -⟩
  iexists c
  isplitl
  · unfold watchReqCells; iexists iv; iframe HR; iapply watchReqURo_fz iv c.req; iexact HO
  ipureintro; exact ⟨rfl, rfl⟩

theorem watchReqURo_valid (iv : GoInterface) (o : Option WatchReqU) : watchReqURo (GF := GF) iv o ⊢ ⌜watchReqUUfOk o⌝ := by
  rcases o with _ | (r | r | r)
  · iintro -; ipureintro; exact watchReqUUfOk_none
  · simp only [watchReqURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    iunfold watchCreateReqRoC at HQ
    icases HQ with ⟨-, -, -, %Hu⟩
    ipureintro; exact (watchReqUUfOk_create r).2 Hu
  · simp only [watchReqURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    iunfold watchCancelReqRoC at HQ
    icases HQ with ⟨-, -, -, %Hu⟩
    ipureintro; exact (watchReqUUfOk_cancel r).2 Hu
  · simp only [watchReqURo]
    iintro ⟨%w, %q, -, -, HQ⟩
    iunfold watchProgressReqRoC at HQ
    icases HQ with ⟨-, -, -, %Hu⟩
    ipureintro; exact (watchReqUUfOk_progress r).2 Hu

theorem watchReqRoC_valid (l : Loc) (c : WatchReqC) : watchReqRoC (GF := GF) l c ⊢ ⌜watchReqUfOk c⌝ := by
  unfold watchReqRoC
  iintro ⟨-, ⟨%iv, -, HO⟩, -, %Hu⟩
  ihave %Ho := watchReqURo_valid iv c.req $$ HO
  ipureintro; exact (watchReqUfOk_iff c).2 ⟨Hu, Ho⟩

/-! ## The witness -/

/-- **The member's witness**, through its wrapper's field. -/
def watchReqUFresh (iv : GoInterface) : Option WatchReqU → IProp GF
  | none => iprop(True)
  | some (.create r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyC #w⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦□ q ∗ watchCreateReqFresh q r)
  | some (.cancel r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyX #w⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦□ q ∗ watchCancelReqFresh q r)
  | some (.progress r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyP #w⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦□ q ∗ watchProgressReqFresh q r)

instance watchReqUFresh_persistent (iv : GoInterface) (o : Option WatchReqU) :
    Persistent (watchReqUFresh (GF := GF) iv o) := by
  rcases o with _ | (r | r | r) <;> simp only [watchReqUFresh] <;> infer_instance

/-- **A `WatchRequest`'s size caches fresh, for good**: its own flag, its member's witness. -/
def watchReqFresh (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(pbFresh etcdserverpb.WatchRequest l c.uf (watchReqSize c) ∗
      ∃ iv : GoInterface, l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ watchReqUFresh iv c.req)

instance watchReqFresh_persistent (l : Loc) (c : WatchReqC) : Persistent (watchReqFresh (GF := GF) l c) := by
  unfold watchReqFresh; infer_instance

theorem watchReqFresh_member (l : Loc) (c : WatchReqC) (iv : GoInterface) :
    (l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv : IProp GF) -∗ watchReqFresh l c -∗
      pbFresh etcdserverpb.WatchRequest l c.uf (watchReqSize c) ∗ watchReqUFresh iv c.req := by
  unfold watchReqFresh
  iintro #HR ⟨#Hpf, %iv', #HR', #HU⟩
  ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
  subst e
  iframe Hpf HU

theorem watchReqFresh_eq (l : Loc) (c : WatchReqC) :
    watchReqFresh (GF := GF) l c = iprop(pbFresh etcdserverpb.WatchRequest l c.uf (watchReqSize c) ∗
      ∃ iv : GoInterface, l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗ watchReqUFresh iv c.req) := rfl

/-- The parent's witness split: its own flag and its member's witness. -/
theorem watchReqSz_fresh_split (l : Loc) (c : WatchReqC) (iv : GoInterface) (fr : Bool) :
    (l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv : IProp GF) -∗ (if fr then watchReqFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.WatchRequest l c.uf (watchReqSize c) else True) ∗
      (if fr then watchReqUFresh iv c.req else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    iintro #HR #Hf
    ihave ⟨#A, #B⟩ := watchReqFresh_member l c iv $$ HR Hf
    iframe A B

theorem watchReqSz_get_create (iv : GoInterface) (r : WatchCreateReqC) (w q : Loc) (hiv : iv = interface.mkOk watchReqTyC #w)
    (fr : Bool) :
    (w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦□ q : IProp GF) -∗
      (if fr then watchReqUFresh iv (some (.create r)) else True) -∗ (if fr then watchCreateReqFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, watchReqUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem watchReqSz_get_cancel (iv : GoInterface) (r : WatchCancelReqC) (w q : Loc) (hiv : iv = interface.mkOk watchReqTyX #w)
    (fr : Bool) :
    (w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦□ q : IProp GF) -∗
      (if fr then watchReqUFresh iv (some (.cancel r)) else True) -∗ (if fr then watchCancelReqFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, watchReqUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

theorem watchReqSz_get_progress (iv : GoInterface) (r : WatchProgressReqC) (w q : Loc) (hiv : iv = interface.mkOk watchReqTyP #w)
    (fr : Bool) :
    (w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦□ q : IProp GF) -∗
      (if fr then watchReqUFresh iv (some (.progress r)) else True) -∗ (if fr then watchProgressReqFresh q r else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro - -; itrivial
  · simp only [↓reduceIte, watchReqUFresh]
    iintro #HW ⟨%w', %q', %h', #HW', #HF⟩
    obtain ⟨-, e⟩ := mkOk_inj (sem := sem) (hiv.symm.trans h')
    subst e
    ihave %e := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
    subst e
    iexact HF

/-! ## Owned -/

/-- **An owned `*WatchRequest` holding `c`**, its cache `sc`, its `RequestUnion` field `iv` frozen at its
(frozen) member. -/
def watchReqOwnP (l : Loc) (c : WatchReqC) (sc : w32) (iv : GoInterface) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchRequest, l ↦ v ∗
    ⌜v.RequestUnion' = iv ∧ v.sizeCache' = sc ∧ ufWire watchReqSchema c.uf⌝ ∗
    watchReqURo iv c.req ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- An owned `*WatchRequest` holding `c` (`PbOwned`'s `ownC`). -/
def watchReqOwnC (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(∃ (sc : w32) (iv : GoInterface), watchReqOwnP l c sc iv)

/-- An owned `*WatchRequest` holding `c`, fresh (`PbOwned`'s `ownCFresh`). -/
def watchReqOwnFresh (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(∃ iv : GoInterface, watchReqOwnP l c (cacheStore (watchReqSize c)) iv ∗ watchReqUFresh iv c.req)

/-- Any owned `*WatchRequest`. -/
def watchReqAny (l : Loc) : IProp GF := iprop(∃ v : etcdserverpb.WatchRequest, l ↦ v)

theorem watchReqOwnP_valid (l : Loc) (c : WatchReqC) (sc : w32) (iv : GoInterface) :
    watchReqOwnP (GF := GF) l c sc iv ⊢ ⌜watchReqUfOk c⌝ := by
  unfold watchReqOwnP
  iintro ⟨%v, -, %Hv, HO, -⟩
  ihave %Ho := watchReqURo_valid iv c.req $$ HO
  ipureintro; exact (watchReqUfOk_iff c).2 ⟨Hv.2.2, Ho⟩

/-! ## While it is decoded or merged into -/

/-- **The member while decoded**: `nil`, or a non-nil wrapper (owned) whose field holds the member (decoded). -/
def watchReqUDec (iv : GoInterface) : Option WatchReqU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.create r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyC #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦ q ∗ watchCreateReqDecSt q r)
  | some (.cancel r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyX #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦ q ∗ watchCancelReqDecSt q r)
  | some (.progress r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦ q ∗ watchProgressReqDecSt q r)

/-- **A `*WatchRequest` at `l` holding `c` while it is decoded or merged into**: the struct, its member (in its
wrapper) and the unknown fields (with their capacity) owned whole. -/
def watchReqDecSt (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchRequest, l ↦ v ∗ watchReqUDec v.RequestUnion' c.req ∗
      v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

theorem watchReqDecSt_eq (l : Loc) (c : WatchReqC) :
    watchReqDecSt (GF := GF) l c = iprop(∃ v : etcdserverpb.WatchRequest, l ↦ v ∗ watchReqUDec v.RequestUnion' c.req ∗
      v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1)) := rfl

theorem watchReqDecSt_any (l : Loc) (c : WatchReqC) : watchReqDecSt (GF := GF) l c ⊢ watchReqAny l := by
  unfold watchReqDecSt watchReqAny
  iintro ⟨%v, Hl, -⟩; iexists v; iexact Hl

/-! ### A decoded member, frozen -/

theorem watchCreateReqDecSt_freeze (l : Loc) (c : WatchCreateReqC) (hu : ufWire watchCreateReqSchema c.uf)
    (E : CoPset) : watchCreateReqDecSt (GF := GF) l c ⊢ |={E}=> watchCreateReqRoC l c := by
  unfold watchCreateReqDecSt watchCreateReqRoC watchCreateReqCells watchCreateReqFields
  iintro ⟨%v, Hl, Hk, Hv, Hf, -, %Hvs, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, rs, a3, a4, fs, a6, a7, a8, us, sc⟩
  obtain ⟨h3, h4, h6, h7, h8⟩ := Hvs
  simp only at h3 h4 h6 h7 h8 ⊢
  subst h3 h4 h6 h7 h8
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #H1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #H2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ StartRevision with #H3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ProgressNotify with #H4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Filters with #H5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #H6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ WatchId with #H7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Fragment with #H8
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv with #Hv
  imod ownSlice_persist _ _ _ $$ Hf with #Hf
  imod pbMsg_alloc etcdserverpb.WatchCreateRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchCreateRequest.ty) c.uf
        rw [pbSchemaOf_watchCreateReq]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ks, rs, fs
    iframe Hk Hv Hf H1 H2 H3 H4 H5 H6 H7 H8
  iframe Hpb
  ipureintro; exact hu

theorem watchCancelReqDecSt_freeze (l : Loc) (c : WatchCancelReqC) (hu : ufWire watchCancelReqSchema c.uf)
    (E : CoPset) : watchCancelReqDecSt (GF := GF) l c ⊢ |={E}=> watchCancelReqRoC l c := by
  unfold watchCancelReqDecSt watchCancelReqRoC watchCancelReqCells watchCancelReqFields
  iintro ⟨%v, Hl, %Hvs, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, a1, us, sc⟩
  simp only at Hvs ⊢
  subst Hvs
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ WatchId with #H1
  imod pbMsg_alloc etcdserverpb.WatchCancelRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchCancelRequest.ty) c.uf
        rw [pbSchemaOf_watchCancelReq]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe H1
  iframe Hpb
  ipureintro; exact hu

theorem watchProgressReqDecSt_freeze (l : Loc) (c : WatchProgressReqC) (hu : ufWire watchProgressReqSchema c.uf)
    (E : CoPset) : watchProgressReqDecSt (GF := GF) l c ⊢ |={E}=> watchProgressReqRoC l c := by
  unfold watchProgressReqDecSt watchProgressReqRoC watchProgressReqCells watchProgressReqFields
  iintro ⟨%v, Hl, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc⟩
  iStructNamed Hl
  imod pbMsg_alloc etcdserverpb.WatchProgressRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchProgressRequest.ty) c.uf
        rw [pbSchemaOf_watchProgressReq]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · itrivial
  iframe Hpb
  ipureintro; exact hu

/-- The member, frozen. -/
theorem watchReqUDec_freezeRo (iv : GoInterface) (E : CoPset) (o : Option WatchReqU) (hu : watchReqUUfOk o) :
    watchReqUDec (GF := GF) iv o ⊢ |={E}=> watchReqURo iv o := by
  rcases o with _ | (r | r | r)
  · simp only [watchReqUDec, watchReqURo]; iintro H; imodintro; iexact H
  · simp only [watchReqUDec, watchReqURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (watchCreateReqDecSt_freeze q r ((watchReqUUfOk_create r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
  · simp only [watchReqUDec, watchReqURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (watchCancelReqDecSt_freeze q r ((watchReqUUfOk_cancel r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
  · simp only [watchReqUDec, watchReqURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (watchProgressReqDecSt_freeze q r ((watchReqUUfOk_progress r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h

/-- **A decoded `WatchRequest`, frozen** (its unknown fields valid at every level). -/
theorem watchReqDecSt_freezeRo (l : Loc) (E : CoPset) (c : WatchReqC) (hu : watchReqUfOk c) :
    watchReqDecSt (GF := GF) l c ⊢ |={E}=> watchReqRoC l c := by
  have hu' := (watchReqUfOk_iff c).1 hu
  unfold watchReqDecSt watchReqRoC
  iintro ⟨%v, Hl, HO, HUs, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, rq, us, sc⟩
  simp only
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RequestUnion with #H1
  imod (watchReqUDec_freezeRo rq E c.req hu'.2) $$ HO with #HO
  imod pbMsg_alloc etcdserverpb.WatchRequest l st sc us c.uf E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchRequest.ty) c.uf
        rw [pbSchemaOf_watchReq]; exact ufWire_nilSchema hu'.1) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists rq; iframe H1 HO
  iframe Hpb
  ipureintro; exact hu'.1

/-! ## The decoded object (`decC`, 2026-12-04): the create member owned -/

/-- **The member of a decoded `WatchRequest`**: `nil`; a create request owned whole in its wrapper (the decoder's
`watchCreateReqDecSt`: in Go the receiver's own allocation, which etcd's `recvLoop` rewrites); a cancel or progress
request frozen in its wrapper, as in `ownC` (`watchReqURo`). -/
def watchReqUDecC (iv : GoInterface) : Option WatchReqU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.create r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyC #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦ q ∗ watchCreateReqDecSt q r)
  | some (.cancel r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyX #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦□ q ∗ watchCancelReqRoC q r)
  | some (.progress r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦□ q ∗ watchProgressReqRoC q r)

/-- **The decoded `*WatchRequest` holding `c`** (`PbModelC`'s `decC`): the struct owned, its member as
`watchReqUDecC` (a create request owned), its unknown fields at some fraction, every level's unknown fields valid. -/
def watchReqDecC (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.WatchRequest, l ↦ v ∗ ⌜watchReqUfOk c⌝ ∗ watchReqUDecC v.RequestUnion' c.req ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- The member while decoded, its cancel or progress request frozen. -/
theorem watchReqUDec_dec (iv : GoInterface) (E : CoPset) (o : Option WatchReqU) (hu : watchReqUUfOk o) :
    watchReqUDec (GF := GF) iv o ⊢ |={E}=> watchReqUDecC iv o := by
  rcases o with _ | (r | r | r)
  · simp only [watchReqUDec, watchReqUDecC]; iintro H; imodintro; iexact H
  · simp only [watchReqUDec, watchReqUDecC]; iintro H; imodintro; iexact H
  · simp only [watchReqUDec, watchReqUDecC]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (watchCancelReqDecSt_freeze q r ((watchReqUUfOk_cancel r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
  · simp only [watchReqUDec, watchReqUDecC]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (watchProgressReqDecSt_freeze q r ((watchReqUUfOk_progress r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h

/-- The decoded member, its create request frozen too (as in `ownC`). -/
theorem watchReqUDecC_freezeRo (iv : GoInterface) (E : CoPset) (o : Option WatchReqU) (hu : watchReqUUfOk o) :
    watchReqUDecC (GF := GF) iv o ⊢ |={E}=> watchReqURo iv o := by
  rcases o with _ | (r | r | r)
  · simp only [watchReqUDecC, watchReqURo]; iintro H; imodintro; iexact H
  · simp only [watchReqUDecC, watchReqURo]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    imod (watchCreateReqDecSt_freeze q r ((watchReqUUfOk_create r).1 hu) E) $$ HQ with #HQ
    imodintro
    iexists w, q; iframe HW HQ; ipureintro; exact h
  · simp only [watchReqUDecC, watchReqURo]; iintro H; imodintro; iexact H
  · simp only [watchReqUDecC, watchReqURo]; iintro H; imodintro; iexact H

/-- **The decoded object, its create member frozen, is an owned one** (`PbOwnedOk`'s first law). -/
theorem watchReqDecC_own (l : Loc) (c : WatchReqC) (E : CoPset) :
    watchReqDecC (GF := GF) l c ⊢ |={E}=> watchReqOwnC l c := by
  unfold watchReqDecC watchReqOwnC watchReqOwnP
  iintro ⟨%v, Hl, %hu, HO, Hu⟩
  have hu' := (watchReqUfOk_iff c).1 hu
  imod (watchReqUDecC_freezeRo v.RequestUnion' E c.req hu'.2) $$ HO with #HO
  imodintro
  iexists v.sizeCache', v.RequestUnion', v
  iframe Hl HO
  isplitr
  · ipureintro; exact ⟨rfl, rfl, hu'.1⟩
  iexact Hu

/-- **The decoded `WatchRequest`, its cancel or progress member frozen**: the decoded object. -/
theorem watchReqDecSt_dec (l : Loc) (c : WatchReqC) (hu : watchReqUfOk c) (E : CoPset) :
    watchReqDecSt (GF := GF) l c ⊢ |={E}=> watchReqDecC l c := by
  have hu' := (watchReqUfOk_iff c).1 hu
  unfold watchReqDecSt watchReqDecC
  iintro ⟨%v, Hl, HO, HUs, -⟩
  imod (watchReqUDec_dec v.RequestUnion' E c.req hu'.2) $$ HO with HO
  imodintro
  iexists v
  iframe Hl HO
  isplitr
  · ipureintro; exact hu
  iexists (DFrac.own 1); iexact HUs

/-- **The decoded `WatchRequest`, its member frozen**: the owned object. -/
theorem watchReqDecSt_freeze (l : Loc) (c : WatchReqC) (hu : watchReqUfOk c) (E : CoPset) :
    watchReqDecSt (GF := GF) l c ⊢ |={E}=> watchReqOwnC l c := by
  iintro H
  imod (watchReqDecSt_dec l c hu E) $$ H with H
  iapply (watchReqDecC_own l c E)
  iexact H

/-! ## New empty messages, the member's intro and elim -/

theorem watchCreateReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.WatchCreateRequest) ⊢ watchCreateReqDecSt (GF := GF) p watchCreateReqEmpty := by
  iintro H
  unfold watchCreateReqDecSt
  iexists _
  iframe H
  simp only [watchCreateReqEmpty]
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · ipureintro; and_intros <;> rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem watchCancelReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.WatchCancelRequest) ⊢ watchCancelReqDecSt (GF := GF) p watchCancelReqEmpty := by
  iintro H
  unfold watchCancelReqDecSt
  iexists _
  iframe H
  simp only [watchCancelReqEmpty]
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem watchProgressReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.WatchProgressRequest) ⊢
      watchProgressReqDecSt (GF := GF) p watchProgressReqEmpty := by
  iintro H
  unfold watchProgressReqDecSt
  iexists _
  iframe H
  simp only [watchProgressReqEmpty]
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem watchReqDecSt_zero (p : Loc) :
    p ↦ (zero_val etcdserverpb.WatchRequest) ⊢ watchReqDecSt (GF := GF) p watchReqEmpty := by
  iintro H
  simp only [watchReqEmpty, watchReqDecSt, watchReqUDec]
  iexists _
  iframe H
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem watchCreateReqDecSt_nn (p : Loc) (r : WatchCreateReqC) :
    watchCreateReqDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ watchCreateReqDecSt p r := by
  unfold watchCreateReqDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe
theorem watchCancelReqDecSt_nn (p : Loc) (r : WatchCancelReqC) :
    watchCancelReqDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ watchCancelReqDecSt p r := by
  unfold watchCancelReqDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe
theorem watchProgressReqDecSt_nn (p : Loc) (r : WatchProgressReqC) :
    watchProgressReqDecSt (GF := GF) p r ⊢ ⌜p ≠ null⌝ ∗ watchProgressReqDecSt p r := by
  unfold watchProgressReqDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

theorem watchReqUDec_none_elim (iv : GoInterface) : watchReqUDec (GF := GF) iv none ⊢ ⌜iv = interface.nil⌝ := by
  simp only [watchReqUDec]; exact .rfl

theorem watchReqUDec_create_elim (iv : GoInterface) (r : WatchCreateReqC) :
    watchReqUDec (GF := GF) iv (some (.create r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyC #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦ q ∗ watchCreateReqDecSt q r := by
  simp only [watchReqUDec]; exact .rfl

theorem watchReqUDec_cancel_elim (iv : GoInterface) (r : WatchCancelReqC) :
    watchReqUDec (GF := GF) iv (some (.cancel r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyX #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦ q ∗ watchCancelReqDecSt q r := by
  simp only [watchReqUDec]; exact .rfl

theorem watchReqUDec_progress_elim (iv : GoInterface) (r : WatchProgressReqC) :
    watchReqUDec (GF := GF) iv (some (.progress r)) ⊢ ∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦ q ∗ watchProgressReqDecSt q r := by
  simp only [watchReqUDec]; exact .rfl

theorem watchReqUDec_create_field (w q : Loc) (r : WatchCreateReqC) (hw : w ≠ null) :
    w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦ q ∗ watchCreateReqDecSt (GF := GF) q r ⊢
      watchReqUDec (interface.mkOk watchReqTyC #w) (some (.create r)) := by
  simp only [watchReqUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩
theorem watchReqUDec_cancel_field (w q : Loc) (r : WatchCancelReqC) (hw : w ≠ null) :
    w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦ q ∗ watchCancelReqDecSt (GF := GF) q r ⊢
      watchReqUDec (interface.mkOk watchReqTyX #w) (some (.cancel r)) := by
  simp only [watchReqUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩
theorem watchReqUDec_progress_field (w q : Loc) (r : WatchProgressReqC) (hw : w ≠ null) :
    w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦ q ∗
      watchProgressReqDecSt (GF := GF) q r ⊢
      watchReqUDec (interface.mkOk watchReqTyP #w) (some (.progress r)) := by
  simp only [watchReqUDec]
  iintro ⟨HW, HQ⟩
  iexists w, q
  iframe HW HQ
  ipureintro; exact ⟨rfl, hw⟩

theorem watchReqUDec_create_intro (w q : Loc) (r : WatchCreateReqC) :
    w ↦ (etcdserverpb.WatchRequest_CreateRequest.mk q) ∗ watchCreateReqDecSt (GF := GF) q r ⊢
      watchReqUDec (interface.mkOk watchReqTyC #w) (some (.create r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply watchReqUDec_create_field w q r hw
  iframe
theorem watchReqUDec_cancel_intro (w q : Loc) (r : WatchCancelReqC) :
    w ↦ (etcdserverpb.WatchRequest_CancelRequest.mk q) ∗ watchCancelReqDecSt (GF := GF) q r ⊢
      watchReqUDec (interface.mkOk watchReqTyX #w) (some (.cancel r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply watchReqUDec_cancel_field w q r hw
  iframe
theorem watchReqUDec_progress_intro (w q : Loc) (r : WatchProgressReqC) :
    w ↦ (etcdserverpb.WatchRequest_ProgressRequest.mk q) ∗ watchProgressReqDecSt (GF := GF) q r ⊢
      watchReqUDec (interface.mkOk watchReqTyP #w) (some (.progress r)) := by
  iintro ⟨HW, HQ⟩
  icases typedPointsto_not_null_dup _ _ _ $$ HW with ⟨HW, %hw⟩
  iStructNamed HW
  iapply watchReqUDec_progress_field w q r hw
  iframe

/-! ## Merging (`PbModelMergeFrom`) -/

/-- **`src` merged into a `WatchRequest` `c`**: `src`'s member merged into `c`'s when it is the same member,
else into an empty one; `src`'s unknown fields appended. -/
def watchReqMergeC (c src : WatchReqC) : WatchReqC :=
  ⟨match src.req with
    | none => c.req
    | some (.create r) => some (.create (watchCreateReqMergeC c.createOr r))
    | some (.cancel r) => some (.cancel (watchCancelReqMergeC c.cancelOr r))
    | some (.progress r) => some (.progress (watchProgressReqMergeC c.progressOr r)),
   c.uf ++ src.uf⟩

theorem watchReqMergeC_empty (src : WatchReqC) : watchReqMergeC watchReqEmpty src = src := by
  rcases src with ⟨_ | (r | r | r), uf⟩ <;>
    simp [watchReqMergeC, watchReqEmpty, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr,
      watchCreateReqMergeC_empty, watchCancelReqMergeC_empty, watchProgressReqMergeC_empty]

/-! ## The store and the model -/

/-- **The store of a `WatchRequest`** (`Store.lean`): the oneof unset (`VTree` has no node for a conversion to
an interface, as `Compare`'s and `RequestOp`'s); the unknown fields not stored. -/
def watchReqTree (_m : WatchReqC) : VTree := .strct etcdserverpb.WatchRequest.ty [] []

/-- **`WatchRequest` at its wire content: the data** (no axiom). Its model is its content; it always marshals. -/
def pbWatchReqM : PbModelC GF where
  ty := etcdserverpb.WatchRequest.ty
  M := WatchReqC
  ro l m := iprop(∃ c, watchReqRoC l c ∗ ⌜id c = m⌝)
  ro_persistent _ _ := inferInstance
  marshals _ := True
  wire m bs := watchReqDecodeC bs = some m
  eqv m m' := m = m'
  blank l := iprop(l ↦ (zero_val etcdserverpb.WatchRequest))
  dec l m := iprop(∃ c, watchReqDecC l c ∗ ⌜id c = m⌝)
  C := WatchReqC
  roC := watchReqRoC
  roC_persistent _ _ := inferInstance
  modelOf := id
  levels := watchReqLevels
  size := watchReqSize
  tree := watchReqTree
  decOk _ := True
  ro_iff _ _ := .rfl
  roC_ufValid l c := by
    iintro #H
    ihave %Hu := watchReqRoC_valid l c $$ H
    ipureintro; exact Hu
  decC := watchReqDecC
  decC_dec l c _ := by
    iintro H
    iexists c
    iframe H
    ipureintro; rfl

/-- **`WatchRequest`'s encoder**: `watchReqEnc`, its `enc_ok` the round trip (a theorem). -/
def pbWatchReqC : PbTypeC GF where
  data := pbWatchReqM
  encd := { enc := watchReqEnc
            enc_ok := fun c _ hu hs => ⟨watchReqDecodeC_enc c hu hs, watchReqEnc_length c⟩ }

/-- **`WatchRequest`'s owned predicates** (`PbOwned`, #37 S4.0). -/
def pbWatchReqO : PbOwned (pbWatchReqC (GF := GF)) where
  ownC := watchReqOwnC
  ownCFresh := watchReqOwnFresh
  anyC := watchReqAny

@[simp] theorem pbEncC_pbWatchReqC (c : WatchReqC) : pbEncC (pbWatchReqC (GF := GF)) c = watchReqEnc c := rfl
@[simp] theorem pbWatchReqC_ty : (pbWatchReqC (GF := GF)).data.ty = etcdserverpb.WatchRequest.ty := rfl
@[simp] theorem pbWatchReqC_roC : (pbWatchReqC (GF := GF)).data.roC = watchReqRoC := rfl
@[simp] theorem pbWatchReqC_size : (pbWatchReqC (GF := GF)).data.size = watchReqSize := rfl
@[simp] theorem pbWatchReqC_decC (l : Loc) (c : WatchReqC) :
    (pbWatchReqC (GF := GF)).data.decC l c = watchReqDecC l c := rfl
@[simp] theorem pbWatchReqC_blank (l : Loc) :
    (pbWatchReqC (GF := GF)).data.blank l = iprop(l ↦ (zero_val etcdserverpb.WatchRequest)) := rfl
theorem pbWatchReqC_ufValid (c : WatchReqC) : (pbWatchReqC (GF := GF)).data.ufValid c ↔ watchReqUfOk c := Iff.rfl

/-- **The member of a decoded request as the server reads it**: `nil`; the create request owned
(`WatchCreateRequest`'s own `ownC`), in its wrapper whose field is read-only; a cancel or progress request frozen
(their own `roC`). -/
def watchReqUSrv (iv : GoInterface) : Option WatchReqU → IProp GF
  | none => iprop(⌜iv = interface.nil⌝)
  | some (.create r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyC #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CreateRequest, go!"CreateRequest"] ↦□ q ∗ (pbWatchCreateReqO (GF := GF)).ownC q r)
  | some (.cancel r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyX #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_CancelRequest, go!"CancelRequest"] ↦□ q ∗
      (pbWatchCancelReqC (GF := GF)).data.roC q r)
  | some (.progress r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk watchReqTyP #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.WatchRequest_ProgressRequest, go!"ProgressRequest"] ↦□ q ∗
      (pbWatchProgressReqC (GF := GF)).data.roC q r)

/-- **A decoded `*WatchRequest` as the server reads it**: not `null`, its `RequestUnion` field read-only at its
member (`watchReqUSrv`). -/
def watchReqSrv (l : Loc) (c : WatchReqC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ iv : GoInterface, l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦□ iv ∗
    watchReqUSrv iv c.req)

theorem watchReqUDecC_srv (iv : GoInterface) (E : CoPset) (o : Option WatchReqU) (hu : watchReqUUfOk o) :
    watchReqUDecC (GF := GF) iv o ⊢ |={E}=> watchReqUSrv iv o := by
  have e1 : (pbWatchCreateReqO (GF := GF)).ownC = watchCreateReqOwnC := rfl
  have e2 : (pbWatchCancelReqC (GF := GF)).data.roC = watchCancelReqRoC := rfl
  have e3 : (pbWatchProgressReqC (GF := GF)).data.roC = watchProgressReqRoC := rfl
  rcases o with _ | (r | r | r)
  · simp only [watchReqUDecC, watchReqUSrv]; iintro H; imodintro; iexact H
  · simp only [watchReqUDecC, watchReqUSrv, e1]
    iintro ⟨%w, %q, %h, HW, HQ⟩
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HW with #HW
    ihave HQ := watchCreateReqDecSt_own q r ((watchReqUUfOk_create r).1 hu) $$ HQ
    imodintro
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h
    iexact HQ
  · simp only [watchReqUDecC, watchReqUSrv, e2]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    imodintro
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h
    iexact HQ
  · simp only [watchReqUDecC, watchReqUSrv, e3]
    iintro ⟨%w, %q, %h, #HW, #HQ⟩
    imodintro
    iexists w, q
    iframe HW
    isplitr
    · ipureintro; exact h
    iexact HQ

/-- **The server's elimination of a decoded `WatchRequest`** (#81's ask: etcd's `recvLoop` rewrites the create
request's `Key`/`RangeEnd`): its `RequestUnion` frozen, its create member owned (`watchReqSrv`). The struct's
unknown fields and size cache are dropped (the server calls no protobuf method on it). -/
theorem watchReqDecC_elim (l : Loc) (c : WatchReqC) (E : CoPset) :
    (pbWatchReqC (GF := GF)).data.decC l c ⊢ |={E}=> watchReqSrv l c := by
  rw [pbWatchReqC_decC]
  unfold watchReqDecC watchReqSrv
  iintro ⟨%v, Hl, %hu, HO, -⟩
  have hu' := (watchReqUfOk_iff c).1 hu
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, rq, us, sc⟩
  simp only
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RequestUnion with #H1
  imod (watchReqUDecC_srv rq E c.req hu'.2) $$ HO with HO
  imodintro
  isplitr
  · ipureintro; exact Hl0
  iexists rq
  iframe H1 HO

end defs2

end EtcdPb
end EtcdGrove
end Perennial

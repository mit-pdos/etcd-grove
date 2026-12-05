/-
**The freeze laws of `etcdserverpb`'s owned requests without sub-messages** (#37 for grpc's #81 K-a S6, the list
extended in #81 7422283723; 2026-12-04, pb37-h-frz; as `PbOwnFreeze.lean`'s for the replies):
`<t>OwnC_freeze : O.ownC l c ⊢ |={E}=> I.data.roC l c`, any mask, no premise, over the instances' exported
predicates only. A client builds a request as a struct literal (`<t>OwnC_intro`) and freezes it to share it. Each
law persists the struct's fields and its byte slices (held at some fraction) and allocates the hidden fields'
invariant (`pbMsg_alloc_frac`). In a module of its own, so that the requests' importers and the replies' law
module's are not rebuilt.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **An owned `PutRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem putReqOwnC_freeze (l : Loc) (c : PutReqC) (E : CoPset) :
    (pbPutReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbPutReqC (GF := GF)).data.roC l c := by
  show putReqOwnC l c ⊢ |={E}=> putReqRoC l c
  unfold putReqOwnC putReqOwnAt putReqOwnV putReqRoC putReqCells putReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHv2, Hv2⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ks, vs, le, pk, iv, il, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Value with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Lease with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ IgnoreValue with #F5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ IgnoreLease with #F6
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hv2 with #Hv2
  imod pbMsg_alloc_frac etcdserverpb.PutRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.PutRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.PutRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.PutRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists ks, vs
    iframe F1 F2 F3 F4 F5 F6 Hk Hv2
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `RangeRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem rangeReqOwnC_freeze (l : Loc) (c : RangeReqC) (E : CoPset) :
    (pbRangeReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbRangeReqC (GF := GF)).data.roC l c := by
  show rangeReqOwnC l c ⊢ |={E}=> rangeReqRoC l c
  unfold rangeReqOwnC rangeReqOwnAt rangeReqOwnV rangeReqRoC rangeReqCells rangeReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHr, Hr⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1, s2, li, re, so, sto, se, ko, co, mi, ma, mic, mac, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Limit with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Revision with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortOrder with #F5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortTarget with #F6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Serializable with #F7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ KeysOnly with #F8
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CountOnly with #F9
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinModRevision with #F10
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxModRevision with #F11
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinCreateRevision with #F12
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxCreateRevision with #F13
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod pbMsg_alloc_frac etcdserverpb.RangeRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.RangeRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.RangeRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.RangeRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s1, s2
    iframe F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 Hk Hr
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **A decoded `RangeRequest` freezes, its empty `bytes` fields `nil`** (`PbModelC`'s `decC` to its `roC` and
`rangeReqBytesNil`, any mask: what a server reads off a request it decoded). -/
theorem rangeReqDecC_freeze (l : Loc) (c : RangeReqC) (E : CoPset) :
    (pbRangeReqC (GF := GF)).data.decC l c ⊢ |={E}=> (pbRangeReqC (GF := GF)).data.roC l c ∗ rangeReqBytesNil l c := by
  show rangeReqDecC l c ⊢ |={E}=> rangeReqRoC l c ∗ rangeReqBytesNil l c
  unfold rangeReqDecC rangeReqOwnV rangeReqRoC rangeReqCells rangeReqFields rangeReqBytesNil rangeReqNilV
  iintro ⟨%v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHr, Hr⟩, ⟨%du, HUs⟩, %Hv⟩, %Hn⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1, s2, li, re, so, sto, se, ko, co, mi, ma, mic, mac, us, sc'⟩
  simp only at Hv Hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Limit with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Revision with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortOrder with #F5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ SortTarget with #F6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Serializable with #F7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ KeysOnly with #F8
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CountOnly with #F9
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinModRevision with #F10
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxModRevision with #F11
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MinCreateRevision with #F12
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ MaxCreateRevision with #F13
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod pbMsg_alloc_frac etcdserverpb.RangeRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.RangeRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.RangeRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.RangeRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists s1, s2
      iframe F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 Hk Hr
    iframe Hpb
    ipureintro; exact hu0
  iexists s1, s2
  iframe F1 F2
  ipureintro; exact Hn

open Iris.ProofMode in
/-- **An owned `DeleteRangeRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem delRangeReqOwnC_freeze (l : Loc) (c : DelRangeReqC) (E : CoPset) :
    (pbDelRangeReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbDelRangeReqC (GF := GF)).data.roC l c := by
  show delRangeReqOwnC l c ⊢ |={E}=> delRangeReqRoC l c
  unfold delRangeReqOwnC delRangeReqOwnAt delRangeReqOwnV delRangeReqRoC delRangeReqCells delRangeReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHr, Hr⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1, s2, pk, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F3
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod pbMsg_alloc_frac etcdserverpb.DeleteRangeRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.DeleteRangeRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.DeleteRangeRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.DeleteRangeRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s1, s2
    iframe F1 F2 F3 Hk Hr
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **A decoded `DeleteRangeRequest` freezes, its empty `bytes` fields `nil`** (`PbModelC`'s `decC` to its `roC`
and `delRangeReqBytesNil`, any mask: what a server reads off a request it decoded). -/
theorem delRangeReqDecC_freeze (l : Loc) (c : DelRangeReqC) (E : CoPset) :
    (pbDelRangeReqC (GF := GF)).data.decC l c ⊢
      |={E}=> (pbDelRangeReqC (GF := GF)).data.roC l c ∗ delRangeReqBytesNil l c := by
  show delRangeReqDecC l c ⊢ |={E}=> delRangeReqRoC l c ∗ delRangeReqBytesNil l c
  unfold delRangeReqDecC delRangeReqOwnV delRangeReqRoC delRangeReqCells delRangeReqFields delRangeReqBytesNil
    delRangeReqNilV
  iintro ⟨%v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHr, Hr⟩, ⟨%du, HUs⟩, %Hv⟩, %Hn⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1, s2, pk, us, sc'⟩
  simp only at Hv Hn
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F3
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod pbMsg_alloc_frac etcdserverpb.DeleteRangeRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.DeleteRangeRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.DeleteRangeRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.DeleteRangeRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists s1, s2
      iframe F1 F2 F3 Hk Hr
    iframe Hpb
    ipureintro; exact hu0
  iexists s1, s2
  iframe F1 F2
  ipureintro; exact Hn

open Iris.ProofMode in
/-- **An owned `CompactionRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem compactReqOwnC_freeze (l : Loc) (c : CompactReqC) (E : CoPset) :
    (pbCompactReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbCompactReqC (GF := GF)).data.roC l c := by
  show compactReqOwnC l c ⊢ |={E}=> compactReqRoC l c
  unfold compactReqOwnC compactReqOwnAt compactReqOwnV compactReqRoC compactReqCells compactReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, rv, ph, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Revision with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Physical with #F2
  imod pbMsg_alloc_frac etcdserverpb.CompactionRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.CompactionRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.CompactionRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.CompactionRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F1 F2
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseGrantRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseGrantReqOwnC_freeze (l : Loc) (c : LeaseGrantReqC) (E : CoPset) :
    (pbLeaseGrantReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseGrantReqC (GF := GF)).data.roC l c := by
  show leaseGrantReqOwnC l c ⊢ |={E}=> leaseGrantReqRoC l c
  unfold leaseGrantReqOwnC leaseGrantReqOwnAt leaseGrantReqOwnV leaseGrantReqRoC leaseGrantReqCells leaseGrantReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, tt, i, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #F2
  imod pbMsg_alloc_frac etcdserverpb.LeaseGrantRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.LeaseGrantRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.LeaseGrantRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.LeaseGrantRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F1 F2
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseRevokeRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseRevokeReqOwnC_freeze (l : Loc) (c : LeaseRevokeReqC) (E : CoPset) :
    (pbLeaseRevokeReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseRevokeReqC (GF := GF)).data.roC l c := by
  show leaseRevokeReqOwnC l c ⊢ |={E}=> leaseRevokeReqRoC l c
  unfold leaseRevokeReqOwnC leaseRevokeReqOwnAt leaseRevokeReqOwnV leaseRevokeReqRoC leaseRevokeReqCells leaseRevokeReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, i, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #F1
  imod pbMsg_alloc_frac etcdserverpb.LeaseRevokeRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.LeaseRevokeRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.LeaseRevokeRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.LeaseRevokeRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseTimeToLiveRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseTTLReqOwnC_freeze (l : Loc) (c : LeaseTTLReqC) (E : CoPset) :
    (pbLeaseTTLReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseTTLReqC (GF := GF)).data.roC l c := by
  show leaseTTLReqOwnC l c ⊢ |={E}=> leaseTTLReqRoC l c
  unfold leaseTTLReqOwnC leaseTTLReqOwnAt leaseTTLReqOwnV leaseTTLReqRoC leaseTTLReqCells leaseTTLReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, i, k, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Keys with #F2
  imod pbMsg_alloc_frac etcdserverpb.LeaseTimeToLiveRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.LeaseTimeToLiveRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.LeaseTimeToLiveRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.LeaseTimeToLiveRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F1 F2
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseLeasesRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseLeasesReqOwnC_freeze (l : Loc) (c : LeaseLeasesReqC) (E : CoPset) :
    (pbLeaseLeasesReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseLeasesReqC (GF := GF)).data.roC l c := by
  show leaseLeasesReqOwnC l c ⊢ |={E}=> leaseLeasesReqRoC l c
  unfold leaseLeasesReqOwnC leaseLeasesReqOwnAt leaseLeasesReqOwnV leaseLeasesReqRoC leaseLeasesReqCells leaseLeasesReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.LeaseLeasesRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.LeaseLeasesRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.LeaseLeasesRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.LeaseLeasesRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthUserGrantRoleRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authUserGrantRoleReqOwnC_freeze (l : Loc) (c : AuthUserGrantRoleReqC) (E : CoPset) :
    (pbAuthUserGrantRoleReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthUserGrantRoleReqC (GF := GF)).data.roC l c := by
  show authUserGrantRoleReqOwnC l c ⊢ |={E}=> authUserGrantRoleReqRoC l c
  unfold authUserGrantRoleReqOwnC authUserGrantRoleReqOwnAt authUserGrantRoleReqOwnV authUserGrantRoleReqRoC authUserGrantRoleReqCells authUserGrantRoleReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, u, r, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ User with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Role with #F2
  imod pbMsg_alloc_frac etcdserverpb.AuthUserGrantRoleRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthUserGrantRoleRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthUserGrantRoleRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthUserGrantRoleRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F1 F2
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleAddRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authRoleAddReqOwnC_freeze (l : Loc) (c : AuthRoleAddReqC) (E : CoPset) :
    (pbAuthRoleAddReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthRoleAddReqC (GF := GF)).data.roC l c := by
  show authRoleAddReqOwnC l c ⊢ |={E}=> authRoleAddReqRoC l c
  unfold authRoleAddReqOwnC authRoleAddReqOwnAt authRoleAddReqOwnV authRoleAddReqRoC authRoleAddReqCells authRoleAddReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, n, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #F1
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleAddRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthRoleAddRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthRoleAddRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthRoleAddRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthEnableRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authEnableReqOwnC_freeze (l : Loc) (c : AuthEnableReqC) (E : CoPset) :
    (pbAuthEnableReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthEnableReqC (GF := GF)).data.roC l c := by
  show authEnableReqOwnC l c ⊢ |={E}=> authEnableReqRoC l c
  unfold authEnableReqOwnC authEnableReqOwnAt authEnableReqOwnV authEnableReqRoC authEnableReqCells authEnableReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, us, sc'⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac etcdserverpb.AuthEnableRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthEnableRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthEnableRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthEnableRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthenticateRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authenticateReqOwnC_freeze (l : Loc) (c : AuthenticateReqC) (E : CoPset) :
    (pbAuthenticateReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthenticateReqC (GF := GF)).data.roC l c := by
  show authenticateReqOwnC l c ⊢ |={E}=> authenticateReqRoC l c
  unfold authenticateReqOwnC authenticateReqOwnAt authenticateReqOwnV authenticateReqRoC authenticateReqCells authenticateReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, n, p, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Password with #F2
  imod pbMsg_alloc_frac etcdserverpb.AuthenticateRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf etcdserverpb.AuthenticateRequest.ty = [] := by
          unfold pbSchemaOf etcdserverpb.AuthenticateRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf etcdserverpb.AuthenticateRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iframe F1 F2
  iframe Hpb
  ipureintro; exact hu0

end freeze

end EtcdPb
end EtcdGrove
end Perennial

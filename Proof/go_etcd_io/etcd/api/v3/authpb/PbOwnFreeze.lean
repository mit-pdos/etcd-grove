/-
**The freeze laws of `authpb`'s owned messages** (#37 for grpc's #81 K-a S6, 2026-12-04, pb37-h-frz; as
`etcdserverpb/PbOwnFreezeReq.lean`): `UserAddOptions` and `Permission`, the sub-messages of the
`AuthUserAdd`/`AuthRoleGrantPermission` requests.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptions
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermission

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
/-- **An owned `UserAddOptions` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem userAddOptsOwnC_freeze (l : Loc) (c : UserAddOptsC) (E : CoPset) :
    (pbUserAddOptsO (GF := GF)).ownC l c ⊢ |={E}=> (pbUserAddOptsC (GF := GF)).data.roC l c := by
  show userAddOptsOwnC l c ⊢ |={E}=> userAddOptsRoC l c
  unfold userAddOptsOwnC userAddOptsOwnAt userAddOptsOwnV userAddOptsRoC userAddOptsCells userAddOptsFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, np, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ NoPassword with #F1
  imod pbMsg_alloc_frac authpb.UserAddOptions l st _ us c.uf du E
    (by have hs : pbSchemaOf authpb.UserAddOptions.ty = [] := by
          unfold pbSchemaOf authpb.UserAddOptions.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf authpb.UserAddOptions.ty) c.uf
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
/-- **An owned `Permission` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem permOwnC_freeze (l : Loc) (c : PermC) (E : CoPset) :
    (pbPermO (GF := GF)).ownC l c ⊢ |={E}=> (pbPermC (GF := GF)).data.roC l c := by
  show permOwnC l c ⊢ |={E}=> permRoC l c
  unfold permOwnC permOwnAt permOwnV permRoC permCells permFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHk, Hk⟩, ⟨%dHr, Hr⟩, ⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, pt, s2, s3, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PermType with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F3
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod pbMsg_alloc_frac authpb.Permission l st _ us c.uf du E
    (by have hs : pbSchemaOf authpb.Permission.ty = [] := by
          unfold pbSchemaOf authpb.Permission.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf authpb.Permission.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s2, s3
    iframe F1 F2 F3 Hk Hr
  iframe Hpb
  ipureintro; exact hu0

end freeze

end EtcdPb
end EtcdGrove
end Perennial

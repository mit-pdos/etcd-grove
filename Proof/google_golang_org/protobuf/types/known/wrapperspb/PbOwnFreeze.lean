/-
**The freeze law of `wrapperspb.StringValue`'s owned messages** (#37 for grpc's #81 K-a S6, 2026-12-04,
pb37-h-frz; as `etcdserverpb/PbOwnFreezeReq.lean`).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known

namespace WrappersPb
open EtcdPb WrappersPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **An owned `StringValue` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem strValOwnC_freeze (l : Loc) (c : StrValC) (E : CoPset) :
    (pbStrValO (GF := GF)).ownC l c ⊢ |={E}=> (pbStrValC (GF := GF)).data.roC l c := by
  show strValOwnC l c ⊢ |={E}=> strValRoC l c
  unfold strValOwnC strValOwnAt strValOwnV strValRoC strValCells strValFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, vl, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Value with #F1
  imod pbMsg_alloc_frac wrapperspb.StringValue l st _ us c.uf du E
    (by have hs : pbSchemaOf wrapperspb.StringValue.ty = [] := by
          unfold pbSchemaOf wrapperspb.StringValue.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf wrapperspb.StringValue.ty) c.uf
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

end freeze

end WrappersPb
end EtcdGrove
end Perennial

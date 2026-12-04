/-
**The freeze laws of QuePaxa's owned replies** (#37 for grpc's #81 K-a S6 row E, 2026-12-04, pb37-h-frz; as
`Proof/go_etcd_io/etcd/api/v3/etcdserverpb/PbOwnFreeze.lean`): `RecorderResponse`, `DecideResponse` and `Empty`, and (the list
extended, #81 7422283723) the requests `ProposerMessage`, `DecideRequest` and `Decisions`,
`<t>OwnC_freeze : O.ownC l c ⊢ |={E}=> I.data.roC l c`, over the instances' exported predicates only, with their
`pbSchemaOf` (none of them is a raft or WAL type: the empty schema). In a new module, so that the
instances' importers are not rebuilt.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse
public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse
public import QuePaxa.Proof.raxos.replica.src.PbEmpty
public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage
public import QuePaxa.Proof.raxos.replica.src.PbDecideRequest
public import QuePaxa.Proof.raxos.replica.src.PbDecisions

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

theorem pbSchemaOf_qpRr [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.RecorderResponse.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.RecorderResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_qpDecResp [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.DecideResponse.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.DecideResponse.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_qpEmpty [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.Empty.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.Empty.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_qpPm [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.ProposerMessage.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.ProposerMessage.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

theorem pbSchemaOf_qpDecs [GooseExts] [GoGlobalContext] :
    pbSchemaOf raxos.replica.src.Decisions.ty = [] := by
  unfold pbSchemaOf raxos.replica.src.Decisions.ty go_etcd_io.raft.v3.raftpb.Entry.ty
    go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
    go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
    go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
    go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
  simp

namespace QpxPb
open EtcdPb QpxPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **An owned `Empty` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpEmptyOwnC_freeze (l : Loc) (c : QpEmptyC) (E : CoPset) :
    (pbQpEmptyO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpEmptyC (GF := GF)).data.roC l c := by
  show qpEmptyOwnC l c ⊢ |={E}=> qpEmptyRoC l c
  unfold qpEmptyOwnC qpEmptyOwnAt qpEmptyOwnV qpEmptyRoC qpEmptyCells qpEmptyFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us⟩
  iStructNamed Hl
  imod pbMsg_alloc_frac raxos.replica.src.Empty l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.Empty.ty) c.uf
        rw [pbSchemaOf_qpEmpty]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · ipureintro; trivial
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `RecorderResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpRrOwnC_freeze (l : Loc) (c : QpRrC) (E : CoPset) :
    (pbQpRrO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpRrC (GF := GF)).data.roC l c := by
  show qpRrOwnC l c ⊢ |={E}=> qpRrRoC l c
  unfold qpRrOwnC qpRrOwnP qpRrRoC qpRrSubs
  iintro ⟨%sc, %pf, %pm, %v, Hl, %Hv, Hf, Hm, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, s, pf', pm', nf⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ S with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ F with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ M with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClientBatchesNotFound with #F4
  imod pbMsg_alloc_frac raxos.replica.src.RecorderResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.RecorderResponse.ty) c.uf
        rw [pbSchemaOf_qpRr]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hf Hm]
  · iexists pf', pm'
    iframe F1 F2 F3 F4 Hf Hm
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `DecideResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpDecRespOwnC_freeze (l : Loc) (c : QpDecRespC) (E : CoPset) :
    (pbQpDecRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpDecRespC (GF := GF)).data.roC l c := by
  show qpDecRespOwnC l c ⊢ |={E}=> qpDecRespRoC l c
  unfold qpDecRespOwnC qpDecRespOwnP qpDecRespRoC qpDecRespSubs
  iintro ⟨%sc, %ss, %ps, %v, Hl, %Hv, ⟨%ds, Hps⟩, Hbs, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, ss'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClientBatches with #F1
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac raxos.replica.src.DecideResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.DecideResponse.ty) c.uf
        rw [pbSchemaOf_qpDecResp]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hbs]
  · iexists ss', ps
    iframe F1 Hps Hbs
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `ProposerMessage` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpPmOwnC_freeze (l : Loc) (c : QpPmC) (E : CoPset) :
    (pbQpPmO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpPmC (GF := GF)).data.roC l c := by
  show qpPmOwnC l c ⊢ |={E}=> qpPmRoC l c
  unfold qpPmOwnC qpPmOwnP qpPmRoC qpPmSubs
  iintro ⟨%sc, %pk, %ss, %ps, %v, Hl, %Hv, Hp, ⟨%ds, Hps⟩, Hsl, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, se, ix, pk', s, ss'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, h6, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5 h6
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Sender with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Index with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ P with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ S with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ DecidedSlots with #F5
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac raxos.replica.src.ProposerMessage l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.ProposerMessage.ty) c.uf
        rw [pbSchemaOf_qpPm]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hp Hsl]
  · iexists pk', ss', ps
    iframe F1 F2 F3 F4 F5 Hps Hp Hsl
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `Decisions` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpDecsOwnC_freeze (l : Loc) (c : QpDecsC) (E : CoPset) :
    (pbQpDecsO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpDecsC (GF := GF)).data.roC l c := by
  show qpDecsOwnC l c ⊢ |={E}=> qpDecsRoC l c
  unfold qpDecsOwnC qpDecsOwnP qpDecsRoC qpDecsSubs
  iintro ⟨%sc, %ss, %ps, %v, Hl, %Hv, ⟨%ds, Hps⟩, Hsl, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, ss'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ DecidedSlots with #F1
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac raxos.replica.src.Decisions l st _ us c.uf du E
    (by show ufWire (pbSchemaOf raxos.replica.src.Decisions.ty) c.uf
        rw [pbSchemaOf_qpDecs]; exact qpUfWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hsl]
  · iexists ss', ps
    iframe F1 Hps Hsl
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `DecideRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem qpDecReqOwnC_freeze (l : Loc) (c : QpDecReqC) (E : CoPset) :
    (pbQpDecReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbQpDecReqC (GF := GF)).data.roC l c := by
  show qpDecReqOwnC l c ⊢ |={E}=> qpDecReqRoC l c
  unfold qpDecReqOwnC qpDecReqOwnAt qpDecReqOwnV qpDecReqRoC qpDecReqCells qpDecReqFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dHi, Hi⟩, ⟨%du, HUs⟩, %hu0⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, sc', us, s1⟩
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Ids with #F1
  imod ownSlice_persist _ _ _ $$ Hi with #Hi
  imod pbMsg_alloc_frac raxos.replica.src.DecideRequest l st _ us c.uf du E
    (by have hs : pbSchemaOf raxos.replica.src.DecideRequest.ty = [] := by
          unfold pbSchemaOf raxos.replica.src.DecideRequest.ty
            go_etcd_io.raft.v3.raftpb.Entry.ty go_etcd_io.raft.v3.raftpb.Message.ty go_etcd_io.raft.v3.raftpb.Snapshot.ty
            go_etcd_io.raft.v3.raftpb.SnapshotMetadata.ty go_etcd_io.raft.v3.raftpb.ConfState.ty
            go_etcd_io.raft.v3.raftpb.HardState.ty go_etcd_io.raft.v3.raftpb.ConfChange.ty
            go_etcd_io.raft.v3.raftpb.ConfChangeSingle.ty go_etcd_io.raft.v3.raftpb.ConfChangeV2.ty
            go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
          simp
        show ufWire (pbSchemaOf raxos.replica.src.DecideRequest.ty) c.uf
        rw [hs]; exact ufWire_toNil hu0)
    $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s1
    iframe F1 Hi
  iframe Hpb
  ipureintro; exact hu0

end freeze

end QpxPb
end EtcdGrove
end Perennial

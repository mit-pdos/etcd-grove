/-
**The freeze laws of `etcdserverpb`'s owned replies** (#37 for grpc's #81 K-a S6, 2026-12-04, pb37-h-frz;
`/shared/tmp/zeldovich-proving-3/grpc/lead6/FREEZE-LIST.md`): for each type with a `PbOwned` instance that a
server hands out as a reply (or that a reply holds), `<t>OwnC_freeze : O.ownC l c ⊢ |={E}=> I.data.roC l c`, at
any mask, stated over the instance's exported predicates only (`PbOwned`'s `ownC`, `PbModelC`'s `roC`): a reply
built or decoded as an owned message, frozen for every reader. An owned message's sub-messages are already
frozen (`PbOwned.lean`, amendment 1 of `s4-design.md`), so each law persists the struct's visible fields and its
slices' cells, and allocates the hidden fields' invariant (`pbMsg_alloc_frac`: the unknown fields are held at
some fraction).

In a new module, not beside each instance: a type's own file is imported by 23 to 1172 modules, which a new
public theorem there would rebuild; this one is imported by nothing yet.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatus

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
/-- **An owned `LeaseStatus` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseStatusOwnC_freeze (l : Loc) (c : LeaseStatusC) (E : CoPset) :
    (pbLeaseStatusO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseStatusC (GF := GF)).data.roC l c := by
  show leaseStatusOwnC l c ⊢ |={E}=> leaseStatusRoC l c
  unfold leaseStatusOwnC leaseStatusOwnAt leaseStatusOwnV leaseStatusRoC leaseStatusCells leaseStatusFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%du, HUs⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, i, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, hu0⟩ := Hv
  subst h1
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #F1
  imod pbMsg_alloc_frac etcdserverpb.LeaseStatus l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseStatus.ty) c.uf
        rw [pbSchemaOf_leaseStatus]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexact F1
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `PutResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem putRespOwnC_freeze (l : Loc) (c : PutRespC) (E : CoPset) :
    (pbPutRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbPutRespC (GF := GF)).data.roC l c := by
  show putRespOwnC l c ⊢ |={E}=> putRespRoC l c
  unfold putRespOwnC putRespOwnP putRespRoC putRespSubs
  iintro ⟨%sc, %ph, %pk, %v, Hl, %Hv, Hh, Hk, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', pk', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, hu0⟩ := Hv
  subst h1 h2 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F2
  imod pbMsg_alloc_frac etcdserverpb.PutResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.PutResponse.ty) c.uf
        rw [pbSchemaOf_putResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh Hk]
  · iexists ph', pk'
    iframe F1 F2 Hh Hk
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `RangeResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem rangeRespOwnC_freeze (l : Loc) (c : RangeRespC) (E : CoPset) :
    (pbRangeRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbRangeRespC (GF := GF)).data.roC l c := by
  show rangeRespOwnC l c ⊢ |={E}=> rangeRespRoC l c
  unfold rangeRespOwnC rangeRespOwnP rangeRespRoC rangeRespSubs
  iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, Hh, ⟨%ds, Hps⟩, Hks, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', ss', mo, co, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Kvs with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ More with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Count with #F4
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac etcdserverpb.RangeResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.RangeResponse.ty) c.uf
        rw [pbSchemaOf_rangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh Hks]
  · iexists ph', ss', ps
    iframe F1 F2 F3 F4 Hps Hh Hks
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `DeleteRangeResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem delRangeRespOwnC_freeze (l : Loc) (c : DelRangeRespC) (E : CoPset) :
    (pbDelRangeRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbDelRangeRespC (GF := GF)).data.roC l c := by
  show delRangeRespOwnC l c ⊢ |={E}=> delRangeRespRoC l c
  unfold delRangeRespOwnC delRangeRespOwnP delRangeRespRoC delRangeRespSubs
  iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, Hh, ⟨%ds, Hps⟩, Hks, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', de, ss', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Deleted with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKvs with #F3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac etcdserverpb.DeleteRangeResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.DeleteRangeResponse.ty) c.uf
        rw [pbSchemaOf_delRangeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh Hks]
  · iexists ph', ss', ps
    iframe F1 F2 F3 Hps Hh Hks
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `ResponseOp` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem respOpOwnC_freeze (l : Loc) (c : RespOpC) (E : CoPset) :
    (pbRespOpO (GF := GF)).ownC l c ⊢ |={E}=> (pbRespOpC (GF := GF)).data.roC l c := by
  show respOpOwnC l c ⊢ |={E}=> respOpRoC l c
  rw [respOpRoC_eq]
  unfold respOpOwnC respOpOwnP respOpSubs
  iintro ⟨%sc, %iv, %v, Hl, %Hv, Hr, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, iv', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Response with #F1
  imod pbMsg_alloc_frac etcdserverpb.ResponseOp l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.ResponseOp.ty) c.uf
        rw [pbSchemaOf_respOp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hr]
  · iexists iv'
    iframe F1 Hr
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `TxnResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem txnRespOwnC_freeze (l : Loc) (t : TxnRespC) (E : CoPset) :
    (pbTxnRespO (GF := GF)).ownC l t ⊢ |={E}=> (pbTxnRespC (GF := GF)).data.roC l t := by
  show txnRespOwnC l t ⊢ |={E}=> txnRespRoC l t
  rw [txnRespRoC_eq]
  unfold txnRespOwnC txnRespOwnP txnRespSubs
  iintro ⟨%sc, %ph, %s3, %ps3, %v, Hl, %Hv, Hh, ⟨%d3, Hps⟩, Hrs, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', su, s3', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Succeeded with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Responses with #F3
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac etcdserverpb.TxnResponse l st _ us t.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.TxnResponse.ty) t.uf
        rw [pbSchemaOf_txnResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh Hrs]
  · iexists ph', s3', ps3
    iframe F1 F2 F3 Hps Hh Hrs
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `CompactionResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem compactRespOwnC_freeze (l : Loc) (c : CompactRespC) (E : CoPset) :
    (pbCompactRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbCompactRespC (GF := GF)).data.roC l c := by
  show compactRespOwnC l c ⊢ |={E}=> compactRespRoC l c
  unfold compactRespOwnC compactRespOwnP compactRespRoC compactRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod pbMsg_alloc_frac etcdserverpb.CompactionResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.CompactionResponse.ty) c.uf
        rw [pbSchemaOf_compactResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseGrantResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseGrantRespOwnC_freeze (l : Loc) (c : LeaseGrantRespC) (E : CoPset) :
    (pbLeaseGrantRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseGrantRespC (GF := GF)).data.roC l c := by
  show leaseGrantRespOwnC l c ⊢ |={E}=> leaseGrantRespRoC l c
  unfold leaseGrantRespOwnC leaseGrantRespOwnP leaseGrantRespRoC leaseGrantRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', i, t, e, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Error with #F4
  imod pbMsg_alloc_frac etcdserverpb.LeaseGrantResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseGrantResponse.ty) c.uf
        rw [pbSchemaOf_leaseGrantResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 F2 F3 F4 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseRevokeResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseRevokeRespOwnC_freeze (l : Loc) (c : LeaseRevokeRespC) (E : CoPset) :
    (pbLeaseRevokeRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseRevokeRespC (GF := GF)).data.roC l c := by
  show leaseRevokeRespOwnC l c ⊢ |={E}=> leaseRevokeRespRoC l c
  unfold leaseRevokeRespOwnC leaseRevokeRespOwnP leaseRevokeRespRoC leaseRevokeRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod pbMsg_alloc_frac etcdserverpb.LeaseRevokeResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseRevokeResponse.ty) c.uf
        rw [pbSchemaOf_leaseRevokeResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseTimeToLiveResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseTTLRespOwnC_freeze (l : Loc) (c : LeaseTTLRespC) (E : CoPset) :
    (pbLeaseTTLRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseTTLRespC (GF := GF)).data.roC l c := by
  show leaseTTLRespOwnC l c ⊢ |={E}=> leaseTTLRespRoC l c
  unfold leaseTTLRespOwnC leaseTTLRespOwnP leaseTTLRespRoC leaseTTLRespSubs
  iintro ⟨%sc, %ph, %ks, %ss, %v, Hl, %Hv, Hh, ⟨%ds, Hks⟩, Hkf, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', i, t, g, ks', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, h6, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5 h6
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ GrantedTTL with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Keys with #F5
  imod ownSlice_persist _ _ _ $$ Hks with #Hks
  imod pbMsg_alloc_frac etcdserverpb.LeaseTimeToLiveResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseTimeToLiveResponse.ty) c.uf
        rw [pbSchemaOf_leaseTTLResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh Hkf]
  · iexists ph', ks', ss
    iframe F1 F2 F3 F4 F5 Hks Hh Hkf
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseLeasesResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseLeasesRespOwnC_freeze (l : Loc) (c : LeaseLeasesRespC) (E : CoPset) :
    (pbLeaseLeasesRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseLeasesRespC (GF := GF)).data.roC l c := by
  show leaseLeasesRespOwnC l c ⊢ |={E}=> leaseLeasesRespRoC l c
  unfold leaseLeasesRespOwnC leaseLeasesRespOwnP leaseLeasesRespRoC leaseLeasesRespSubs
  iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, Hh, ⟨%ds, Hps⟩, Hls, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', ss', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, hu0⟩ := Hv
  subst h1 h2 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Leases with #F2
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac etcdserverpb.LeaseLeasesResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseLeasesResponse.ty) c.uf
        rw [pbSchemaOf_leaseLeasesResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh Hls]
  · iexists ph', ss', ps
    iframe F1 F2 Hps Hh Hls
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `LeaseKeepAliveResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem leaseKeepAliveRespOwnC_freeze (l : Loc) (c : LeaseKeepAliveRespC) (E : CoPset) :
    (pbLeaseKeepAliveRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbLeaseKeepAliveRespC (GF := GF)).data.roC l c := by
  show leaseKeepAliveRespOwnC l c ⊢ |={E}=> leaseKeepAliveRespRoC l c
  unfold leaseKeepAliveRespOwnC leaseKeepAliveRespOwnP leaseKeepAliveRespRoC leaseKeepAliveRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', i, t, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TTL with #F3
  imod pbMsg_alloc_frac etcdserverpb.LeaseKeepAliveResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.LeaseKeepAliveResponse.ty) c.uf
        rw [pbSchemaOf_leaseKeepAliveResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 F2 F3 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `WatchResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem watchRespOwnC_freeze (l : Loc) (c : WatchRespC) (E : CoPset) :
    (pbWatchRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbWatchRespC (GF := GF)).data.roC l c := by
  show watchRespOwnC l c ⊢ |={E}=> watchRespRoC l c
  unfold watchRespOwnC watchRespOwnP watchRespRoC watchRespSubs
  iintro ⟨%sc, %ph, %ss, %ps, %v, Hl, %Hv, Hh, ⟨%ds, Hps⟩, Hes, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', wi, cr, ca, cv, cn, fr, ss', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ WatchId with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Created with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Canceled with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CompactRevision with #F5
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ CancelReason with #F6
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Fragment with #F7
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Events with #F8
  imod ownSlice_persist _ _ _ $$ Hps with #Hps
  imod pbMsg_alloc_frac etcdserverpb.WatchResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.WatchResponse.ty) c.uf
        rw [pbSchemaOf_watchResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh Hes]
  · iexists ph', ss', ps
    iframe F1 F2 F3 F4 F5 F6 F7 F8 Hps Hh Hes
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthUserAddResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authUserAddRespOwnC_freeze (l : Loc) (c : AuthUserAddRespC) (E : CoPset) :
    (pbAuthUserAddRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthUserAddRespC (GF := GF)).data.roC l c := by
  show authUserAddRespOwnC l c ⊢ |={E}=> authUserAddRespRoC l c
  unfold authUserAddRespOwnC authUserAddRespOwnP authUserAddRespRoC authUserAddRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod pbMsg_alloc_frac etcdserverpb.AuthUserAddResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthUserAddResponse.ty) c.uf
        rw [pbSchemaOf_authUserAddResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthUserGrantRoleResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authUserGrantRoleRespOwnC_freeze (l : Loc) (c : AuthUserGrantRoleRespC) (E : CoPset) :
    (pbAuthUserGrantRoleRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthUserGrantRoleRespC (GF := GF)).data.roC l c := by
  show authUserGrantRoleRespOwnC l c ⊢ |={E}=> authUserGrantRoleRespRoC l c
  unfold authUserGrantRoleRespOwnC authUserGrantRoleRespOwnP authUserGrantRoleRespRoC authUserGrantRoleRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod pbMsg_alloc_frac etcdserverpb.AuthUserGrantRoleResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthUserGrantRoleResponse.ty) c.uf
        rw [pbSchemaOf_authUserGrantRoleResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleAddResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authRoleAddRespOwnC_freeze (l : Loc) (c : AuthRoleAddRespC) (E : CoPset) :
    (pbAuthRoleAddRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthRoleAddRespC (GF := GF)).data.roC l c := by
  show authRoleAddRespOwnC l c ⊢ |={E}=> authRoleAddRespRoC l c
  unfold authRoleAddRespOwnC authRoleAddRespOwnP authRoleAddRespRoC authRoleAddRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleAddResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthRoleAddResponse.ty) c.uf
        rw [pbSchemaOf_authRoleAddResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleGrantPermissionResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authRoleGrantPermissionRespOwnC_freeze (l : Loc) (c : AuthRoleGrantPermissionRespC) (E : CoPset) :
    (pbAuthRoleGrantPermissionRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthRoleGrantPermissionRespC (GF := GF)).data.roC l c := by
  show authRoleGrantPermissionRespOwnC l c ⊢ |={E}=> authRoleGrantPermissionRespRoC l c
  unfold authRoleGrantPermissionRespOwnC authRoleGrantPermissionRespOwnP authRoleGrantPermissionRespRoC authRoleGrantPermissionRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleGrantPermissionResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthRoleGrantPermissionResponse.ty) c.uf
        rw [pbSchemaOf_authRoleGrantPermissionResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthEnableResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authEnableRespOwnC_freeze (l : Loc) (c : AuthEnableRespC) (E : CoPset) :
    (pbAuthEnableRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthEnableRespC (GF := GF)).data.roC l c := by
  show authEnableRespOwnC l c ⊢ |={E}=> authEnableRespRoC l c
  unfold authEnableRespOwnC authEnableRespOwnP authEnableRespRoC authEnableRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod pbMsg_alloc_frac etcdserverpb.AuthEnableResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthEnableResponse.ty) c.uf
        rw [pbSchemaOf_authEnableResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 Hh
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthenticateResponse` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authenticateRespOwnC_freeze (l : Loc) (c : AuthenticateRespC) (E : CoPset) :
    (pbAuthenticateRespO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthenticateRespC (GF := GF)).data.roC l c := by
  show authenticateRespOwnC l c ⊢ |={E}=> authenticateRespRoC l c
  unfold authenticateRespOwnC authenticateRespOwnP authenticateRespRoC authenticateRespSubs
  iintro ⟨%sc, %ph, %v, Hl, %Hv, Hh, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ph', tk, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, hu0⟩ := Hv
  subst h1 h2 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Token with #F2
  imod pbMsg_alloc_frac etcdserverpb.AuthenticateResponse l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthenticateResponse.ty) c.uf
        rw [pbSchemaOf_authenticateResp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hh]
  · iexists ph'
    iframe F1 F2 Hh
  iframe Hpb
  ipureintro; exact hu0

end freeze

end EtcdPb
end EtcdGrove
end Perennial

/-
**`proto.Size` of the replies `dispatch`'s deferred warnings size** (#81 s8r2, F1's fix, coordinator-E #81
7430111726): the `txn.sizeOk` facts the callers of `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` lend,
one per reply type, from the proved `PbModelSize` triples (no trust: `proto.Size` is translated over the
model, `Size` → `modelOf` → `PbModelSize(false)`, as `proto.SizePb.wp_proof`).

- `sizeOk_of_modelSize`: generic, from a `PbModelSize(false)` triple of a `*T` lending `P`.
- The replies whose header the gRPC layer's `header.fill` writes later (`Put`, `DeleteRange`, `Range`,
  `Txn`, `Compaction`, `LeaseGrant`, `LeaseRevoke`): lending the reply with its header lent (`xLent`), from
  the type's `PbModelSize.specHdrLent`.
- A frozen reply of a `PbCodecOk` type (the admin replies, `Authenticate`): from `proto.SizePb.spec`,
  lending nothing (`roC` is persistent).

Each takes the size triple it uses as a hypothesis (defs tier: the linking modules pass the proofs).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp
public import Spec.google_golang_org.protobuf.proto.SizePb
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace txn

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

/-- **`modelOf(m)` of a `*T` whose type has the generated methods** (`modelOf.wp_proofPb` at a bare type). -/
theorem proto.modelOf.wp_proofTy (T : go.GoType)
    (h : go.typeSetContains (go.GoType.PointerType T)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true) (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }}
      (App (Val (@! google_golang_org.protobuf.proto.modelOf))
        (Val #(interface.mkOk (go.GoType.PointerType T) #l)))
    {{ RET #(interface.mkOk (go.GoType.PointerType T) #l); True }} := by
  wp_start as #Hinit
  wp_auto
  simp only [h, ↓reduceIte]
  wp_auto
  iapply HΦ
  itrivial

/-- **`proto.Size` of a `*T` from its `PbModelSize(false)` triple lending `P`**, as a triple. -/
theorem proto.Size.wp_proofOfModelSize (T : go.GoType)
    (hty : go.typeSetContains (go.GoType.PointerType T)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true) (l : Loc) (P : IProp GF)
    (φ : w64 → Prop)
    (hS : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ P }}
      (App (Val (l @!! go.GoType.PointerType T @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; ⌜φ n⌝ ∗ P }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ P }}
      (App (Val (@! google_golang_org.protobuf.proto.Size))
        (Val #(interface.mkOk (go.GoType.PointerType T) #l)))
    {{ (n : w64), RET #n; P }} := by
  wp_start as HP
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (proto.modelOf.wp_proofTy T hty l)
  wp_apply hS $$ [$Hat $HP] as %n ⟨-, HP⟩
  iapply HΦ $$ HP

/-- **`proto.Size` of a `*T` from its `PbModelSize(false)` triple lending `P`.** -/
theorem sizeOk_of_modelSize (T : go.GoType)
    (hty : go.typeSetContains (go.GoType.PointerType T)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true) (l : Loc) (P : IProp GF)
    (φ : w64 → Prop)
    (hS : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ P }}
      (App (Val (l @!! go.GoType.PointerType T @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; ⌜φ n⌝ ∗ P }}) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType T) #l) P := by
  iunfold sizeOk
  iintro !> %Φ !> HP HΦ
  wp_apply (proto.Size.wp_proofOfModelSize T hty l P φ hS) $$ HP as %n HP
  iapply HΦ $$ HP

/-- **A frozen reply of a `PbCodecOk` type** (`proto.SizePb.spec`): lending nothing. -/
theorem sizeOk_roC (hSz : proto.SizePb.spec (GF := GF) (hG := hG)) (I : PbTypeC GF) (hI : PbCodecOk I)
    (l : Loc) (c : I.data.C) :
    I.data.roC l c ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType I.data.ty) #l) iprop(True) := by
  iintro #Hro
  iunfold sizeOk
  iintro !> %Φ !> ⟨#Hpkg, -⟩ HΦ
  wp_apply (hSz I hI l c) $$ [$Hpkg $Hro] as %n -
  iapply HΦ $$ []
  itrivial

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `*PutResponse`, its header lent. -/
theorem sizeOk_putRespLent (hS : PutResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (l : Loc) (dqI dqR : DFrac) (c : PutRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.PutResponse.ty) #l)
      (putRespLent l dqI dqR c) :=
  sizeOk_of_modelSize _ (by go_type_set) l _ _ (hS l c dqI dqR)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `*DeleteRangeResponse`, its header lent. -/
theorem sizeOk_delRangeRespLent (hS : DeleteRangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (l : Loc) (dqI dqR : DFrac) (c : DelRangeRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty) #l)
      (delRangeRespLent l dqI dqR c) :=
  sizeOk_of_modelSize _ (by go_type_set) l _ _ (hS l c dqI dqR)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `*RangeResponse`, its header lent. -/
theorem sizeOk_rangeRespLent (hS : RangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (l : Loc) (dqI dqR : DFrac) (c : RangeRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #l)
      (rangeRespLent l dqI dqR c) :=
  sizeOk_of_modelSize _ (by go_type_set) l _ _ (hS l c dqI dqR)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `*TxnResponse`, its header lent. -/
theorem sizeOk_txnRespLent (hS : TxnResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (l : Loc) (dqI dqR : DFrac) (t : TxnRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #l)
      (txnRespLent l dqI dqR t) :=
  sizeOk_of_modelSize _ (by go_type_set) l _ _ (hS l t dqI dqR)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **An owned `*AlarmResponse`** (#98 Alarm GET, 2026-12-19: an Alarm `GET`'s reply), lending it whole
(`PbModelSize(false)` over the owned message, `specOwned`). -/
theorem sizeOk_alarmRespOwn (hS : AlarmResponse.PbModelSize.specOwned (GF := GF) (hG := hG))
    (l : Loc) (c : AlarmRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmResponse.ty) #l)
      (alarmRespOwnC l c) := by
  refine sizeOk_of_modelSize _ (by go_type_set) l _ (fun _ => True) ?_
  iintro %Φ ⟨#Hat, Hown⟩ HΦ
  iunfold alarmRespOwnC at Hown
  icases Hown with ⟨%sc, %ph, %ss, %ps, Hown⟩
  have h := hS l c sc ph ss ps false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  iapply h $$ [Hown]
  · iframe Hown; iframe #
  inext
  iintro %n ⟨%sc', Hown, -, -⟩
  iapply HΦ
  isplitr
  · ipureintro; trivial
  iunfold alarmRespOwnC
  iexists sc', ph, ss, ps
  iexact Hown

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `*CompactionResponse`, its header lent. -/
theorem sizeOk_compactRespLent (hS : CompactionResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (l : Loc) (dqI dqR : DFrac) (c : CompactRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.CompactionResponse.ty) #l)
      (compactRespLent l dqI dqR c) :=
  sizeOk_of_modelSize _ (by go_type_set) l _ _ (hS l c dqI dqR)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `*LeaseGrantResponse`, its header lent. -/
theorem sizeOk_leaseGrantRespLent (hS : LeaseGrantResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (l : Loc) (dqI dqR : DFrac) (c : LeaseGrantRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseGrantResponse.ty) #l)
      (leaseGrantRespLent l dqI dqR c) :=
  sizeOk_of_modelSize _ (by go_type_set) l _ _ (hS l c dqI dqR)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `*LeaseRevokeResponse`, its header lent. -/
theorem sizeOk_leaseRevokeRespLent (hS : LeaseRevokeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (l : Loc) (dqI dqR : DFrac) (c : LeaseRevokeRespC) :
    ⊢ sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty) #l)
      (leaseRevokeRespLent l dqI dqR c) :=
  sizeOk_of_modelSize _ (by go_type_set) l _ _ (hS l c dqI dqR)

end lemmas

end txn
end EtcdGrove
end Perennial

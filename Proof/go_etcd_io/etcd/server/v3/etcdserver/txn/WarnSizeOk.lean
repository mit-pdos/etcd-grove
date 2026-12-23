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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ReplyRt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnPartRt
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp
public import Spec.google_golang_org.protobuf.proto.SizePb
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSizePart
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
/-- **A put request** (`putRequestIs`, its hidden cells in protobuf's invariant): lending nothing. -/
theorem sizeOk_putReq (hS : PutRequest.PbModelSize.specShared (GF := GF) (hG := hG)) (p : Loc) (o : OpFull) :
    putRequestIs p o ⊢
      sizeOk (GF := GF) (interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #p) iprop(True) := by
  have hS' : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ putRequestIs p o }}
      (App (Val (p @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; ⌜True⌝ ∗ putRequestIs p o }} := by
    iintro %Φ ⟨#Hat, #Hp⟩ HΦ
    ihave #Hp' := Hp
    iunfold putRequestIs at Hp'
    icases Hp' with ⟨%Hnn, %ksl, %vsl, %k, %v, %lease, %pk, %iv, %il, #HK, #Hk, #HV, #Hv, #HL, #HP,
      #HIV, #HIL, ⟨%u, ⟨%γ, #Hinv⟩, #HU⟩, -, -⟩
    iunfold pbUfRo at HU
    wp_apply (hS p ⟨k, v, lease, pk, iv, il, u⟩ γ) $$ [] as %n -
    · isplitr
      · ipureintro; exact Hnn
      isplitr
      · iunfold putReqCells
        iunfold putReqFields
        iexists ksl, vsl
        iframe HK HV HL HP HIV HIL Hk Hv
      iframe HU Hinv
    iapply HΦ
    iframe Hp
  iintro #Hp
  iunfold sizeOk
  iintro !> %Φ !> ⟨#Hpkg, -⟩ HΦ
  wp_apply (proto.Size.wp_proofOfModelSize _ (by go_type_set) p _ _ hS') $$ [$Hpkg $Hp] as %n -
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

/-- **A range's reply** (the shared view and its runtime cells), lending its header's owned ids. -/
theorem sizeOk_rangeRespRt (hS : RangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG))
    (resp : Loc) (rev : w64) (kvs : List EtcdKv) (more : Bool) (count : w64) :
    rangeResponseIs (GF := GF) resp rev kvs more count ∗ txn.rangeRespRt resp ⊢
      sizeOk (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #resp)
        (respHdrOwn (resp.[etcdserverpb.RangeResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt⟩
  iunfold sizeOk
  iintro !> %Φ !> ⟨#Hp, Hown⟩ HΦ
  ihave ⟨%c, Hl, Hback⟩ := txn.rangeRespRt_lent resp rev kvs more count $$ [Hown]
  · iframe Hv Hrt Hown
  ihave #Hsz := sizeOk_rangeRespLent hS resp (DFrac.own 1) DFrac.discard c
  iunfold sizeOk at Hsz
  wp_apply Hsz $$ [$Hp $Hl] as %n Hl
  iapply HΦ
  iapply Hback $$ Hl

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

/-- **A transaction's reply** (the shared view and its runtime cells), lending its header's owned ids. -/
theorem sizeOk_txnRespRt (hS : TxnResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG)) (skip : Bool) (rv : w64)
    (s : List EtcdKv) (resp : Loc) (rev : w64) (t : TxnModel) (ok : Bool) (rs : List TxnOpResult) :
    txnResponseIs (GF := GF) skip rv s resp rev t ok rs ∗ txn.txnRespRt resp ⊢
      sizeOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #resp)
        (respHdrOwn (resp.[etcdserverpb.TxnResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt⟩
  iunfold sizeOk
  iintro !> %Φ !> ⟨#Hp, Hown⟩ HΦ
  ihave ⟨%c, Hl, Hback⟩ := txn.txnRespRt_lent skip rv s resp rev t ok rs $$ [Hown]
  · iframe Hv Hrt Hown
  ihave #Hsz := sizeOk_txnRespLent hS resp (DFrac.own 1) DFrac.discard c
  iunfold sizeOk at Hsz
  wp_apply Hsz $$ [$Hp $Hl] as %n Hl
  iapply HΦ
  iapply Hback $$ Hl

/-- **A partly filled read-only transaction reply** (the context done during a range), lending its header's owned
ids. -/
theorem sizeOk_txnRespPart (hS : TxnResponse.PbModelSize.specPart (GF := GF) (hG := hG)) (resp : Loc) :
    roTxnRespRd (GF := GF) resp ∗ txn.txnRespPartRt resp ⊢
      sizeOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #resp)
        (respHdrOwn (resp.[etcdserverpb.TxnResponse, go!"Header"])) := by
  iintro ⟨#Hv, #Hrt⟩
  iunfold sizeOk
  iintro !> %Φ !> ⟨#Hp, Hown⟩ HΦ
  ihave ⟨%c, Hl, Hback⟩ := txn.txnRespPartRt_lent resp $$ [Hown]
  · iframe Hv Hrt Hown
  have hS' : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ txnRespPart resp c }}
      (App (Val (resp @!! go.GoType.PointerType etcdserverpb.TxnResponse.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; ⌜True⌝ ∗ txnRespPart resp c }} := by
    iintro %Ψ ⟨#Hat, Hl⟩ HΨ
    wp_apply (hS resp c) $$ [Hl] as %n Hl
    · iframe Hl
    iapply HΨ
    iframe Hl
  wp_apply (proto.Size.wp_proofOfModelSize _ (by go_type_set) resp _ _ hS') $$ [$Hp $Hl] as %n Hl
  iapply HΦ
  iapply Hback $$ Hl

end lemmas

end txn
end EtcdGrove
end Perennial

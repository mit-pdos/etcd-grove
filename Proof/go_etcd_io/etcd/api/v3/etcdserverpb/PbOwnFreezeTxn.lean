/-
**The freeze laws of `etcdserverpb`'s owned requests with sub-messages** (#37 for grpc's #81 K-a S6, the list
extended in #81 7422283723; 2026-12-04, pb37-h-frz; as `PbOwnFreezeReq.lean`'s): `TxnRequest` (its `Compare`s and
`RequestOp`s already frozen in its `ownC`), `RequestOp` (its member frozen, `reqOpURo`), `Compare` (its oneof held at
some fractions, frozen by `cmpTUAt_persistAny`), `AuthUserAddRequest` (its `UserAddOptions` frozen) and
`AuthRoleGrantPermissionRequest` (its `Permission` frozen). In a module of its own, as the others.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompare
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequest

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
/-- **A `Compare`'s oneof at any fractions, frozen** (`cmpTUAt_persist`, which takes it at `1`, at any `dq`, `db`:
an owned `Compare`'s oneof is held at some fractions, `cmpOwnV`). -/
theorem cmpTUAt_persistAny (iv : GoInterface) (dq db : DFrac) (t : Option CmpTU) :
    cmpTUAt (GF := GF) iv dq db t ⊢ |==> cmpTUAt iv DFrac.discard DFrac.discard t := by
  rcases t with _ | (v | v | v | bs | v) <;> unfold cmpTUAt
  · iintro H; imodintro; iexact H
  all_goals first
    | (iintro ⟨%p, %h, H⟩
       imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H with #H
       imodintro; iexists p; iframe H; ipureintro; exact h)
    | (iintro ⟨%p, %sv, %h, H, HB⟩
       imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ H with #H
       imod ownSlice_persist _ _ _ $$ HB with #HB
       imodintro; iexists p, sv; iframe H HB; ipureintro; exact h)

open Iris.ProofMode in
/-- **An owned `Compare` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem cmpOwnC_freeze (l : Loc) (c : CmpC) (E : CoPset) :
    (pbCmpO (GF := GF)).ownC l c ⊢ |={E}=> (pbCmpC (GF := GF)).data.roC l c := by
  show cmpOwnC l c ⊢ |={E}=> cmpRoC l c
  unfold cmpOwnC cmpOwnAt cmpOwnV cmpRoC cmpCells cmpFields
  iintro ⟨%sc, %v, Hl, ⟨⟨%dk, Hk⟩, ⟨%dr, Hr⟩, ⟨%du, HUs⟩, ⟨%dt, %db, Ht⟩, %Hv⟩, -⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, rs, tg, s3, iu, s4, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Result with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Target with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TargetUnion with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F5
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod (cmpTUAt_persistAny iu dt db c.targetUnion) $$ Ht with #Ht
  imod pbMsg_alloc_frac etcdserverpb.Compare l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.Compare.ty) c.uf
        rw [pbSchemaOf_cmp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  · iexists s3, s4, iu
    iframe F1 F2 F3 F4 F5 Hk Hr Ht
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **A decoded `Compare` freezes, its empty `bytes` fields `nil`** (`PbModelC`'s `decC` to its `roC` and
`cmpBytesNil`, any mask: what a server reads off a compare it decoded). -/
theorem cmpDecC_freeze (l : Loc) (c : CmpC) (E : CoPset) :
    (pbCmpC (GF := GF)).data.decC l c ⊢ |={E}=> (pbCmpC (GF := GF)).data.roC l c ∗ cmpBytesNil l c := by
  show cmpDecC l c ⊢ |={E}=> cmpRoC l c ∗ cmpBytesNil l c
  unfold cmpDecC cmpOwnV cmpRoC cmpCells cmpFields cmpBytesNil cmpNilV
  iintro ⟨%v, Hl, ⟨⟨%dk, Hk⟩, ⟨%dr, Hr⟩, ⟨%du, HUs⟩, ⟨%dt, %db, Ht⟩, %Hv⟩, %Hn⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, rs, tg, s3, iu, s4, us, sc'⟩
  simp only at Hv Hn
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Result with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Target with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Key with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ TargetUnion with #F4
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ RangeEnd with #F5
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hr with #Hr
  imod (cmpTUAt_persistAny iu dt db c.targetUnion) $$ Ht with #Ht
  imod pbMsg_alloc_frac etcdserverpb.Compare l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.Compare.ty) c.uf
        rw [pbSchemaOf_cmp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · isplitr
    · ipureintro; exact Hl0
    isplitr
    · iexists s3, s4, iu
      iframe F1 F2 F3 F4 F5 Hk Hr Ht
    iframe Hpb
    ipureintro; exact hu0
  iexists s3, s4
  iframe F3 F5
  ipureintro; exact Hn

open Iris.ProofMode in
/-- **An owned `RequestOp` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem reqOpOwnC_freeze (l : Loc) (c : ReqOpC) (E : CoPset) :
    (pbReqOpO (GF := GF)).ownC l c ⊢ |={E}=> (pbReqOpC (GF := GF)).data.roC l c := by
  show reqOpOwnC l c ⊢ |={E}=> reqOpRoC l c
  rw [reqOpRoC_eq]
  unfold reqOpOwnC reqOpOwnP reqOpSubs
  iintro ⟨%sc, %iv, %v, Hl, %Hv, Hr, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, iv', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, hu0⟩ := Hv
  subst h1 h2
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Request with #F1
  imod pbMsg_alloc_frac etcdserverpb.RequestOp l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.RequestOp.ty) c.uf
        rw [pbSchemaOf_reqOp]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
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
/-- **An owned `TxnRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem txnReqOwnC_freeze (l : Loc) (t : TxnReqC) (E : CoPset) :
    (pbTxnReqO (GF := GF)).ownC l t ⊢ |={E}=> (pbTxnReqC (GF := GF)).data.roC l t := by
  show txnReqOwnC l t ⊢ |={E}=> txnReqRoC l t
  rw [txnReqRoC_eq]
  unfold txnReqOwnC txnReqOwnP txnReqSubs
  iintro ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, %v, Hl, %Hv, ⟨%d1, Hp1⟩, Hc, ⟨%d2, Hp2⟩, Hs, ⟨%d3, Hp3⟩, Hf, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1', s2', s3', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Compare with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Success with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Failure with #F3
  imod ownSlice_persist _ _ _ $$ Hp1 with #Hp1
  imod ownSlice_persist _ _ _ $$ Hp2 with #Hp2
  imod ownSlice_persist _ _ _ $$ Hp3 with #Hp3
  imod pbMsg_alloc_frac etcdserverpb.TxnRequest l st _ us t.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.TxnRequest.ty) t.uf
        rw [pbSchemaOf_txnReq]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hc Hs Hf]
  · isplitl [Hc]
    · iexists s1', ps1
      iframe F1 Hp1 Hc
    isplitl [Hs]
    · iexists s2', ps2
      iframe F2 Hp2 Hs
    iexists s3', ps3
    iframe F3 Hp3 Hf
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **A decoded `TxnRequest` freezes, every empty `Key` and `RangeEnd` in it `nil`** (`PbModelC`'s `decC` to its
`roC` and `txnReqBytesNil`, any mask: what a server reads off a transaction it decoded). -/
theorem txnReqDecC_freeze (l : Loc) (t : TxnReqC) (E : CoPset) :
    (pbTxnReqC (GF := GF)).data.decC l t ⊢ |={E}=> (pbTxnReqC (GF := GF)).data.roC l t ∗ txnReqBytesNil l t := by
  show txnReqDecC l t ⊢ |={E}=> txnReqRoC l t ∗ txnReqBytesNil l t
  rw [txnReqRoC_eq, txnReqBytesNil_eq]
  unfold txnReqDecC txnReqOwnP txnReqSubs
  iintro ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, ⟨%v, Hl, %Hv, ⟨%d1, Hp1⟩, Hc, ⟨%d2, Hp2⟩, Hs, ⟨%d3, Hp3⟩, Hf, %du, HUs⟩,
    #N1, #N2, #N3⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, s1', s2', s3', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Compare with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Success with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Failure with #F3
  imod ownSlice_persist _ _ _ $$ Hp1 with #Hp1
  imod ownSlice_persist _ _ _ $$ Hp2 with #Hp2
  imod ownSlice_persist _ _ _ $$ Hp3 with #Hp3
  imod pbMsg_alloc_frac etcdserverpb.TxnRequest l st _ us t.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.TxnRequest.ty) t.uf
        rw [pbSchemaOf_txnReq]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitl
  · isplitr
    · ipureintro; exact Hl0
    isplitl [Hc Hs Hf]
    · isplitl [Hc]
      · iexists s1', ps1
        iframe F1 Hp1 Hc
      isplitl [Hs]
      · iexists s2', ps2
        iframe F2 Hp2 Hs
      iexists s3', ps3
      iframe F3 Hp3 Hf
    iframe Hpb
    ipureintro; exact hu0
  isplitr
  · iexists s1', ps1
    iframe F1 Hp1 N1
  isplitr
  · iexists s2', ps2
    iframe F2 Hp2 N2
  iexists s3', ps3
  iframe F3 Hp3 N3

open Iris.ProofMode in
/-- **An owned `AuthUserAddRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authUserAddReqOwnC_freeze (l : Loc) (c : AuthUserAddReqC) (E : CoPset) :
    (pbAuthUserAddReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthUserAddReqC (GF := GF)).data.roC l c := by
  show authUserAddReqOwnC l c ⊢ |={E}=> authUserAddReqRoC l c
  unfold authUserAddReqOwnC authUserAddReqOwnP authUserAddReqRoC authUserAddReqSubs
  iintro ⟨%sc, %po, %v, Hl, %Hv, Ho, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, n, p, po', hp, us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, h5, hu0⟩ := Hv
  subst h1 h2 h3 h4 h5
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Password with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Options with #F3
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ HashedPassword with #F4
  imod pbMsg_alloc_frac etcdserverpb.AuthUserAddRequest l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthUserAddRequest.ty) c.uf
        rw [pbSchemaOf_authUserAddReq]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Ho]
  · iexists po'
    iframe F1 F2 F3 F4 Ho
  iframe Hpb
  ipureintro; exact hu0

open Iris.ProofMode in
/-- **An owned `AuthRoleGrantPermissionRequest` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem authRoleGrantPermissionReqOwnC_freeze (l : Loc) (c : AuthRoleGrantPermissionReqC) (E : CoPset) :
    (pbAuthRoleGrantPermissionReqO (GF := GF)).ownC l c ⊢ |={E}=> (pbAuthRoleGrantPermissionReqC (GF := GF)).data.roC l c := by
  show authRoleGrantPermissionReqOwnC l c ⊢ |={E}=> authRoleGrantPermissionReqRoC l c
  unfold authRoleGrantPermissionReqOwnC authRoleGrantPermissionReqOwnP authRoleGrantPermissionReqRoC authRoleGrantPermissionReqSubs
  iintro ⟨%sc, %po, %v, Hl, %Hv, Ho, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, n, po', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, hu0⟩ := Hv
  subst h1 h2 h3
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Name with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Perm with #F2
  imod pbMsg_alloc_frac etcdserverpb.AuthRoleGrantPermissionRequest l st _ us c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.AuthRoleGrantPermissionRequest.ty) c.uf
        rw [pbSchemaOf_authRoleGrantPermissionReq]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Ho]
  · iexists po'
    iframe F1 F2 Ho
  iframe Hpb
  ipureintro; exact hu0

end freeze

end EtcdPb
end EtcdGrove
end Perennial

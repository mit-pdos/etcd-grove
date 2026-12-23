/-
**The request a proposer hands to raft, owned** (2026-12-23, #91: `proto.MarshalIRR`'s premise is the codec's
frozen message): `irrReqOwn p rq` is the codec's owned `*pb.InternalRaftRequest` (`EtcdPb.irrOwnC`: the struct,
its hidden cells included, its sub-messages frozen) whose content reads as the model `rq`, but for its `Header`,
any pointer. The server's methods build it from a literal (`irrReqOwn_lit`), `processInternalRaftRequestOnce` sets
the header (`irrReqOwn_header`: the whole message, `irrReqFull`) and freezes it (`irrReqFull_freeze`) for `proto.Marshal`. Until then the predicate was `irrNoHdrIs`: read-only
exported fields, and no message's hidden cells, which `Marshal` writes.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqSize
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqFrozen
public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Spec.google_golang_org.protobuf.proto.MarshalIRR

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable {W : SubW}

set_option maxHeartbeats 4000000 in
/-- **An owned request frozen**: its cells read-only, its hidden cells into protobuf's invariant. -/
theorem irrOwnC_freeze (E : CoPset) (l : Loc) (c : IrrC) : irrOwnC (GF := GF) l c ⊢ |={E}=> irrRoC l c := by
  unfold irrOwnC irrOwnP irrRoC irrSubs irrOptsRo
  iintro ⟨%v, Hl, %Hv, ⟨#O0, #O1, #O2, #O3, #O4, #O5, #O6, #O7, #O8, #O9, #O10, #O11, #O12, #O13, #O14, #O15, #O16, #O17, #O18, #O19, #O20, #O21, #O22, #O23, #O24, #O25, #O26, #O27, #O28, #O29, #O30, #O31⟩, ⟨%du, HUs⟩⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨h1, h2, hu⟩ := Hv
  rw [← h1, ← h2]
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #FID
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LeaseRevokeClaim with #FLeaseRevokeClaim
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Range with #FRange
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Put with #FPut
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ DeleteRange with #FDeleteRange
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Txn with #FTxn
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Compaction with #FCompaction
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LeaseGrant with #FLeaseGrant
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LeaseRevoke with #FLeaseRevoke
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Alarm with #FAlarm
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LeaseCheckpoint with #FLeaseCheckpoint
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Header with #FHeader
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthEnable with #FAuthEnable
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthDisable with #FAuthDisable
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Authenticate with #FAuthenticate
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthStatus with #FAuthStatus
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthUserAdd with #FAuthUserAdd
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthUserDelete with #FAuthUserDelete
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthUserGet with #FAuthUserGet
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthUserChangePassword with #FAuthUserChangePassword
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthUserGrantRole with #FAuthUserGrantRole
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthUserRevokeRole with #FAuthUserRevokeRole
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthUserList with #FAuthUserList
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthRoleList with #FAuthRoleList
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthRoleAdd with #FAuthRoleAdd
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthRoleDelete with #FAuthRoleDelete
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthRoleGet with #FAuthRoleGet
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthRoleGrantPermission with #FAuthRoleGrantPermission
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ AuthRoleRevokePermission with #FAuthRoleRevokePermission
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClusterVersionSet with #FClusterVersionSet
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ClusterMemberAttrSet with #FClusterMemberAttrSet
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ DowngradeInfoSet with #FDowngradeInfoSet
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ DowngradeVersionTest with #FDowngradeVersionTest
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LeasePrimary with #FLeasePrimary
  imod pbMsg_alloc_frac etcdserverpb.InternalRaftRequest l _ _ _ c.uf du E
    (by show ufWire (pbSchemaOf etcdserverpb.InternalRaftRequest.ty) c.uf
        rw [pbSchemaOf_irr]; exact ufWire_nilSchema hu) $$ [state sizeCache unknownFields HUs] with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitr
  ·
    isplitr
    · iexact FID
    isplitr
    · iexists _; iframe FRange; iexact O0
    isplitr
    · iexists _; iframe FPut; iexact O1
    isplitr
    · iexists _; iframe FDeleteRange; iexact O2
    isplitr
    · iexists _; iframe FTxn; iexact O3
    isplitr
    · iexists _; iframe FCompaction; iexact O4
    isplitr
    · iexists _; iframe FLeaseGrant; iexact O5
    isplitr
    · iexists _; iframe FLeaseRevoke; iexact O6
    isplitr
    · iexists _; iframe FAlarm; iexact O7
    isplitr
    · iexists _; iframe FLeaseCheckpoint; iexact O8
    isplitr
    · iexists _; iframe FHeader; iexact O9
    isplitr
    · iexists _; iframe FAuthEnable; iexact O10
    isplitr
    · iexists _; iframe FAuthDisable; iexact O11
    isplitr
    · iexists _; iframe FAuthenticate; iexact O12
    isplitr
    · iexists _; iframe FAuthStatus; iexact O13
    isplitr
    · iexists _; iframe FAuthUserAdd; iexact O14
    isplitr
    · iexists _; iframe FAuthUserDelete; iexact O15
    isplitr
    · iexists _; iframe FAuthUserGet; iexact O16
    isplitr
    · iexists _; iframe FAuthUserChangePassword; iexact O17
    isplitr
    · iexists _; iframe FAuthUserGrantRole; iexact O18
    isplitr
    · iexists _; iframe FAuthUserRevokeRole; iexact O19
    isplitr
    · iexists _; iframe FAuthUserList; iexact O20
    isplitr
    · iexists _; iframe FAuthRoleList; iexact O21
    isplitr
    · iexists _; iframe FAuthRoleAdd; iexact O22
    isplitr
    · iexists _; iframe FAuthRoleDelete; iexact O23
    isplitr
    · iexists _; iframe FAuthRoleGet; iexact O24
    isplitr
    · iexists _; iframe FAuthRoleGrantPermission; iexact O25
    isplitr
    · iexists _; iframe FAuthRoleRevokePermission; iexact O26
    isplitr
    · iexists _; iframe FClusterVersionSet; iexact O27
    isplitr
    · iexists _; iframe FClusterMemberAttrSet; iexact O28
    isplitr
    · iexists _; iframe FDowngradeInfoSet; iexact O29
    isplitr
    · iexists _; iframe FDowngradeVersionTest; iexact O30
    isplitr
    · iexact FLeaseRevokeClaim
    iexists _; iframe FLeasePrimary; iexact O31
  isplitr
  · iexact Hpb
  ipureintro; exact hu

/-- **The whole `*pb.InternalRaftRequest` `p` holds `rq`, owned**, its header too, its encoding below `proto.Marshal`'s
`2 ^ 48` bytes: what `proto.Marshal` takes. -/
def irrReqFull (p : Loc) (rq : apply.IRRModel) : IProp GF :=
  iprop(∃ c : IrrC, ⌜apply.irrRepr c ∧ apply.irrOfC c = rq⌝ ∗ ⌜irrSize c < 2 ^ 48⌝ ∗ irrOwnC p c)

/-- **The `*pb.InternalRaftRequest` `p` holds `rq` but for its `Header`, owned** (see the file header): the codec's
owned message at a content without a header, the struct's `Header` any pointer (the proposer overwrites it). Its encoding leaves room for the header below
`proto.Marshal`'s bound (`irrSizeOk`; `reqSizeMax`'s docstring says what this excludes). -/
def irrReqOwn (p : Loc) (rq : apply.IRRModel) : IProp GF :=
  iprop(∃ (c : IrrC) (v : etcdserverpb.InternalRaftRequest),
    ⌜apply.irrRepr c ∧ apply.irrOfC c = { rq with header := none }⌝ ∗ ⌜irrSizeOk c⌝ ∗ p ↦ v ∗
    ⌜v.ID' = c.id ∧ v.LeaseRevokeClaim' = c.leaseRevokeClaim ∧ ufWire irrSchema c.uf⌝ ∗
    irrOptsRo { v with Header' := null } c ∗ (∃ du, v.unknownFields' ↦*{du} c.uf))

/-- **A literal holds the request** `rq` its fields' frozen messages say. -/
theorem irrReqOwn_lit (p : Loc) (c : IrrC) (v : etcdserverpb.InternalRaftRequest) (rq : apply.IRRModel)
    (hr : apply.irrRepr c) (hrq : apply.irrOfC c = rq) (hs : irrSizeOk c) :
    p ↦ v ∗ ⌜v.ID' = c.id ∧ v.LeaseRevokeClaim' = c.leaseRevokeClaim ∧ v.unknownFields' = slice.nil ∧ c.uf = []⌝ ∗
      irrOptsRo v c ⊢ irrReqOwn (GF := GF) p rq := by
  subst hrq
  unfold irrReqOwn irrOptsRo
  iintro ⟨Hp, %hv, ⟨#O0, #O1, #O2, #O3, #O4, #O5, #O6, #O7, #O8, -, #O10, #O11, #O12, #O13, #O14, #O15, #O16, #O17, #O18, #O19, #O20, #O21, #O22, #O23, #O24, #O25, #O26, #O27, #O28, #O29, #O30, #O31⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := hv
  iexists { c with header := none }, v
  iframe Hp O0 O1 O2 O3 O4 O5 O6 O7 O8 O10 O11 O12 O13 O14 O15 O16 O17 O18 O19 O20 O21 O22 O23 O24 O25 O26 O27 O28 O29 O30 O31
  isplitr
  · ipureintro; exact ⟨hr, rfl⟩
  isplitr
  · ipureintro; exact irrSizeOk_noHdr hs
  isplitr
  · ipureintro
    show _ ∧ _ ∧ ufWire irrSchema c.uf
    rw [h4]; exact ⟨h1, h2, ufWire_nil _⟩
  isplitr
  · simp only [optRo]; ipureintro; first | rfl | trivial
  iexists DFrac.own 1
  simp only [h3, h4]
  iapply ownSlice_nil

/-- A content whose keys, transaction, attributes and permission are absent is one the model holds. -/
theorem irrRepr_of_none {c : IrrC} (h1 : c.range = none) (h2 : c.put = none) (h3 : c.deleteRange = none)
    (h4 : c.txn = none) (h5 : c.clusterMemberAttrSet = none) (h6 : c.authRoleGrantPermission = none) :
    apply.irrRepr c := by
  unfold apply.irrRepr
  rw [h1, h2, h3, h4, h5, h6]
  exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩

/-- An optional sub-message's pointer is nil iff the content has none. -/
theorem optRo_isSome (S : SubO (GF := GF) W) (p : Loc) (o : Option W.C) :
    optRo S p o ⊢ ⌜o.isSome = !decide (p = null)⌝ := by
  cases o with
  | none => unfold optRo; iintro %h; ipureintro; simp [h]
  | some x =>
    unfold optRo
    iintro #H
    ihave %h := subO_roC_ne S p x $$ H
    ipureintro; simp [h]

theorem irrOHeader_roC_of (q : Loc) (x : ReqHeaderC) :
    reqHeaderRoC q x ⊢ optRo (irrOHeader (GF := GF)) q (some x) := BIBase.Entails.rfl

set_option maxHeartbeats 4000000 in
/-- **The fields the proposer uses**: `Authenticate`, nil iff the model has none, and `Header`, which it sets to a
frozen header; the request is then whole. -/
theorem irrReqOwn_header (p : Loc) (rq : apply.IRRModel) :
    irrReqOwn (GF := GF) p rq ⊢ ∃ la h0 : Loc,
      structFieldRef etcdserverpb.InternalRaftRequest go!"Authenticate" p ↦ la ∗
      ⌜la = null ↔ rq.authenticate = none⌝ ∗
      structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h0 ∗
      (∀ (h : Loc) (hc : ReqHeaderC), ⌜hdrSizeOk hc⌝ -∗ structFieldRef etcdserverpb.InternalRaftRequest go!"Authenticate" p ↦ la -∗
        structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦ h -∗ reqHeaderRoC h hc -∗
        irrReqFull p (apply.withHeader rq (apply.headerOfC hc))) := by
  unfold irrReqOwn irrReqFull irrOwnC irrOwnP irrOptsRo
  iintro ⟨%c, %v, %hc, %hs, Hl, %Hv, ⟨#O0, #O1, #O2, #O3, #O4, #O5, #O6, #O7, #O8, -, #O10, #O11, #O12, #O13, #O14, #O15, #O16, #O17, #O18, #O19, #O20, #O21, #O22, #O23, #O24, #O25, #O26, #O27, #O28, #O29, #O30, #O31⟩, HUs⟩
  obtain ⟨hr, hrq⟩ := hc
  ihave %ha : ⌜v.Authenticate' = null ↔ rq.authenticate = none⌝ $$ []
  · ihave %hh := optRo_isSome _ _ _ $$ O12
    ipureintro
    rw [show rq.authenticate = (apply.irrOfC c).authenticate by rw [hrq]]
    show _ ↔ (c.authenticate.map _) = none
    cases hc : c.authenticate with
    | none => rw [hc] at hh; simpa using hh
    | some x => rw [hc] at hh; simpa using hh
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  iStructNamed Hl
  iexists _, _
  iframe Authenticate Header
  isplitr
  · ipureintro; exact ha
  iintro %h %hd %hhd Authenticate Header #Hh
  iexists { c with header := some hd }
  isplitr
  · ipureintro
    refine ⟨hr, ?_⟩
    show ({ apply.irrOfC c with header := some (apply.headerOfC hd) } : apply.IRRModel) = _
    rw [hrq]; rfl
  isplitr
  · ipureintro; exact irrSize_header_lt hs hhd
  iexists { v with Header' := h }
  isplitr [HUs]
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  isplitr
  · ipureintro; exact Hv
  isplitr
  · iframe O0 O1 O2 O3 O4 O5 O6 O7 O8 O10 O11 O12 O13 O14 O15 O16 O17 O18 O19 O20 O21 O22 O23 O24 O25 O26 O27 O28 O29 O30 O31
    iapply irrOHeader_roC_of h hd $$ Hh
  iexact HUs

/-- **Which fields the struct `v` of the request `rq` sets**. -/
def irrPtrsOf (v : etcdserverpb.InternalRaftRequest) (rq : apply.IRRModel) : Prop :=
    rq.range.isSome = !decide (v.Range' = null) ∧
    rq.put.isSome = !decide (v.Put' = null) ∧
    rq.deleteRange.isSome = !decide (v.DeleteRange' = null) ∧
    rq.txn.isSome = !decide (v.Txn' = null) ∧
    rq.compaction.isSome = !decide (v.Compaction' = null) ∧
    rq.leaseGrant.isSome = !decide (v.LeaseGrant' = null) ∧
    rq.leaseRevoke.isSome = !decide (v.LeaseRevoke' = null) ∧
    rq.alarm.isSome = !decide (v.Alarm' = null) ∧
    rq.leaseCheckpoint.isSome = !decide (v.LeaseCheckpoint' = null) ∧
    rq.authEnable = !decide (v.AuthEnable' = null) ∧
    rq.authDisable = !decide (v.AuthDisable' = null) ∧
    rq.authStatus = !decide (v.AuthStatus' = null) ∧
    rq.authenticate.isSome = !decide (v.Authenticate' = null) ∧
    rq.authUserAdd.isSome = !decide (v.AuthUserAdd' = null) ∧
    rq.authUserDelete.isSome = !decide (v.AuthUserDelete' = null) ∧
    rq.authUserGet.isSome = !decide (v.AuthUserGet' = null) ∧
    rq.authUserChangePassword.isSome = !decide (v.AuthUserChangePassword' = null) ∧
    rq.authUserGrantRole.isSome = !decide (v.AuthUserGrantRole' = null) ∧
    rq.authUserRevokeRole.isSome = !decide (v.AuthUserRevokeRole' = null) ∧
    rq.authUserList = !decide (v.AuthUserList' = null) ∧
    rq.authRoleList = !decide (v.AuthRoleList' = null) ∧
    rq.authRoleAdd.isSome = !decide (v.AuthRoleAdd' = null) ∧
    rq.authRoleDelete.isSome = !decide (v.AuthRoleDelete' = null) ∧
    rq.authRoleGet.isSome = !decide (v.AuthRoleGet' = null) ∧
    rq.authRoleGrantPermission.isSome = !decide (v.AuthRoleGrantPermission' = null) ∧
    rq.authRoleRevokePermission.isSome = !decide (v.AuthRoleRevokePermission' = null) ∧
    rq.clusterVersionSet.isSome = !decide (v.ClusterVersionSet' = null) ∧
    rq.clusterMemberAttrSet.isSome = !decide (v.ClusterMemberAttrSet' = null) ∧
    rq.downgradeInfoSet.isSome = !decide (v.DowngradeInfoSet' = null) ∧
    rq.downgradeVersionTest = !decide (v.DowngradeVersionTest' = null)

theorem isSome_map_of {α β : Type} (f : α → β) {o : Option α} {b : Bool} (h : o.isSome = b) :
    (o.map f).isSome = b := by cases o <;> exact h

set_option maxHeartbeats 4000000 in
/-- The frozen sub-messages say which pointers are nil. -/
theorem irrOptsRo_ptrs (v : etcdserverpb.InternalRaftRequest) (c : IrrC) :
    irrOptsRo (GF := GF) v c ⊢ ⌜irrPtrsOf v (apply.irrOfC c)⌝ := by
  unfold irrOptsRo
  iintro ⟨#O0, #O1, #O2, #O3, #O4, #O5, #O6, #O7, #O8, #O9, #O10, #O11, #O12, #O13, #O14, #O15, #O16, #O17, #O18, #O19, #O20, #O21, #O22, #O23, #O24, #O25, #O26, #O27, #O28, #O29, #O30, #O31⟩
  ihave %e0 := optRo_isSome _ _ _ $$ O0
  ihave %e1 := optRo_isSome _ _ _ $$ O1
  ihave %e2 := optRo_isSome _ _ _ $$ O2
  ihave %e3 := optRo_isSome _ _ _ $$ O3
  ihave %e4 := optRo_isSome _ _ _ $$ O4
  ihave %e5 := optRo_isSome _ _ _ $$ O5
  ihave %e6 := optRo_isSome _ _ _ $$ O6
  ihave %e7 := optRo_isSome _ _ _ $$ O7
  ihave %e8 := optRo_isSome _ _ _ $$ O8
  ihave %e10 := optRo_isSome _ _ _ $$ O10
  ihave %e11 := optRo_isSome _ _ _ $$ O11
  ihave %e13 := optRo_isSome _ _ _ $$ O13
  ihave %e12 := optRo_isSome _ _ _ $$ O12
  ihave %e14 := optRo_isSome _ _ _ $$ O14
  ihave %e15 := optRo_isSome _ _ _ $$ O15
  ihave %e16 := optRo_isSome _ _ _ $$ O16
  ihave %e17 := optRo_isSome _ _ _ $$ O17
  ihave %e18 := optRo_isSome _ _ _ $$ O18
  ihave %e19 := optRo_isSome _ _ _ $$ O19
  ihave %e20 := optRo_isSome _ _ _ $$ O20
  ihave %e21 := optRo_isSome _ _ _ $$ O21
  ihave %e22 := optRo_isSome _ _ _ $$ O22
  ihave %e23 := optRo_isSome _ _ _ $$ O23
  ihave %e24 := optRo_isSome _ _ _ $$ O24
  ihave %e25 := optRo_isSome _ _ _ $$ O25
  ihave %e26 := optRo_isSome _ _ _ $$ O26
  ihave %e27 := optRo_isSome _ _ _ $$ O27
  ihave %e28 := optRo_isSome _ _ _ $$ O28
  ihave %e29 := optRo_isSome _ _ _ $$ O29
  ihave %e30 := optRo_isSome _ _ _ $$ O30
  ipureintro
  unfold irrPtrsOf
  simp only [apply.irrOfC]
  exact ⟨isSome_map_of _ e0,
    isSome_map_of _ e1,
    isSome_map_of _ e2,
    isSome_map_of _ (isSome_map_of _ e3),
    isSome_map_of _ e4,
    isSome_map_of _ e5,
    isSome_map_of _ e6,
    isSome_map_of _ e7,
    isSome_map_of _ e8,
    e10,
    e11,
    e13,
    isSome_map_of _ e12,
    isSome_map_of _ e14,
    isSome_map_of _ e15,
    isSome_map_of _ e16,
    isSome_map_of _ e17,
    isSome_map_of _ e18,
    isSome_map_of _ e19,
    e20,
    e21,
    isSome_map_of _ e22,
    isSome_map_of _ e23,
    isSome_map_of _ e24,
    isSome_map_of _ e25,
    isSome_map_of _ e26,
    isSome_map_of _ e27,
    isSome_map_of _ e28,
    isSome_map_of _ e29,
    e30⟩

/-- **The request's struct, to read and give back.** -/
theorem irrReqOwn_struct (p : Loc) (rq : apply.IRRModel) :
    irrReqOwn (GF := GF) p rq ⊢ ∃ v : etcdserverpb.InternalRaftRequest,
      p ↦ v ∗ ⌜p ≠ null ∧ irrPtrsOf v rq⌝ ∗ (p ↦ v -∗ irrReqOwn p rq) := by
  unfold irrReqOwn
  iintro ⟨%c, %v, %hc, %hsz, Hl, %Hv, #Hos, HUs⟩
  ihave %hp := irrOptsRo_ptrs _ _ $$ Hos
  rw [hc.2] at hp
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  iexists v
  iframe Hl
  isplitr
  · ipureintro; exact ⟨Hnn, hp⟩
  iintro Hl
  iexists c, v
  iframe Hl Hos HUs
  ipureintro; exact ⟨hc, hsz, Hv⟩

/-- **The whole request's struct, to read and give back.** -/
theorem irrReqFull_struct (p : Loc) (rq : apply.IRRModel) :
    irrReqFull (GF := GF) p rq ⊢ ∃ v : etcdserverpb.InternalRaftRequest,
      p ↦ v ∗ ⌜p ≠ null ∧ irrPtrsOf v rq⌝ ∗ (p ↦ v -∗ irrReqFull p rq) := by
  unfold irrReqFull irrOwnC irrOwnP
  iintro ⟨%c, %hc, %hsz, %v, Hl, %Hv, #Hos, HUs⟩
  ihave %hp := irrOptsRo_ptrs _ _ $$ Hos
  rw [hc.2] at hp
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hnn⟩
  iexists v
  iframe Hl
  isplitr
  · ipureintro; exact ⟨Hnn, hp⟩
  iintro Hl
  iexists c
  isplitr
  · ipureintro; exact hc
  isplitr
  · ipureintro; exact hsz
  iexists v
  iframe Hl Hos HUs
  ipureintro; exact Hv

/-- **The request frozen for `proto.Marshal`.** -/
theorem irrReqFull_freeze (E : CoPset) (p : Loc) (rq : apply.IRRModel) :
    irrReqFull (GF := GF) p rq ⊢ |={E}=> ∃ c : IrrC, ⌜(apply.irrRepr c ∧ apply.irrOfC c = rq) ∧ irrSize c < 2 ^ 48⌝ ∗ irrRoC p c := by
  unfold irrReqFull
  iintro ⟨%c, %h, %hs, H⟩
  imod irrOwnC_freeze E p c $$ H with #H
  imodintro
  iexists c
  iframe H
  ipureintro; exact ⟨h, hs⟩

theorem irrOHeader_of_roC (q : Loc) (x : ReqHeaderC) :
    (irrOHeader (GF := GF)).roC q x ⊢ reqHeaderRoC q x := BIBase.Entails.rfl

/-- The frozen request's `ID` and its header's. -/
theorem irrRoC_ids (p : Loc) (c : IrrC) (i : w64) (h : apply.irrId (apply.irrOfC c) = some i) (h0 : c.id = W64 0) :
    irrRoC (GF := GF) p c ⊢ structFieldRef etcdserverpb.InternalRaftRequest go!"ID" p ↦□ (W64 0) ∗
      ∃ q : Loc, structFieldRef etcdserverpb.InternalRaftRequest go!"Header" p ↦□ q ∗
        structFieldRef etcdserverpb.RequestHeader go!"ID" q ↦□ i := by
  have h1 : ((c.header.map apply.headerOfC).map apply.HeaderModel.id) = some i := by
    unfold apply.irrId at h
    rw [if_neg (by show ¬ (c.id ≠ W64 0); simp [h0])] at h
    exact h
  have h2 : ∃ x : ReqHeaderC, c.header = some x ∧ x.id = i := by
    cases hc : c.header with
    | none => rw [hc] at h1; cases h1
    | some x => rw [hc] at h1; exact ⟨x, rfl, Option.some.inj h1⟩
  obtain ⟨x, hc, hx⟩ := h2
  · skip
    unfold irrRoC irrSubs
    rw [hc, h0]
    simp only [optRo]
    iintro ⟨-, ⟨#H0, -, -, -, -, -, -, -, -, -, ⟨%q, #Hq, Hh⟩, -⟩, -⟩
    iframe H0
    iexists q
    iframe Hq
    ihave #Hh' := irrOHeader_of_roC q x $$ Hh
    iunfold reqHeaderRoC at Hh'
    iunfold reqHeaderCells at Hh'
    iunfold reqHeaderFields at Hh'
    icases Hh' with ⟨-, ⟨#H1, -⟩, -⟩
    rw [← hx]
    iexact H1

/-- A fresh header the proposer filled in, frozen. -/
theorem reqHeader_freeze_lit (E : CoPset) (l : Loc) (v : etcdserverpb.RequestHeader) (i : w64)
    (hi : v.ID' = i) (hu : v.unknownFields' = slice.nil) :
    l ↦ v ⊢ |={E}=> reqHeaderRoC (GF := GF) l ⟨i, v.Username', v.AuthRevision', []⟩ := by
  iintro Hl
  iapply reqHeaderDecSt_freezeRo l _ (ufWire_nil _) E
  unfold reqHeaderDecSt
  iexists v
  iframe Hl
  isplitr
  · ipureintro; exact ⟨hi, rfl, rfl⟩
  rw [hu]
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

end defs

end EtcdGrove
end Perennial

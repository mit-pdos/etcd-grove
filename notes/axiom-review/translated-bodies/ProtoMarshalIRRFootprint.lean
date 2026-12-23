module
public import Proof.google_golang_org.protobuf.proto.MarshalIRRCore
public import Proof.google_golang_org.protobuf.proto.MarshalPbOwned
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
@[expose] public section
set_option linter.unusedSectionVars false
/-! The axiom `proto.MarshalIRR.coreOk` against the translated body: the precondition says nothing of the
size caches, which the body stores. The same program, from the same state (an owned empty
`InternalRaftRequest` whose cache holds 7): `proto.Marshal(r); r.sizeCache` returns 7 by the axiom (the
cache framed) and 1 by the body. -/
noncomputable section
namespace Perennial
namespace EtcdGrove
namespace protoIrrCheck
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.etcd.api.v3 EtcdPb
section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [go_etcd_io.etcd.api.v3.authpb.Assumptions]
variable [go_etcd_io.etcd.api.v3.membershippb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

abbrev prog (l : Loc) : Expr :=
  Seq (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #l)))
    (App (Val (GoInstruction (GoLoad go.int32)))
      (Val #(structFieldRef etcdserverpb.InternalRaftRequest go!"sizeCache" l)))

/-- An empty request, its size cache holding `7`. -/
def req0 : etcdserverpb.InternalRaftRequest :=
  ⟨zeroValDef, null, W64 0, null, null, null, null, null, null, null, null, null, W64 0, null, null, null, null, null, null,
    null, null, null, null, null, null, null, null, null, null, null, null, null, null, null, null, slice.nil, W32 7⟩

def st (l : Loc) : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ l ↦ req0)

theorem irrField_null (p : Loc) (f : GoString) (Q : Loc → IProp GF) (h : ⊢ Q null) :
    structFieldRef etcdserverpb.InternalRaftRequest f p ↦□ (null : Loc) ⊢ apply.irrField (GF := GF) p f Q := by
  iintro #H
  iexists null
  iframe H
  iapply h

theorem optNone {α : Type} (P : Loc → α → IProp GF) : ⊢ apply.optReqIs (GF := GF) null none P := by
  simp only [apply.optReqIs]; ipureintro; trivial
theorem presNone : ⊢ apply.presentIs (GF := GF) null false := by
  unfold apply.presentIs; ipureintro; simp
theorem presUfNone (T : Type) : ⊢ apply.presentUfIs (GF := GF) T null false := by
  simp only [apply.presentUfIs]; ipureintro; trivial
theorem dvNone : ⊢ apply.downgradeVersionTestIs (GF := GF) null false := by
  simp only [apply.downgradeVersionTestIs]; ipureintro; trivial

theorem fNone {α : Type} (p : Loc) (f : GoString) (P : Loc → α → IProp GF) :
    structFieldRef etcdserverpb.InternalRaftRequest f p ↦□ (null : Loc) ⊢
      apply.irrField (GF := GF) p f (fun l => apply.optReqIs l none P) := irrField_null _ _ _ (optNone P)
theorem fPres (p : Loc) (f : GoString) :
    structFieldRef etcdserverpb.InternalRaftRequest f p ↦□ (null : Loc) ⊢
      apply.irrField (GF := GF) p f (fun l => apply.presentIs l false) := irrField_null _ _ _ presNone
theorem fPresUf (p : Loc) (f : GoString) (T : Type) :
    structFieldRef etcdserverpb.InternalRaftRequest f p ↦□ (null : Loc) ⊢
      apply.irrField (GF := GF) p f (fun l => apply.presentUfIs T l false) := irrField_null _ _ _ (presUfNone T)
theorem fDv (p : Loc) (f : GoString) :
    structFieldRef etcdserverpb.InternalRaftRequest f p ↦□ (null : Loc) ⊢
      apply.irrField (GF := GF) p f (fun l => apply.downgradeVersionTestIs l false) := irrField_null _ _ _ dvNone

set_option maxHeartbeats 4000000 in
theorem req0_full (l : Loc) (hl : l ≠ null) (E : CoPset) :
    l ↦ req0 ⊢ |={E}=> apply.internalRaftRequestFullIs (GF := GF) l apply.irrEmpty ∗
      structFieldRef etcdserverpb.InternalRaftRequest go!"sizeCache" l ↦ (W32 7) := by
  iintro Hl
  iStructNamed Hl
  simp only [req0]
  ipersist Header
  ipersist ID
  ipersist Range
  ipersist Put
  ipersist DeleteRange
  ipersist Txn
  ipersist Compaction
  ipersist LeaseGrant
  ipersist LeaseRevoke
  ipersist Alarm
  ipersist LeaseCheckpoint
  ipersist LeaseRevokeClaim
  ipersist LeasePrimary
  ipersist AuthEnable
  ipersist AuthDisable
  ipersist AuthStatus
  ipersist Authenticate
  ipersist AuthUserAdd
  ipersist AuthUserDelete
  ipersist AuthUserGet
  ipersist AuthUserChangePassword
  ipersist AuthUserGrantRole
  ipersist AuthUserRevokeRole
  ipersist AuthUserList
  ipersist AuthRoleList
  ipersist AuthRoleAdd
  ipersist AuthRoleDelete
  ipersist AuthRoleGet
  ipersist AuthRoleGrantPermission
  ipersist AuthRoleRevokePermission
  ipersist ClusterVersionSet
  ipersist ClusterMemberAttrSet
  ipersist DowngradeInfoSet
  ipersist DowngradeVersionTest
  ipersist unknownFields
  imodintro
  iframe sizeCache
  unfold apply.internalRaftRequestFullIs apply.internalRaftRequestIs apply.irrMarshalExtraIs apply.irrUfNoHdrIs
  simp only [apply.irrEmpty]
  repeat' isplitr
  all_goals first
    | (ipureintro; exact hl)
    | (iapply fNone; iassumption)
    | (iapply fPres; iassumption)
    | (iapply fPresUf; iassumption)
    | (iapply fDv; iassumption)
    | (iapply apply.ufRoIs_of_eq_nil _ _ slice.nil rfl; iexact unknownFields)
    | iexact ID
    | iexact LeaseRevokeClaim

/-- **By the axiom**: safe, and returns 7. -/
theorem by_axiom (l : Loc) :
    st (GF := GF) l ⊢ (WP (prog (go_gctx := go_gctx) (sem := sem) l) {{ v, ⌜v = #(W32 7)⌝ }} : IProp GF) := by
  unfold st
  iintro ⟨#Hpkg, Hl⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hln⟩
  iapply fupd_wp
  imod req0_full l Hln ⊤ $$ Hl with ⟨#Hfull, Hsc⟩
  imodintro
  wp_apply (proto.MarshalIRR.coreOk (GF := GF) (hG := hG) l apply.irrEmpty (by simp [apply.irrDepthOk, apply.irrEmpty])) $$ [$Hfull] as %d %err -
  ipureintro; rfl

def c0 : IrrC :=
  { id := W64 0, range := none, put := none, deleteRange := none, txn := none, compaction := none, leaseGrant := none,
    leaseRevoke := none, alarm := none, leaseCheckpoint := none, leaseRevokeClaim := W64 0, leasePrimary := none,
    header := none, authEnable := none, authDisable := none, authenticate := none, authStatus := none, authUserAdd := none,
    authUserDelete := none, authUserGet := none, authUserChangePassword := none, authUserGrantRole := none,
    authUserRevokeRole := none, authUserList := none, authRoleList := none, authRoleAdd := none, authRoleDelete := none,
    authRoleGet := none, authRoleGrantPermission := none, authRoleRevokePermission := none, clusterVersionSet := none,
    clusterMemberAttrSet := none, downgradeInfoSet := none, downgradeVersionTest := none, uf := [] }

theorem size0 : irrSize c0 = 0 := by
  rfl

/-- **By the translated body** (the proved owned `Marshal` at `InternalRaftRequest`): safe, and returns 1. -/
theorem by_body (l : Loc) :
    st (GF := GF) l ⊢ (WP (prog (go_gctx := go_gctx) (sem := sem) l) {{ v, ⌜v = #(W32 1)⌝ }} : IProp GF) := by
  unfold st
  iintro ⟨#Hpkg, Hl⟩
  have hM := proto.MarshalPbOwned.wp_proof (GF := GF) (hG := hG) pbIrrC pbIrrC_codecOk_linked pbIrrO pbIrrC_ownedOk_linked l c0
    (by show irrStrOk c0; simp [irrStrOk, c0]) (by show irrSize c0 < _; rw [size0]; decide)
  change {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ irrOwnC l c0 }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #l)))
    {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      irrOwnFresh l c0 ∗ d ↦* pbEncC pbIrrC c0 ∗ ownSliceCap w8 d (DFrac.own 1) ∗ ⌜l ≠ null → d ≠ slice.nil⌝ }} at hM
  wp_apply hM $$ [Hl] as %d ⟨Hown, -⟩
  · iunfold irrOwnC
    iexists req0
    iunfold irrOwnP
    iframe Hl
    isplitr
    · ipureintro; exact ⟨rfl, rfl, ufWire_nil _⟩
    isplitr
    · iunfold irrOptsRo
      simp only [req0, c0, optRo]
      ipureintro; simp
    · iexists DFrac.own 1
      simp only [req0, c0]
      iapply ownSlice_nil
  iunfold irrOwnFresh at Hown
  icases Hown with ⟨%v, Hown, %hc, -⟩
  iunfold irrOwnP at Hown
  icases Hown with ⟨Hl, -⟩
  rw [size0] at hc
  iStructNamed Hl
  rw [hc]
  wp_auto
  ipureintro; rfl
end proof
end protoIrrCheck
end EtcdGrove
end Perennial
#print axioms Perennial.EtcdGrove.protoIrrCheck.by_axiom
#print axioms Perennial.EtcdGrove.protoIrrCheck.by_body

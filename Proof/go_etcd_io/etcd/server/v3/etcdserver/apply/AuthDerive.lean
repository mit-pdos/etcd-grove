/-
The apply package's auth-store contract (`apply.isAuthStore`), its request-side part, of the real
auth store, from the auth store's proofs (2026-10-14, unit P2). Lean-first (no Rocq
counterpart); see `Proof/go_etcd_io/etcd/server/v3/auth/InvAuth.lean`.

`isAuthStore`'s permission clauses (`IsPutPermitted`, `IsRangePermitted`,
`IsDeleteRangePermitted`, `IsAdminPermitted`) and `IsAuthEnabled` take no resource (`{{ True }}`
and the caller's slices), but the real methods read-lock `enabledMu` and `rangePermCacheMu` and
the backend's read transaction, each an `RWMutex` whose readers Perennial bounds (a reader slot,
`sync.ownRWMutex`, per concurrent reader): not derivable as stated. `isAuthStorePerms st RD`
states them with a reader resource `RD` the caller holds and gets back (the shape of the request
path's `waitOk w RD`), and the permission checks with the key below `2^63 - 1`
(`NewBytesAffinePoint`'s `make([]byte, len(key)+1)`: no slice in memory reaches it, but the
model's `make` does not assume it); `isAuthStorePerms_of_authInv` derives it of the real store,
with `RD := auth.authRd st R`. `Revision` is derived as `isAuthStore` states it
(`authRevision_of_authInv`). The store's errors are the package's `errors.New` variables
(`auth.authErrVar`, the shape of `errVarLeaf`): `applyErrIs` (`authErrIs_applyErrIs`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__IsPutPermitted
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__IsRangePermitted
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__IsDeleteRangePermitted
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__IsAdminPermitted
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__IsAuthEnabled
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__Revision

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.api.v3
open srvApi (csContractA)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`isAuthStore`'s clauses assumed of the real store** (see the file header): the admin requests, each a `csContract`
(`AuthEnable`, `AuthDisable`, `Authenticate`, the user and role requests: their write side is not
translated), with the write right `RW` of the auth buckets (D22, 2026-10-23), admitted in the mode
`M` only (`adminAdmitted`, the auth plan's E2i: in the mode `on` vacuous, `isAuthStoreAdmin_on`; since
#89 step 1d.0, 2026-12-05, in every mode). -/
def isAuthStoreAdmin (st : GoInterface) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RW : IProp GF) (M : auth.AuthMode) : IProp GF :=
  iprop(∃ ai : GoInterfaceOk, ⌜st = GoInterface.ok ai⌝ ∗
    □ (∀ (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ ⌜adminAdmitted M⌝ ∗ ⌜M.isOn = true⌝ ∗ csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗
          bkRT B ∗ BT B ∗ RW }}
        (App (Val #(methods ai.ty go!"AuthEnable" ai.v)) (Val #()))
      {{ (err : GoInterface), RET #err; (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗ applyErrIs err ∗ RW }}) ∗
    □ (∀ (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ ⌜adminAdmitted M⌝ ∗ csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RW }}
        (App (Val #(methods ai.ty go!"AuthDisable" ai.v)) (Val #()))
      {{ RET #(); (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗ RW }}) ∗
    □ (∀ (ctx : GoInterface) (name pw : GoString) (B : mvcc.KBReal) (Pre Q Post : IProp GF),
      {{ ⌜adminAdmitted M⌝ ∗ csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RW }}
        (App (App (App (Val #(methods ai.ty go!"Authenticate" ai.v)) (Val #ctx)) (Val #name))
          (Val #pw))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); (Post ∨ Pre) ∗ bkRT B ∗ BT B ∗
          respHdrOk etcdserverpb.AuthenticateResponse resp ∗ applyErrIs err ∗ RW }}) ∗
    authReqContractN ai go!"UserAdd" etcdserverpb.AuthUserAddResponse Pk f BT RW
      (fun r n => iprop(∃ nob : Bool, auth.userAddReqIs r n nob)) M ∗
    authReqContract ai go!"UserDelete" etcdserverpb.AuthUserDeleteResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authUserDeleteIs r n)) M ∗
    authReqContract ai go!"UserChangePassword" etcdserverpb.AuthUserChangePasswordResponse Pk f BT RW
      (fun r => iprop(∃ m : ChangePasswordModel, authUserChangePasswordIs r m)) M ∗
    authReqContract ai go!"UserGrantRole" etcdserverpb.AuthUserGrantRoleResponse Pk f BT RW
      (fun r => iprop(∃ ur : GoString × GoString, authUserGrantRoleIs r ur ∗ ⌜utf8Valid ur.2⌝)) M ∗
    authReqContract ai go!"UserGet" etcdserverpb.AuthUserGetResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authUserGetIs r n)) M ∗
    authReqContract ai go!"UserRevokeRole" etcdserverpb.AuthUserRevokeRoleResponse Pk f BT RW
      (fun r => iprop(∃ nr : GoString × GoString, authUserRevokeRoleIs r nr)) M ∗
    authReqContractN ai go!"RoleAdd" etcdserverpb.AuthRoleAddResponse Pk f BT RW authRoleAddIs M ∗
    authReqContract ai go!"RoleGrantPermission" etcdserverpb.AuthRoleGrantPermissionResponse Pk f BT RW
      (fun r => iprop(∃ nw : GoString × Option auth.PermW, authRoleGrantPermissionIs r nw)) M ∗
    authReqContract ai go!"RoleGet" etcdserverpb.AuthRoleGetResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authRoleGetIs r n)) M ∗
    authReqContract ai go!"RoleRevokePermission" etcdserverpb.AuthRoleRevokePermissionResponse Pk f BT RW
      (fun r => iprop(∃ rke : GoString × GoString × GoString, authRoleRevokePermissionIs r rke)) M ∗
    authReqContract ai go!"RoleDelete" etcdserverpb.AuthRoleDeleteResponse Pk f BT RW
      (fun r => iprop(∃ n : GoString, authRoleDeleteIs r n)) M ∗
    authReqContract ai go!"UserList" etcdserverpb.AuthUserListResponse Pk f BT RW (fun _ => iprop(True)) M ∗
    authReqContract ai go!"RoleList" etcdserverpb.AuthRoleListResponse Pk f BT RW (fun _ => iprop(True)) M)

instance isAuthStoreAdmin_persistent (st : GoInterface) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RW : IProp GF) (M : auth.AuthMode) :
    Persistent (isAuthStoreAdmin st Pk f BT RW M) := by
  unfold isAuthStoreAdmin authReqContract authReqContractN; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`ErrAuthStoreClosed` is an auth error variable** (`authErrVar`, as the package's other
request-side errors; readclose, 2026-12-09): its message cell (`authInit`'s `errVarCells`) is an
`errors.New` error. -/
theorem closedErr_authErrVar :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      go_etcd_io.etcd.server.v3.auth.authErrVar (GF := GF)
        go_etcd_io.etcd.server.v3.auth.ErrAuthStoreClosed := by
  iintro #Hpkg
  ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #HVC⟩
  ihave #Hx := EtcdGrove.errVarCells_mem (GF := GF) (l := go_etcd_io.etcd.server.v3.auth.authErrMsgs)
    (show (go_etcd_io.etcd.server.v3.auth.ErrAuthStoreClosed, go!"auth: auth store is closed") ∈
      go_etcd_io.etcd.server.v3.auth.authErrMsgs by
        simp [go_etcd_io.etcd.server.v3.auth.authErrMsgs]) $$ HVC
  iunfold EtcdGrove.errVarCell at Hx
  icases Hx with ⟨%x, #HX, #Hs⟩
  iunfold go_etcd_io.etcd.server.v3.auth.authErrVar
  iexists ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩
  iframe HX
  isplitr
  · ipureintro; exact EtcdGrove.errorString_errLeaf x
  iexists go!"auth: auth store is closed"
  iunfold EtcdGrove.errStrCell at Hs
  iintro !> %Φ HΦ
  rw [method_unfold]
  wp_auto
  iexact HΦ

/-- **`ErrAuthStoreClosed`'s error is an auth error variable's** (`authErrVarAnyIs`, as
`authErrOf_authErrVarAnyIs`; readclose, 2026-12-09). -/
theorem closedErr_authErrVarAnyIs (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.closedErrIs err -∗ authErrVarAnyIs err := by
  iintro #Hpkg #Hc
  ihave #Hv := closedErr_authErrVar $$ Hpkg
  iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at Hv
  icases Hv with ⟨%e', #He', %Hl, -⟩
  unfold auth.closedErrIs
  icases Hc with ⟨%ei, #Hei, %Herr⟩
  icombine He' Hei gives %Heq
  cases Heq
  iunfold authErrVarAnyIs
  iright
  iexists go_etcd_io.etcd.server.v3.auth.ErrAuthStoreClosed, e'
  iframe He'
  ipureintro
  exact ⟨⟨by simp [go_etcd_io.etcd.server.v3.auth.authErrMsgs], Hl⟩, Herr⟩

/-- An auth-store error is one `errors.Is` can take. -/
theorem authErrIs_applyErrIs (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      auth.authErrIs err ⊢ applyErrIs err := by
  iintro ⟨#Hpkg, #Herr⟩
  ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨#HUE, #HUNF, #HPD, #HOR, #HIT, -, -⟩
  iunfold auth.authErrIs at Herr
  icases Herr with (%Hnil | ⟨%g, %e, %Hg, #Hge, %He⟩)
  · subst Hnil; iapply applyErrIs_nil
  ihave #Hv : errVarLeaf (GF := GF) g $$ []
  · rcases Hg with rfl | rfl | rfl | rfl | rfl | rfl
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HUE
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HUE
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HUNF
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HUNF
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HPD
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HPD
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HOR
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HOR
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HIT
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HIT
    · ihave #HC := closedErr_authErrVar $$ Hpkg
      iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HC
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HC
  iapply errVar_applyErrIs g err $$ Hv
  iexists e; iframe Hge; ipureintro; exact He

/-- **An auth-store error as the permission checks' contracts state it** (`authApplyErrIs`; the
auth plan's E3i): one `errors.Is` can take, and `nil` or one of the auth package's error variables,
a leaf error. -/
theorem authErrIs_authApplyErrIs (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      auth.authErrIs err ⊢ authApplyErrIs err := by
  iintro ⟨#Hpkg, #Herr⟩
  ihave #Happ := authErrIs_applyErrIs err $$ [$Hpkg $Herr]
  iunfold authApplyErrIs
  iframe Happ
  ihave Hai : (go_etcd_io.etcd.server.v3.auth.authInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨#HUE, #HUNF, #HPD, #HOR, #HIT, -, -⟩
  iunfold auth.authErrIs at Herr
  iunfold authErrVarIs
  icases Herr with (%Hnil | ⟨%g, %e, %Hg, #Hge, %He⟩)
  · ileft; ipureintro; exact Hnil
  ihave #Hv : errVarLeaf (GF := GF) g $$ []
  · rcases Hg with rfl | rfl | rfl | rfl | rfl | rfl
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HUE
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HUE
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HUNF
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HUNF
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HPD
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HPD
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HOR
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HOR
    · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HIT
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HIT
    · ihave #HC := closedErr_authErrVar $$ Hpkg
      iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HC
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HC
  iunfold errVarLeaf at Hv
  icases Hv with ⟨%e', #He', %hl, -⟩
  icombine Hge He' gives %Heq
  cases Heq
  iright
  iexists g, e
  iframe Hge
  ipureintro
  refine ⟨⟨?_, hl⟩, He⟩
  rcases Hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_authErrVarNames.2 ⟨by simp [go_etcd_io.etcd.server.v3.auth.authErrMsgs], by auth_name_ne⟩

/-- **One of the auth package's error variables, from its `errVarLeaf` fact, as the checks'
contracts state its error** (`authApplyErrIs`; k8s etcd3 7c-2 part 2, S3a: `doSerialize`'s
`ErrAuthOldRevision`). -/
theorem errVarLeaf_authApplyErrIs (g : GoString)
    (hg : g ∈ (go_etcd_io.etcd.server.v3.auth.authErrMsgs).map Prod.fst) (err : GoInterface)
    (hna : g ≠ go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled := by auth_name_ne) :
    errVarLeaf (GF := GF) g ⊢
      (∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝) -∗
      authApplyErrIs err := by
  iintro #Hv #Herr
  ihave #Happ := errVar_applyErrIs g err $$ Hv Herr
  iunfold authApplyErrIs
  iframe Happ
  iunfold authErrVarIs
  iunfold errVarLeaf at Hv
  icases Hv with ⟨%e', #He', %hl, -⟩
  icases Herr with ⟨%e, #Hge, %He⟩
  icombine Hge He' gives %Heq
  have he : e = e' := by injection Heq
  subst he
  iright
  iexists g, e
  iframe Hge
  ipureintro
  exact ⟨⟨mem_authErrVarNames.2 ⟨hg, hna⟩, hl⟩, He⟩

/-- **One of the auth package's error variables, as the checks' contracts state its error**
(`authApplyErrIs`; the auth plan's E3j): from its package fact (`authErrVar`). -/
theorem authErrVar_authApplyErrIs (g : GoString)
    (hg : g ∈ (go_etcd_io.etcd.server.v3.auth.authErrMsgs).map Prod.fst) (err : GoInterface)
    (hna : g ≠ go_etcd_io.etcd.server.v3.auth.ErrAuthNotEnabled := by auth_name_ne) :
    go_etcd_io.etcd.server.v3.auth.authErrVar (GF := GF) g ⊢
      (∃ e : GoInterfaceOk, globalAddr g ↦□ GoInterface.ok e ∗ ⌜err = GoInterface.ok e⌝) -∗
      authApplyErrIs err := by
  iintro #HX #Herr
  ihave #Hv : errVarLeaf (GF := GF) g $$ []
  · iunfold go_etcd_io.etcd.server.v3.auth.authErrVar at HX
    iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HX
  iapply errVarLeaf_authApplyErrIs g hg err hna $$ Hv Herr

/-- **`isAuthStore`'s `Revision` clause, of the real store** (as the contract states it). -/
theorem authRevision_of_authInv
    (hRev : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (st : Loc) (R : IProp GF) (M : auth.AuthMode) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ⊢
      □ ({{ True }} (App (Val #(methods (go.GoType.PointerType auth.authStore.ty) go!"Revision"
          #st)) (Val #()))
        {{ (x : w64), RET #x; auth.revisionVerdict M x }}) := by
  iintro ⟨#Hpkg, #Hinv⟩
  iintro !> %Φ !> - HΦ
  iapply (hRev st R M none) $$ []
  · iframe Hpkg Hinv; simp only [auth.authOwnOpt_none]; itrivial
  inext
  iintro %x ⟨-, #Hv, -⟩
  iapply HΦ
  iexact Hv

/-- A check's verdict says the check passed in the mode `off` (`isAuthStore`'s pure conjunct). -/
theorem permVerdict_isOn (M : auth.AuthMode) (info : auth.AuthInfo) (key rangeEnd : GoString)
    (op : auth.PermType) (err : GoInterface) :
    auth.permVerdict (GF := GF) M info key rangeEnd op err ⊢
      ⌜M.isOn = false → err = GoInterface.nil⌝ := by
  iintro H
  ihave %Hoff := auth.permVerdict_off M info key rangeEnd op err $$ H
  ipureintro
  exact Hoff

theorem adminVerdict_isOn (M : auth.AuthMode) (ai : Option auth.AuthInfo) (err : GoInterface) :
    auth.adminVerdict (GF := GF) M ai err ⊢ ⌜M.isOn = false → err = GoInterface.nil⌝ := by
  iintro H
  ihave %Hoff := auth.adminVerdict_off M ai err $$ H
  ipureintro
  exact Hoff

/-- **The apply package's `isAuthStore`, of the real store** at `st` (`auth.authInv st R M`) in
its mode `M`, with the reader resource `auth.authRd st R M`: the permission checks,
`IsAdminPermitted` (on a message and on `nil`), `IsAuthEnabled` and `Revision` from the store's
proofs, with their verdicts (the auth plan's S3, 2026-10-23: until then the derivation was in the
mode `any`); the admin requests from the contract `isAuthStoreAdmin` (see the file
header). -/
theorem isAuthStore_of_authInv
    (hPut : auth.authStore.IsPutPermitted.spec (GF := GF) (hG := hG))
    (hRange : auth.authStore.IsRangePermitted.spec (GF := GF) (hG := hG))
    (hDel : auth.authStore.IsDeleteRangePermitted.spec (GF := GF) (hG := hG))
    (hAdmin : auth.authStore.IsAdminPermitted.spec (GF := GF) (hG := hG))
    (hEn : auth.authStore.IsAuthEnabled.spec (GF := GF) (hG := hG))
    (hRev : auth.authStore.Revision.spec (GF := GF) (hG := hG))
    (st : Loc) (R : IProp GF) (M : auth.AuthMode) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RW : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ auth.authInv st R M ∗
      isAuthStoreAdmin (auth.authIface st) Pk f BT RW M ⊢
      isAuthStore (auth.authIface st) Pk f BT (auth.authRd st R M) M RW := by
  iintro ⟨#Hpkg, #Hinv, #Hadm⟩
  iunfold isAuthStoreAdmin at Hadm
  icases Hadm with ⟨%ai', %Hai', #HAE, #HAD, #HAu, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8,
    #H9, #H10, #H11, #H12, #H13⟩
  have Hai'' : ai' = interface.mk (go.GoType.PointerType auth.authStore.ty) #st := by
    unfold auth.authIface at Hai'; cases Hai'; rfl
  subst Hai''
  iunfold isAuthStore
  iexists (interface.mk (go.GoType.PointerType auth.authStore.ty) #st)
  isplitr
  · ipureintro; rfl
  isplitr
  · iunfold permCheck2
    iintro !> %a %info %dq %key %k %dk %Φ !> ⟨Ha, Hk, Hrd, %Hlen⟩ HΦ
    iapply (hPut st R M a info dq key k dk) $$ [Ha Hk Hrd]
    · iframe; iframe #; ipureintro; exact Hlen
    iintro !> %err ⟨Hrd, Ha, Hk, #Herr, #Hv⟩
    iapply HΦ
    iframe
    isplitl []
    · iapply authErrIs_authApplyErrIs err $$ [$Hpkg $Herr]
    icases Hv with (⟨%Hon, #Hcl⟩ | #Hv)
    · isplitl []
      · ipureintro; intro h; rw [Hon] at h; cases h
      · ileft; iframe Hcl; try (ipureintro; exact Hon)
    isplitl []
    · iapply permVerdict_isOn M info k [] .write err $$ Hv
    · iright; iexact Hv
  isplitr
  · iunfold permCheck3
    iintro !> %a %info %dq %key %re %k %e %dk %de %Φ !> ⟨Ha, Hk, He, Hrd, %Hlen⟩ HΦ
    iapply (hRange st R M a info dq key re k e dk de) $$ [Ha Hk He Hrd]
    · iframe; iframe #; ipureintro; exact Hlen
    iintro !> %err ⟨Hrd, Ha, Hk, He, #Herr, #Hv⟩
    iapply HΦ
    iframe
    isplitl []
    · iapply authErrIs_authApplyErrIs err $$ [$Hpkg $Herr]
    icases Hv with (⟨%Hon, #Hcl⟩ | #Hv)
    · isplitl []
      · ipureintro; intro h; rw [Hon] at h; cases h
      · ileft; iframe Hcl; try (ipureintro; exact Hon)
    isplitl []
    · iapply permVerdict_isOn M info k e .read err $$ Hv
    · iright; iexact Hv
  isplitr
  · iunfold permCheck3
    iintro !> %a %info %dq %key %re %k %e %dk %de %Φ !> ⟨Ha, Hk, He, Hrd, %Hlen⟩ HΦ
    iapply (hDel st R M a info dq key re k e dk de) $$ [Ha Hk He Hrd]
    · iframe; iframe #; ipureintro; exact Hlen
    iintro !> %err ⟨Hrd, Ha, Hk, He, #Herr, #Hv⟩
    iapply HΦ
    iframe
    isplitl []
    · iapply authErrIs_authApplyErrIs err $$ [$Hpkg $Herr]
    icases Hv with (⟨%Hon, #Hcl⟩ | #Hv)
    · isplitl []
      · ipureintro; intro h; rw [Hon] at h; cases h
      · ileft; iframe Hcl; try (ipureintro; exact Hon)
    isplitl []
    · iapply permVerdict_isOn M info k e .write err $$ Hv
    · iright; iexact Hv
  isplitr
  · iintro !> %a %info %dq %Φ !> ⟨Ha, Hrd⟩ HΦ
    ihave Ha' : auth.authInfoAt a dq (some info) $$ [Ha]
    · iunfold auth.authInfoAt; iexact Ha
    iapply (hAdmin st R M a (some info) dq) $$ [Ha' Hrd]
    · iframe; iframe #
    iintro !> %err ⟨Hrd, Ha', #Herr, #Hv⟩
    iunfold auth.authInfoAt at Ha'
    iapply HΦ
    iframe
    isplitl []
    · iapply authErrIs_applyErrIs err $$ [$Hpkg $Herr]
    icases Hv with (⟨%Hon, #Hcl⟩ | #Hv)
    · isplitl []
      · ipureintro; intro h; rw [Hon] at h; cases h
      · ileft; iframe Hcl; try (ipureintro; exact Hon)
    isplitl []
    · iapply adminVerdict_isOn M (some info) err $$ Hv
    · iright; iexact Hv
  isplitr
  · iintro !> %Φ !> Hrd HΦ
    iunfold auth.authRd at Hrd
    icases Hrd with ⟨Hen, Hca, HR⟩
    iapply (hEn st R M) $$ [Hen]
    · iframe; iframe #
    iintro !> %b ⟨Hen, #Hv⟩
    iapply HΦ
    iunfold auth.authRd
    iframe
    iexact Hv
  isplitr
  · iintro !> %Φ !> - HΦ
    iapply (hRev st R M none) $$ []
    · iframe #; simp only [auth.authOwnOpt_none]; itrivial
    inext
    iintro %x ⟨-, #Hv, -⟩
    iapply HΦ
    iexact Hv
  iframe HAE
  iframe #
  iintro !> %Φ !> Hrd HΦ
  iapply (hAdmin st R M null none (DFrac.own 1)) $$ [Hrd]
  · iframe; iframe #; iunfold auth.authInfoAt; ipureintro; rfl
  iintro !> %err ⟨Hrd, -, #Herr, #Hv⟩
  iapply HΦ
  iframe
  isplitl []
  · iapply authErrIs_applyErrIs err $$ [$Hpkg $Herr]
  icases Hv with (⟨%Hon, #Hcl⟩ | #Hv)
  · isplitl []
    · ipureintro; intro h; rw [Hon] at h; cases h
    · ileft; iframe Hcl; try (ipureintro; exact Hon)
  isplitl []
  · iapply adminVerdict_isOn M none err $$ Hv
  · iright; iexact Hv

/-- **`isAuthStoreAdmin` in the mode `on`** (the auth plan's E2i): vacuous (`adminAdmitted`), so
of any store `st`, its interface's methods unconstrained. -/
theorem isAuthStoreAdmin_on (ai : GoInterfaceOk) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RW : IProp GF) (γa : auth.AuthNames) :
    ⊢ isAuthStoreAdmin (GF := GF) (GoInterface.ok ai) Pk f BT RW (.on γa) := by
  have h := adminAdmitted_on γa
  iunfold isAuthStoreAdmin
  iexists ai
  isplitr
  · ipureintro; rfl
  unfold authReqContract authReqContractN
  repeat' isplitr
  all_goals
    iintro !>
    repeat (first | iintro %_ | iintro !>)
    first
    | (exfalso; exact h ‹_›)
    | (iintro ⟨%Ha, -⟩; exact absurd Ha h)

end proof

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`IsAuthEnabled` of a store `st` the contract names by its pointer** (revoke-open review round
1, S3, 2026-11-06): `isAuthStore`'s `IsAuthEnabled` clause at the concrete method, the shape
`auth.authStore.WithRoot.spec` takes (so that the server's caller does not open the contract). -/
theorem isAuthStore_isAuthEnabled (st : Loc) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc)
    (BT : mvcc.KBReal → IProp GF) (RD : IProp GF) (M : auth.AuthMode) (RW : IProp GF) :
    isAuthStore (auth.authIface st) Pk f BT RD M RW ⊢
      □ ({{ RD }} (App (Val (st @!! go.GoType.PointerType auth.authStore.ty @!! go!"IsAuthEnabled"))
          (Val #()))
        {{ (b : Bool), RET #b; RD ∗ auth.enabledVerdict M b }}) := by
  iintro #H
  iunfold isAuthStore at H
  icases H with ⟨%ai, %Hai, -, -, -, -, #HEn, -⟩
  have Hai' : ai = interface.mk (go.GoType.PointerType auth.authStore.ty) #st := by
    unfold auth.authIface at Hai; cases Hai; rfl
  subst Hai'
  iexact HEn

end laws

end apply
end EtcdGrove
end Perennial

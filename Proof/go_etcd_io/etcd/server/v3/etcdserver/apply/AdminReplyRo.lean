/-
**The admin replies, frozen** (#81 route R-W, D8/D9; F1's fix): an admin request's reply (`*pb.Auth*Response`,
the eleven the apply layer admits, `adminKindOk`, and `AuthStatus`'s, which `dispatch` admits by `rqOk`) is
complete when the backend returns it
(`resp.Header = a.newHeader()`, `apply/backend.go`; nothing writes it later: the v3rpc auth handlers do
not `fill` it), so the backend freezes it: its `Header` and the header's five fields read-only, both
levels' hidden cells in protobuf's invariant (`pbMsg`), unknown fields nil. `adminRespRo` (`Chain.lean`)
is that frozen reply (`roC` of its type's `PbTypeC`) without an error; what `dispatch`'s deferred
`proto.Size` lends (`txn.sizeOk_roC`, no trust).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserChangePasswordResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleDeleteResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleRevokePermissionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- A failed request's reply, a typed nil: nothing to freeze. -/
theorem apply.adminRespRo_err (I : PbTypeC GF) (resp : Loc) (err : GoInterface)
    (h : err ≠ GoInterface.nil) (hr : resp = null) : ⊢ apply.adminRespRo I resp err := by
  iunfold apply.adminRespRo
  ileft; ipureintro; exact ⟨h, hr⟩

open Iris.ProofMode in
/-- **`newHeader`'s header, frozen** (its post, `apply.applierV3backend.newHeader.spec`: the four ids
owned, the revision owned, the hidden cells in protobuf's invariant). -/
theorem apply.newHdr_freeze (h : Loc) (rv : w64) (E : CoPset) :
    (⌜h ≠ null⌝ ∗ apply.hdrFields h ∗ h.[etcdserverpb.ResponseHeader, go!"Revision"] ↦ rv ∗
      pbMsg etcdserverpb.ResponseHeader h [] : IProp GF) ⊢ |={E}=> ∃ hc : HdrC, hdrRoC h hc := by
  iintro ⟨%hn, Hf, HR, #Hp⟩
  iunfold apply.hdrFields at Hf
  icases Hf with ⟨%c, %m, %t, %l, H1, H2, H3, H4⟩
  ipersist H1
  ipersist H2
  ipersist H3
  ipersist H4
  ipersist HR
  imodintro
  iexists ⟨c, m, rv, t, l, []⟩
  iunfold hdrRoC
  isplitr
  · ipureintro; exact hn
  isplitr
  · iunfold hdrCells
    iunfold EtcdPb.hdrFields
    iframe H1 H2 HR H3 H4
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A fresh reply's hidden cells into protobuf's invariant** (`pbMsg_alloc`, unknown fields nil). -/
theorem apply.adminResp_pbMsg (T : Type) [PbGoType T] [PbLevelCells GF T] (r : Loc)
    (st : google_golang_org.protobuf.internal.impl.MessageState) (sc : w32) (E : CoPset) :
    (r.[T, go!"state"] ↦ st ∗ r.[T, go!"sizeCache"] ↦ sc ∗ r.[T, go!"unknownFields"] ↦ slice.nil :
      IProp GF) ⊢ |={E}=> pbMsg T r [] := by
  iintro ⟨H1, H2, H3⟩
  ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
  · iapply ownSlice_nil
  iapply pbMsg_alloc T r st sc slice.nil [] E (ufWire_nil _)
  iframe H1 H2 H3 Hu

open Iris.ProofMode in
/-- **A `*AuthEnableResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authEnableResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthEnableResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthEnableResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthEnableRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthEnableRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthEnableRespC_roC]
  iunfold authEnableRespRoC
  iunfold authEnableRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthDisableResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authDisableResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthDisableResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthDisableResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthDisableRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthDisableRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthDisableRespC_roC]
  iunfold authDisableRespRoC
  iunfold authDisableRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthUserAddResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authUserAddResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthUserAddResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthUserAddResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthUserAddRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthUserAddRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthUserAddRespC_roC]
  iunfold authUserAddRespRoC
  iunfold authUserAddRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthRoleAddResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authRoleAddResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthRoleAddResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthRoleAddResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthRoleAddRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthRoleAddRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthRoleAddRespC_roC]
  iunfold authRoleAddRespRoC
  iunfold authRoleAddRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthUserGrantRoleResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authUserGrantRoleResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthUserGrantRoleResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthUserGrantRoleResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthUserGrantRoleRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthUserGrantRoleRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthUserGrantRoleRespC_roC]
  iunfold authUserGrantRoleRespRoC
  iunfold authUserGrantRoleRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthRoleGrantPermissionResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authRoleGrantPermissionResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthRoleGrantPermissionResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthRoleGrantPermissionResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthRoleGrantPermissionRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthRoleGrantPermissionRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthRoleGrantPermissionRespC_roC]
  iunfold authRoleGrantPermissionRespRoC
  iunfold authRoleGrantPermissionRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthUserDeleteResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authUserDeleteResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthUserDeleteResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthUserDeleteResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthUserDeleteRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthUserDeleteRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthUserDeleteRespC_roC]
  iunfold authUserDeleteRespRoC
  iunfold authUserDeleteRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthUserChangePasswordResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authUserChangePasswordResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthUserChangePasswordResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthUserChangePasswordResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthUserChangePasswordRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthUserChangePasswordRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthUserChangePasswordRespC_roC]
  iunfold authUserChangePasswordRespRoC
  iunfold authUserChangePasswordRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthUserRevokeRoleResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authUserRevokeRoleResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthUserRevokeRoleResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthUserRevokeRoleResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthUserRevokeRoleRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthUserRevokeRoleRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthUserRevokeRoleRespC_roC]
  iunfold authUserRevokeRoleRespRoC
  iunfold authUserRevokeRoleRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthRoleDeleteResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authRoleDeleteResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthRoleDeleteResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthRoleDeleteResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthRoleDeleteRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthRoleDeleteRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthRoleDeleteRespC_roC]
  iunfold authRoleDeleteRespRoC
  iunfold authRoleDeleteRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthRoleRevokePermissionResponse` whose `Header` (frozen) is a frozen header, frozen** (`roC`). -/
theorem apply.authRoleRevokePermissionResp_roC (r h : Loc) (hc : HdrC) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthRoleRevokePermissionResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      pbMsg etcdserverpb.AuthRoleRevokePermissionResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthRoleRevokePermissionRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthRoleRevokePermissionRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #Hp⟩
  iexists ⟨some hc, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthRoleRevokePermissionRespC_roC]
  iunfold authRoleRevokePermissionRespRoC
  iunfold authRoleRevokePermissionRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthenticateResponse` whose `Header` (frozen) is a frozen header and whose `Token` is frozen,
frozen** (`authenticateRespRoC`, no unknown fields; #81 R-W D10: the backend's `Authenticate` reply). -/
theorem apply.authenticateResp_roC (r h : Loc) (hc : HdrC) (t : GoString) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthenticateResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      r.[etcdserverpb.AuthenticateResponse, go!"Token"] ↦□ t ∗
      pbMsg etcdserverpb.AuthenticateResponse r [] : IProp GF) ⊢
      authenticateRespRoC r ⟨some hc, t, []⟩ := by
  iintro ⟨%hn, #HH, #Hh, #HT, #Hp⟩
  iunfold authenticateRespRoC
  iunfold authenticateRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH HT; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

open Iris.ProofMode in
/-- **A `*AuthStatusResponse` whose `Header` (frozen) is a frozen header and whose `Enabled` and
`AuthRevision` are frozen, frozen** (`roC`, no unknown fields; #81 R-W D9 extended to `AuthStatus`: the
backend's `AuthStatus` reply). -/
theorem apply.authStatusResp_roC (r h : Loc) (hc : HdrC) (en : Bool) (rev : w64) :
    (⌜r ≠ null⌝ ∗ r.[etcdserverpb.AuthStatusResponse, go!"Header"] ↦□ h ∗ hdrRoC h hc ∗
      r.[etcdserverpb.AuthStatusResponse, go!"Enabled"] ↦□ en ∗
      r.[etcdserverpb.AuthStatusResponse, go!"AuthRevision"] ↦□ rev ∗
      pbMsg etcdserverpb.AuthStatusResponse r [] : IProp GF) ⊢
      ∃ c, (pbAuthStatusRespC (GF := GF)).data.roC r c ∗ ⌜apply.topUfNil pbAuthStatusRespC c⌝ := by
  iintro ⟨%hn, #HH, #Hh, #HE, #HR, #Hp⟩
  iexists ⟨some hc, en, rev, []⟩
  isplitr
  rotate_left
  · ipureintro; rfl
  rw [pbAuthStatusRespC_roC]
  iunfold authStatusRespRoC
  iunfold authStatusRespSubs
  isplitr
  · ipureintro; exact hn
  isplitr
  · iexists h; iframe HH HE HR; simp only [optHdr]; iexact Hh
  iframe Hp; ipureintro; exact ufWire_nil _

end lemmas

end EtcdGrove
end Perennial

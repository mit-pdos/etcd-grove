/-
**`AuthIface.lean`'s laws, proved for the Auth models restated over protobuf's instances** (#81 step S-B,
helper s8k, 2026-12-05): the same statements over the `pb*U` of `AuthMsgCodec.lean`, `AuthUserAddCodec.lean`,
`AuthGrantPermCodec.lean` and `AuthRespCodec.lean`. At the switch these proofs replace `AuthIface.lean`'s (the
`U` suffixes dropped). No proof here unfolds an old model's text: a producer builds the instance's owned
message from the literal (the intro laws; `UserAdd`'s options and `RoleGrantPermission`'s permission frozen by
`authpb`'s freeze laws, #37's), the reader reads the frozen reply's `Token` cell.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthUserAddCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthGrantPermCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthRespCodec
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## Producer laws -/

theorem pbAuthUserAddRequestU_send_intro (inp : Loc) (req : etcdserverpb.AuthUserAddRequest)
    (o : authpb.UserAddOptions) (n p : GoString) :
    inp ↦ req ∗ req.Options' ↦ o ∗
      ⌜req.Name' = n ∧ req.Password' = p ∧ req.HashedPassword' = [] ∧ req.unknownFields' = slice.nil ∧
        o.NoPassword' = false ∧ o.unknownFields' = slice.nil ∧
        n.length + p.length + wireSlack < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthUserAddRequestU (GF := GF)).send inp ⟨n, p⟩ := by
  iintro ⟨Hl, Ho, %Hv⟩
  obtain ⟨hn, hp, hh, hu, hno, hou, hw⟩ := Hv
  subst hn hp
  have hof : userAddOptsFreezeLaw (GF := GF) := fun l c => userAddOptsOwnC_freeze l c ⊤
  have hlit := authUserAddReqSendU_of_lit hof inp req ⟨o.NoPassword', []⟩ (DFrac.own 1) hh hno rfl hw
  have hi := userAddOptsOwnC_intro (GF := GF) req.Options' o (DFrac.own 1) [] (ufWire_nil _)
  rw [hou] at hi
  rw [hu, show (pbUserAddOptsO (GF := GF)).ownC = userAddOptsOwnC from rfl] at hlit
  ihave Hou := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hoc := hi $$ [Ho Hou]
  · iframe Ho; iexact Hou
  rw [pbAuthUserAddRequestU_send]
  iapply hlit
  iframe Hl Hoc
  iexact Hu

theorem pbAuthUserGrantRoleRequestU_send_intro (inp : Loc) (req : etcdserverpb.AuthUserGrantRoleRequest)
    (u r : GoString) :
    inp ↦ req ∗ ⌜req.User' = u ∧ req.Role' = r ∧ req.unknownFields' = slice.nil ∧
        u.length + r.length + wireSlack < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthUserGrantRoleRequestU (GF := GF)).send inp (u, r) := by
  rw [pbAuthUserGrantRoleRequestU_send]
  unfold authUserGrantRoleReqSendU
  simp only [pbAuthUserGrantRoleReqO_ownC_eq]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨hu', hr, hnil, hw⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  imodintro
  iexists (⟨req.User', req.Role', []⟩ : AuthUserGrantRoleReqC)
  isplitl [Hl Hu]
  · iapply (authUserGrantRoleReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; subst hu' hr; exact ⟨rfl, rfl, hw⟩

theorem pbAuthRoleAddRequestU_send_intro (inp : Loc) (req : etcdserverpb.AuthRoleAddRequest) (n : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.unknownFields' = slice.nil ∧ n.length + wireSlack < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthRoleAddRequestU (GF := GF)).send inp n := by
  rw [pbAuthRoleAddRequestU_send]
  unfold authRoleAddReqSendU
  simp only [pbAuthRoleAddReqO_ownC_eq]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨hn, hnil, hw⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  imodintro
  iexists (⟨req.Name', []⟩ : AuthRoleAddReqC)
  isplitl [Hl Hu]
  · iapply (authRoleAddReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; subst hn; exact ⟨rfl, rfl, hw⟩

theorem pbAuthRoleGrantPermissionRequestU_send_intro (inp : Loc)
    (req : etcdserverpb.AuthRoleGrantPermissionRequest) (pv : authpb.Permission) (n : GoString) (ty : w32)
    (key re : GoString) :
    inp ↦ req ∗ req.Perm' ↦ pv ∗ pv.Key' ↦*□ key ∗ pv.RangeEnd' ↦*□ re ∗
      ⌜req.Name' = n ∧ req.unknownFields' = slice.nil ∧ pv.PermType' = ty ∧ pv.unknownFields' = slice.nil ∧
        key.length < 2 ^ 63 - 1 ∧ n.length + key.length + re.length + wireSlack < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthRoleGrantPermissionRequestU (GF := GF)).send inp (n, ⟨ty, key, re⟩) := by
  iintro ⟨Hl, Hp, Hk, Hr, %Hv⟩
  obtain ⟨hn, hu, hty, hpu, hk, hw⟩ := Hv
  subst hn hty
  have hpf : permFreezeLaw (GF := GF) := fun l c => permOwnC_freeze l c ⊤
  have hlit := authRoleGrantPermissionReqSendU_of_lit hpf inp req ⟨pv.PermType', key, re, []⟩ (DFrac.own 1)
    rfl hk hw
  have hi := permOwnC_intro (GF := GF) req.Perm' pv DFrac.discard DFrac.discard (DFrac.own 1) key re []
    (ufWire_nil _)
  rw [hpu] at hi
  rw [hu, show (pbPermO (GF := GF)).ownC = permOwnC from rfl] at hlit
  ihave Hpu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hpc := hi $$ [Hp Hk Hr Hpu]
  · iframe Hp Hk Hr; iexact Hpu
  rw [pbAuthRoleGrantPermissionRequestU_send]
  iapply hlit
  iframe Hl Hpc
  iexact Hu

theorem pbAuthEnableRequestU_send_intro (inp : Loc) (req : etcdserverpb.AuthEnableRequest) :
    inp ↦ req ∗ ⌜req.unknownFields' = slice.nil⌝ ⊢ |={⊤}=> (pbAuthEnableRequestU (GF := GF)).send inp () := by
  rw [pbAuthEnableRequestU_send]
  unfold authEnableReqSendU
  simp only [pbAuthEnableReqO_ownC_eq]
  iintro ⟨Hl, %hnil⟩
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  imodintro
  iexists (⟨[]⟩ : AuthEnableReqC)
  isplitl [Hl Hu]
  · iapply (authEnableReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; rfl

theorem pbAuthenticateRequestU_send_intro (inp : Loc) (req : etcdserverpb.AuthenticateRequest)
    (n p : GoString) :
    inp ↦ req ∗ ⌜req.Name' = n ∧ req.Password' = p ∧ req.unknownFields' = slice.nil ∧
        n.length + p.length + wireSlack < grpcMsgMax⌝ ⊢
      |={⊤}=> (pbAuthenticateRequestU (GF := GF)).send inp (n, p) := by
  rw [pbAuthenticateRequestU_send]
  unfold authenticateReqSendU
  simp only [pbAuthenticateReqO_ownC_eq]
  iintro ⟨Hl, %Hv⟩
  obtain ⟨hn, hp, hnil, hw⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  imodintro
  iexists (⟨req.Name', req.Password', []⟩ : AuthenticateReqC)
  isplitl [Hl Hu]
  · iapply (authenticateReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; subst hn hp; exact ⟨rfl, rfl, hw⟩

/-- **An auth-enable request's bound** (`wireSlack`). -/
theorem pbAuthEnableRequestU_wireLen (m : Unit) : (pbAuthEnableRequestU (GF := GF)).wireLen m = wireSlack := rfl

/-! ## Blank laws -/

theorem pbAuthUserAddResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserAddResponse) ⊢ (pbAuthUserAddResponseU (GF := GF)).blank l := .rfl

theorem pbAuthUserGrantRoleResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthUserGrantRoleResponse) ⊢
      (pbAuthUserGrantRoleResponseU (GF := GF)).blank l := .rfl

theorem pbAuthRoleAddResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleAddResponse) ⊢ (pbAuthRoleAddResponseU (GF := GF)).blank l := .rfl

theorem pbAuthRoleGrantPermissionResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionResponse) ⊢
      (pbAuthRoleGrantPermissionResponseU (GF := GF)).blank l := .rfl

theorem pbAuthEnableResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthEnableResponse) ⊢ (pbAuthEnableResponseU (GF := GF)).blank l := .rfl

theorem pbAuthenticateResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.AuthenticateResponse) ⊢ (pbAuthenticateResponseU (GF := GF)).blank l := .rfl

/-! ## Reader law -/

theorem pbAuthenticateResponseU_recv_view (l : Loc) (t : GoString) :
    (pbAuthenticateResponseU (GF := GF)).recv l t ⊢
      |={⊤}=> ⌜l ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthenticateResponse go!"Token" l ↦□ t := by
  show authenticateRespRecvU l t ⊢ _
  unfold authenticateRespRecvU
  simp only [pbAuthenticateRespC_roC]
  unfold authenticateRespRoC authenticateRespSubs
  iintro ⟨%c, ⟨%Hnn, ⟨%ph, -, #HT, -⟩, -, -⟩, %Hm⟩
  subst Hm
  imodintro
  simp only [authenticateRespToM]
  isplitr
  · ipureintro; exact Hnn
  · iexact HT

end defs

end EtcdGrove
end Perennial

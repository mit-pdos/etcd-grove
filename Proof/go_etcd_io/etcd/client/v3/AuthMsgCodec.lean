/-
**The Auth service's request models and `Authenticate`'s reply model as protobuf's codec** (#81 K-a2, step S6,
2026-12-04; the template `wrapperspb/StringValueCodec.lean`): `pbAuthEnableRequest`,
`pbAuthUserGrantRoleRequest`, `pbAuthRoleAddRequest` (`InvAuthConn.lean`), `pbAuthenticateRequest` and
`pbAuthenticateResponse` (`InvClientAuth.lean`), restated over their protobuf instances
(`etcdserverpb/PbAuth*Request.lean`, `PbAuthenticate*.lean`), with the bridge `CodecAtE` of each.

- `send` (every one): an owned message, the instance's `ownC`, at a content `toM` reads as the model, with no
  unknown fields; no UTF-8 conjunct (question B (ii)). The requests' old `send` gives it (`*_send_sendU`).
  `AuthenticateResponse`'s does not: the old `send` holds nothing of the `Header` sub-message (nor pins it
  nil), which the instance's `ownC` holds frozen (`optHdr`); the producer's route instead is the instance's
  intro law on the handler's literal with its frozen header (`authenticateResp_literal_sendU`).
- `recv`:
  * **frozen** (Enable, UserGrantRole, RoleAdd, AuthenticateResponse): `∃ c, roC l c ∗ ⌜toM c = m⌝`, the
    decoded message frozen by the instance's freeze law (a hypothesis, `*FreezeLaw`, #37's). The new `recv`
    gives the old one (`*_recvU_recv`: the frozen cells).
  * **owned** (`AuthenticateRequest`): its old `recvOwn` holds the `Password` field owned (the server clears
    it, CVE-2021-28235), which a frozen message cannot give: `recv` only `⌜l ≠ null⌝`, `recvOwn` the instance's
    `ownC`; the old pair follows after an update (`authenticateReq_recvU_recv`).
- `enc` (heap-free): `wireEncRel toM (marshals ∧ ufWire ∧ uf = [])` of the instance's pure encoder (for the
  reply, the unknown fields of its `Header` valid too: `authenticateRespUfValid`).

`AuthUserAddRequest` (row 23) is not here: its `send` holds the `Options` sub-message (`userOptsFalse`, a
nested `UserAddOptions` held field-wise through `auth.userOptsAt`) and its `recv` reads it, so its bridge needs
the nested-message laws (the survey's H), as `AuthRoleGrantPermissionRequest`'s.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleAddRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponseCodecOk
public import Proof.google_golang_org.protobuf.proto.WireSize

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- A present `bytes`/`string` field below `2 ^ 64` bytes is at most 11 bytes more than its contents. -/
theorem authMsgCodec_lenSize_le (bs : List w8) (h : bs.length < 2 ^ 64) : EtcdPb.lenSize bs ≤ bs.length + 11 := by
  have hv := varintSize_le_of_lt128 9 bs.length (Nat.lt_of_lt_of_le h (by decide))
  unfold EtcdPb.lenSize
  split <;> omega

/-! ## The models read off the contents, and the wire's encodings (heap-free) -/

def authEnableReqToM (_ : AuthEnableReqC) : Unit := ()
def authUserGrantRoleReqToM (c : AuthUserGrantRoleReqC) : GoString × GoString := (c.user, c.role)
def authRoleAddReqToM (c : AuthRoleAddReqC) : GoString := c.name
def authenticateReqToM (c : AuthenticateReqC) : GoString × GoString := (c.name, c.password)
def authenticateRespToM (c : AuthenticateRespC) : GoString := c.token

/-- **The encodings of an auth-enable request** (heap-free). -/
def authEnableReqEncU : Unit → List w8 → Prop :=
  wireEncRel authEnableReqToM (fun c => ufWire authEnableReqSchema c.uf ∧ c.uf = []) authEnableReqEnc
/-- **The encodings of a role grant to a user** (heap-free). -/
def authUserGrantRoleReqEncU : GoString × GoString → List w8 → Prop :=
  wireEncRel authUserGrantRoleReqToM
    (fun c => authUserGrantRoleReqStrOk c ∧ ufWire authUserGrantRoleReqSchema c.uf ∧ c.uf = [])
    authUserGrantRoleReqEnc
/-- **The encodings of a role addition** (heap-free). -/
def authRoleAddReqEncU : GoString → List w8 → Prop :=
  wireEncRel authRoleAddReqToM
    (fun c => models_lab.pbcodec.utf8Valid c.name = true ∧ ufWire authRoleAddReqSchema c.uf ∧ c.uf = [])
    authRoleAddReqEnc
/-- **The encodings of an authentication request** (heap-free). -/
def authenticateReqEncU : GoString × GoString → List w8 → Prop :=
  wireEncRel authenticateReqToM
    (fun c => authenticateReqStrOk c ∧ ufWire authenticateReqSchema c.uf ∧ c.uf = [])
    authenticateReqEnc
/-- **The encodings of an authentication reply** (heap-free): any `Header`, valid. -/
def authenticateRespEncU : GoString → List w8 → Prop :=
  wireEncRel authenticateRespToM
    (fun c => models_lab.pbcodec.utf8Valid c.token = true ∧ authenticateRespUfValid c ∧ c.uf = [])
    authenticateRespEnc

theorem authEnableReqSize_le (c : AuthEnableReqC) (h : c.uf = []) : authEnableReqSize c ≤ wireSlack := by
  unfold authEnableReqSize wireSlack; rw [h]; simp only [List.length_nil]; omega

theorem authUserGrantRoleReqSize_le (c : AuthUserGrantRoleReqC) (h : c.uf = [])
    (hw : c.user.length + c.role.length + wireSlack < grpcMsgMax) :
    authUserGrantRoleReqSize c ≤ c.user.length + c.role.length + wireSlack := by
  unfold grpcMsgMax at hw
  have h1 := authMsgCodec_lenSize_le c.user (by omega)
  have h2 := authMsgCodec_lenSize_le c.role (by omega)
  unfold authUserGrantRoleReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]; omega

theorem authRoleAddReqSize_le (c : AuthRoleAddReqC) (h : c.uf = [])
    (hw : c.name.length + wireSlack < grpcMsgMax) :
    authRoleAddReqSize c ≤ c.name.length + wireSlack := by
  unfold grpcMsgMax at hw
  have h1 := authMsgCodec_lenSize_le c.name (by omega)
  unfold authRoleAddReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]; omega

theorem authenticateReqSize_le (c : AuthenticateReqC) (h : c.uf = [])
    (hw : c.name.length + c.password.length + wireSlack < grpcMsgMax) :
    authenticateReqSize c ≤ c.name.length + c.password.length + wireSlack := by
  unfold grpcMsgMax at hw
  have h1 := authMsgCodec_lenSize_le c.name (by omega)
  have h2 := authMsgCodec_lenSize_le c.password (by omega)
  unfold authenticateReqSize wireSlack at *
  rw [h]; simp only [List.length_nil]; omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem pbAuthEnableReqO_ownC_eq : (pbAuthEnableReqO (GF := GF)).ownC = authEnableReqOwnC := rfl
theorem pbAuthUserGrantRoleReqO_ownC_eq :
    (pbAuthUserGrantRoleReqO (GF := GF)).ownC = authUserGrantRoleReqOwnC := rfl
theorem pbAuthRoleAddReqO_ownC_eq : (pbAuthRoleAddReqO (GF := GF)).ownC = authRoleAddReqOwnC := rfl
theorem pbAuthenticateReqO_ownC_eq : (pbAuthenticateReqO (GF := GF)).ownC = authenticateReqOwnC := rfl
theorem pbAuthenticateRespO_ownC_eq : (pbAuthenticateRespO (GF := GF)).ownC = authenticateRespOwnC := rfl

theorem pbHeld_authEnableReq_own (l : Loc) (c : AuthEnableReqC) :
    pbHeld (pbAuthEnableReqC (GF := GF)) pbAuthEnableReqO PbHold.own l c = authEnableReqOwnC l c := rfl
theorem pbHeld_authUserGrantRoleReq_own (l : Loc) (c : AuthUserGrantRoleReqC) :
    pbHeld (pbAuthUserGrantRoleReqC (GF := GF)) pbAuthUserGrantRoleReqO PbHold.own l c =
      authUserGrantRoleReqOwnC l c := rfl
theorem pbHeld_authRoleAddReq_own (l : Loc) (c : AuthRoleAddReqC) :
    pbHeld (pbAuthRoleAddReqC (GF := GF)) pbAuthRoleAddReqO PbHold.own l c = authRoleAddReqOwnC l c := rfl
theorem pbHeld_authenticateReq_own (l : Loc) (c : AuthenticateReqC) :
    pbHeld (pbAuthenticateReqC (GF := GF)) pbAuthenticateReqO PbHold.own l c = authenticateReqOwnC l c := rfl
theorem pbHeld_authenticateResp_own (l : Loc) (c : AuthenticateRespC) :
    pbHeld (pbAuthenticateRespC (GF := GF)) pbAuthenticateRespO PbHold.own l c = authenticateRespOwnC l c := rfl

/-! ## `AuthEnable` (frozen `recv`) -/

def authEnableReqSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthEnableReqC, (pbAuthEnableReqO (GF := GF)).ownC l c ∗ ⌜c.uf = []⌝)

def authEnableReqRecvU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthEnableReqC, (pbAuthEnableReqC (GF := GF)).data.roC l c)

instance authEnableReqRecvU_persistent (l : Loc) (m : Unit) :
    Persistent (authEnableReqRecvU (GF := GF) l m) := by
  unfold authEnableReqRecvU; simp only [pbAuthEnableReqC_roC]; infer_instance

/-- **`pbAuthEnableRequest` restated over the instance.** -/
def pbAuthEnableRequestU : ProtoMsg GF :=
  { pbAuthEnableRequest with send := authEnableReqSendU, recv := authEnableReqRecvU,
                             recv_persistent := fun l m => authEnableReqRecvU_persistent l m }

theorem pbAuthEnableRequestU_send : (pbAuthEnableRequestU (GF := GF)).send = authEnableReqSendU := rfl

/-- **`AuthEnableRequest`'s freeze law** (#37's, to come). -/
abbrev authEnableReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthEnableReqC),
    (pbAuthEnableReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthEnableReqC (GF := GF)).data.roC l c

open Iris.ProofMode in
theorem authEnableReq_send_sendU (l : Loc) (m : Unit) :
    (pbAuthEnableRequest (GF := GF)).send l m ⊢ authEnableReqSendU l m := by
  simp only [pbAuthEnableRequest]
  unfold authEnableReqSendU
  simp only [pbAuthEnableReqO_ownC_eq]
  iintro ⟨%v, Hl, %hnil⟩
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨[]⟩ : AuthEnableReqC)
  isplitl [Hl Hu]
  · iapply (authEnableReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; rfl

open Iris.ProofMode in
theorem authEnableReq_recvU_recv (l : Loc) (m : Unit) :
    authEnableReqRecvU (GF := GF) l m ⊢ (pbAuthEnableRequest (GF := GF)).recv l m := by
  simp only [pbAuthEnableRequest]
  unfold authEnableReqRecvU
  simp only [pbAuthEnableReqC_roC]
  unfold authEnableReqRoC
  iintro ⟨%c, %Hnn, -, -, -⟩
  ipureintro; exact Hnn

open Iris.ProofMode in
theorem pbAuthEnableRequestU_codecAt (hfz : authEnableReqFreezeLaw (GF := GF)) :
    (pbAuthEnableRequestU (GF := GF)).CodecAtE authEnableReqEncU pbAuthEnableReqC pbAuthEnableReqO
      authEnableReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, -, ⟨huf, -⟩, rfl⟩
    exact ⟨c, rfl, trivial, (pbAuthEnableReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbAuthEnableRequestU_send]
    unfold authEnableReqSendU
    simp only [pbAuthEnableReqO_ownC_eq]
    iintro ⟨%c, Hc, %huf⟩
    iexists PbHold.own, c
    rw [pbHeld_authEnableReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun _ => ⟨c, rfl, ⟨by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun _ => authEnableReqSize_le c huf⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact huf
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthEnableRequest)) ⊢ authEnableReqAny l
    unfold authEnableReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ _ _
    have hfz' : authEnableReqOwnC l c ⊢ |={⊤}=> authEnableReqRoC l c := hfz l c
    change authEnableReqOwnC l c ⊢ |={⊤}=> authEnableReqRecvU l (authEnableReqToM c) ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold authEnableReqRecvU
      simp only [pbAuthEnableReqC_roC]
      iexists c
      iexact Hr
    · ipureintro; trivial

/-! ## `UserGrantRole` (frozen `recv`) -/

def authUserGrantRoleReqSendU (l : Loc) (m : GoString × GoString) : IProp GF :=
  iprop(∃ c : AuthUserGrantRoleReqC, (pbAuthUserGrantRoleReqO (GF := GF)).ownC l c ∗
    ⌜authUserGrantRoleReqToM c = m ∧ c.uf = []⌝)

def authUserGrantRoleReqRecvU (l : Loc) (m : GoString × GoString) : IProp GF :=
  iprop(∃ c : AuthUserGrantRoleReqC, (pbAuthUserGrantRoleReqC (GF := GF)).data.roC l c ∗
    ⌜authUserGrantRoleReqToM c = m⌝)

instance authUserGrantRoleReqRecvU_persistent (l : Loc) (m : GoString × GoString) :
    Persistent (authUserGrantRoleReqRecvU (GF := GF) l m) := by
  unfold authUserGrantRoleReqRecvU; simp only [pbAuthUserGrantRoleReqC_roC]; infer_instance

/-- **`pbAuthUserGrantRoleRequest` restated over the instance.** -/
def pbAuthUserGrantRoleRequestU : ProtoMsg GF :=
  { pbAuthUserGrantRoleRequest with send := authUserGrantRoleReqSendU, recv := authUserGrantRoleReqRecvU,
                                    recv_persistent := fun l m => authUserGrantRoleReqRecvU_persistent l m }

theorem pbAuthUserGrantRoleRequestU_send :
    (pbAuthUserGrantRoleRequestU (GF := GF)).send = authUserGrantRoleReqSendU := rfl

/-- **`AuthUserGrantRoleRequest`'s freeze law** (#37's, to come). -/
abbrev authUserGrantRoleReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthUserGrantRoleReqC),
    (pbAuthUserGrantRoleReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthUserGrantRoleReqC (GF := GF)).data.roC l c

open Iris.ProofMode in
theorem authUserGrantRoleReq_send_sendU (l : Loc) (m : GoString × GoString) :
    (pbAuthUserGrantRoleRequest (GF := GF)).send l m ⊢ authUserGrantRoleReqSendU l m := by
  simp only [pbAuthUserGrantRoleRequest]
  unfold authUserGrantRoleReqSendU
  simp only [pbAuthUserGrantRoleReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨h1, h2, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.User', v.Role', []⟩ : AuthUserGrantRoleReqC)
  isplitl [Hl Hu]
  · iapply (authUserGrantRoleReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro
    refine ⟨?_, rfl⟩
    simp only [authUserGrantRoleReqToM]
    rw [h1, h2]

open Iris.ProofMode in
theorem authUserGrantRoleReq_recvU_recv (l : Loc) (m : GoString × GoString) :
    authUserGrantRoleReqRecvU (GF := GF) l m ⊢ (pbAuthUserGrantRoleRequest (GF := GF)).recv l m := by
  simp only [pbAuthUserGrantRoleRequest]
  unfold authUserGrantRoleReqRecvU auth.userGrantRoleReqIs
  simp only [pbAuthUserGrantRoleReqC_roC]
  unfold authUserGrantRoleReqRoC authUserGrantRoleReqCells authUserGrantRoleReqFields
  iintro ⟨%c, ⟨%Hnn, ⟨#HU, #HR⟩, -, -⟩, %Hm⟩
  subst Hm
  simp only [authUserGrantRoleReqToM]
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexact HU
  · iexact HR

open Iris.ProofMode in
theorem pbAuthUserGrantRoleRequestU_codecAt (hfz : authUserGrantRoleReqFreezeLaw (GF := GF)) :
    (pbAuthUserGrantRoleRequestU (GF := GF)).CodecAtE authUserGrantRoleReqEncU pbAuthUserGrantRoleReqC
      pbAuthUserGrantRoleReqO authUserGrantRoleReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨hok, huf, -⟩, rfl⟩
    exact ⟨c, rfl, hok, (pbAuthUserGrantRoleReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbAuthUserGrantRoleRequestU_send]
    unfold authUserGrantRoleReqSendU
    simp only [pbAuthUserGrantRoleReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_authUserGrantRoleReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun hw => authUserGrantRoleReqSize_le c huf hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleRequest)) ⊢ authUserGrantRoleReqAny l
    unfold authUserGrantRoleReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ _ _
    have hfz' : authUserGrantRoleReqOwnC l c ⊢ |={⊤}=> authUserGrantRoleReqRoC l c := hfz l c
    change authUserGrantRoleReqOwnC l c ⊢
      |={⊤}=> authUserGrantRoleReqRecvU l (authUserGrantRoleReqToM c) ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold authUserGrantRoleReqRecvU
      simp only [pbAuthUserGrantRoleReqC_roC]
      iexists c
      isplitl [Hr]
      · iexact Hr
      · ipureintro; rfl
    · ipureintro; trivial

/-! ## `RoleAdd` (frozen `recv`) -/

def authRoleAddReqSendU (l : Loc) (m : GoString) : IProp GF :=
  iprop(∃ c : AuthRoleAddReqC, (pbAuthRoleAddReqO (GF := GF)).ownC l c ∗ ⌜authRoleAddReqToM c = m ∧ c.uf = []⌝)

def authRoleAddReqRecvU (l : Loc) (m : GoString) : IProp GF :=
  iprop(∃ c : AuthRoleAddReqC, (pbAuthRoleAddReqC (GF := GF)).data.roC l c ∗ ⌜authRoleAddReqToM c = m⌝)

instance authRoleAddReqRecvU_persistent (l : Loc) (m : GoString) :
    Persistent (authRoleAddReqRecvU (GF := GF) l m) := by
  unfold authRoleAddReqRecvU; simp only [pbAuthRoleAddReqC_roC]; infer_instance

/-- **`pbAuthRoleAddRequest` restated over the instance.** -/
def pbAuthRoleAddRequestU : ProtoMsg GF :=
  { pbAuthRoleAddRequest with send := authRoleAddReqSendU, recv := authRoleAddReqRecvU,
                              recv_persistent := fun l m => authRoleAddReqRecvU_persistent l m }

theorem pbAuthRoleAddRequestU_send : (pbAuthRoleAddRequestU (GF := GF)).send = authRoleAddReqSendU := rfl

/-- **`AuthRoleAddRequest`'s freeze law** (#37's, to come). -/
abbrev authRoleAddReqFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthRoleAddReqC),
    (pbAuthRoleAddReqO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthRoleAddReqC (GF := GF)).data.roC l c

open Iris.ProofMode in
theorem authRoleAddReq_send_sendU (l : Loc) (m : GoString) :
    (pbAuthRoleAddRequest (GF := GF)).send l m ⊢ authRoleAddReqSendU l m := by
  simp only [pbAuthRoleAddRequest]
  unfold authRoleAddReqSendU
  simp only [pbAuthRoleAddReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨h1, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.Name', []⟩ : AuthRoleAddReqC)
  isplitl [Hl Hu]
  · iapply (authRoleAddReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro; exact ⟨h1, rfl⟩

open Iris.ProofMode in
theorem authRoleAddReq_recvU_recv (l : Loc) (m : GoString) :
    authRoleAddReqRecvU (GF := GF) l m ⊢ (pbAuthRoleAddRequest (GF := GF)).recv l m := by
  simp only [pbAuthRoleAddRequest]
  unfold authRoleAddReqRecvU auth.roleAddReqIs
  simp only [pbAuthRoleAddReqC_roC]
  unfold authRoleAddReqRoC authRoleAddReqCells authRoleAddReqFields
  iintro ⟨%c, ⟨%Hnn, #HN, -, -⟩, %Hm⟩
  subst Hm
  simp only [authRoleAddReqToM]
  isplitr
  · ipureintro; exact Hnn
  · iexact HN

open Iris.ProofMode in
theorem pbAuthRoleAddRequestU_codecAt (hfz : authRoleAddReqFreezeLaw (GF := GF)) :
    (pbAuthRoleAddRequestU (GF := GF)).CodecAtE authRoleAddReqEncU pbAuthRoleAddReqC pbAuthRoleAddReqO
      authRoleAddReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨hok, huf, -⟩, rfl⟩
    exact ⟨c, rfl, hok, (pbAuthRoleAddReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbAuthRoleAddRequestU_send]
    unfold authRoleAddReqSendU
    simp only [pbAuthRoleAddReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_authRoleAddReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun hw => authRoleAddReqSize_le c huf hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddRequest)) ⊢ authRoleAddReqAny l
    unfold authRoleAddReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ _ _
    have hfz' : authRoleAddReqOwnC l c ⊢ |={⊤}=> authRoleAddReqRoC l c := hfz l c
    change authRoleAddReqOwnC l c ⊢ |={⊤}=> authRoleAddReqRecvU l (authRoleAddReqToM c) ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold authRoleAddReqRecvU
      simp only [pbAuthRoleAddReqC_roC]
      iexists c
      isplitl [Hr]
      · iexact Hr
      · ipureintro; rfl
    · ipureintro; trivial

/-! ## `Authenticate`'s request (owned `recv`) -/

open Iris.ProofMode in
theorem authenticateReqOwnC_nn (l : Loc) (c : AuthenticateReqC) :
    authenticateReqOwnC (GF := GF) l c ⊢ authenticateReqOwnC l c ∗ ⌜l ≠ null⌝ := by
  unfold authenticateReqOwnC authenticateReqOwnAt
  iintro ⟨%sc, %v, Hl, Hv, %Hs⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  isplitl
  · iexists sc, v
    isplitl [Hl]
    · iexact Hl
    isplitl [Hv]
    · iexact Hv
    · ipureintro; exact Hs
  · ipureintro; exact Hnn

def authenticateReqSendU (l : Loc) (m : GoString × GoString) : IProp GF :=
  iprop(∃ c : AuthenticateReqC, (pbAuthenticateReqO (GF := GF)).ownC l c ∗
    ⌜authenticateReqToM c = m ∧ c.uf = []⌝)

/-- **A received `*AuthenticateRequest`** (restated): not `null`; the message itself is `recvOwn`'s. -/
def authenticateReqRecvU (l : Loc) (_ : GoString × GoString) : IProp GF := iprop(⌜l ≠ null⌝)

/-- **What the receiver owns of a received `*AuthenticateRequest` holding `m`** (restated): the whole
message, owned (the server clears its `Password`). -/
def authenticateReqRecvOwnU (l : Loc) (m : GoString × GoString) : IProp GF :=
  iprop(∃ c : AuthenticateReqC, (pbAuthenticateReqO (GF := GF)).ownC l c ∗ ⌜authenticateReqToM c = m⌝)

/-- **`pbAuthenticateRequest` restated over the instance.** -/
def pbAuthenticateRequestU : ProtoMsg GF :=
  { pbAuthenticateRequest with send := authenticateReqSendU, recv := authenticateReqRecvU,
                               recv_persistent := fun _ _ => by unfold authenticateReqRecvU; infer_instance,
                               recvOwn := authenticateReqRecvOwnU }

theorem pbAuthenticateRequestU_send :
    (pbAuthenticateRequestU (GF := GF)).send = authenticateReqSendU := rfl

open Iris.ProofMode in
theorem authenticateReq_send_sendU (l : Loc) (m : GoString × GoString) :
    (pbAuthenticateRequest (GF := GF)).send l m ⊢ authenticateReqSendU l m := by
  simp only [pbAuthenticateRequest]
  unfold authenticateReqSendU
  simp only [pbAuthenticateReqO_ownC_eq]
  iintro ⟨%v, Hl, %Hv⟩
  obtain ⟨h1, h2, hnil⟩ := Hv
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨v.Name', v.Password', []⟩ : AuthenticateReqC)
  isplitl [Hl Hu]
  · iapply (authenticateReqOwnC_intro l v (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    · iexact Hu
  · ipureintro
    refine ⟨?_, rfl⟩
    simp only [authenticateReqToM]
    rw [h1, h2]

open Iris.ProofMode in
/-- **The restated `recv` and `recvOwn` give the old ones** (after an update: the `Name` cell persisted). -/
theorem authenticateReq_recvU_recv (l : Loc) (m : GoString × GoString) :
    authenticateReqRecvU (GF := GF) l m ∗ authenticateReqRecvOwnU l m ⊢
      |={⊤}=> (pbAuthenticateRequest (GF := GF)).recv l m ∗ (pbAuthenticateRequest (GF := GF)).recvOwn l m := by
  simp only [pbAuthenticateRequest]
  unfold authenticateReqRecvU authenticateReqRecvOwnU
  simp only [pbAuthenticateReqO_ownC_eq]
  unfold authenticateReqOwnC authenticateReqOwnAt authenticateReqOwnV
  iintro ⟨%Hnn, %c, ⟨%sc, %v, Hl, ⟨-, %Hv⟩, -⟩, %Hm⟩
  obtain ⟨h1, h2, -⟩ := Hv
  subst Hm
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨-, HN, HP, -, -, -⟩
  imod (typedPointsto_dfractional (GF := GF) _ v.Name').dfractional_persist _ $$ HN with #HN
  imodintro
  simp only [authenticateReqToM]
  rw [← h1, ← h2]
  isplitr
  · isplitr
    · ipureintro; exact Hnn
    · iexact HN
  · iexact HP

open Iris.ProofMode in
theorem pbAuthenticateRequestU_codecAt :
    (pbAuthenticateRequestU (GF := GF)).CodecAtE authenticateReqEncU pbAuthenticateReqC pbAuthenticateReqO
      authenticateReqToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨hok, huf, -⟩, rfl⟩
    exact ⟨c, rfl, hok, (pbAuthenticateReqC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbAuthenticateRequestU_send]
    unfold authenticateReqSendU
    simp only [pbAuthenticateReqO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, huf⟩ := Hv
    iexists PbHold.own, c
    rw [pbHeld_authenticateReq_own]
    isplitr
    · ipureintro
      exact ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, by rw [huf]; exact ufWire_nil _, huf⟩, rfl⟩,
        fun hw => authenticateReqSize_le c huf hw⟩
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, huf⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthenticateRequest)) ⊢ authenticateReqAny l
    unfold authenticateReqAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ _ _
    change authenticateReqOwnC l c ⊢
      |={⊤}=> authenticateReqRecvU l (authenticateReqToM c) ∗ authenticateReqRecvOwnU l (authenticateReqToM c)
    iintro H
    icases authenticateReqOwnC_nn l c $$ H with ⟨H, %Hnn⟩
    imodintro
    unfold authenticateReqRecvU authenticateReqRecvOwnU
    simp only [pbAuthenticateReqO_ownC_eq]
    isplitr
    · ipureintro; exact Hnn
    · iexists c
      isplitl [H]
      · iexact H
      · ipureintro; rfl

/-! ## `Authenticate`'s reply (owned `send`, frozen `recv`) -/

/-- **A sender's `*AuthenticateResponse` holding the token `t`** (restated): owned (its `Header` frozen or
nil, as the instance holds it), no unknown fields. -/
def authenticateRespSendU (l : Loc) (t : GoString) : IProp GF :=
  iprop(∃ c : AuthenticateRespC, (pbAuthenticateRespO (GF := GF)).ownC l c ∗
    ⌜authenticateRespToM c = t ∧ c.uf = []⌝)

/-- **A received `*AuthenticateResponse` holding the token `t`** (restated): frozen. -/
def authenticateRespRecvU (l : Loc) (t : GoString) : IProp GF :=
  iprop(∃ c : AuthenticateRespC, (pbAuthenticateRespC (GF := GF)).data.roC l c ∗ ⌜authenticateRespToM c = t⌝)

instance authenticateRespRecvU_persistent (l : Loc) (t : GoString) :
    Persistent (authenticateRespRecvU (GF := GF) l t) := by
  unfold authenticateRespRecvU; simp only [pbAuthenticateRespC_roC]; infer_instance

/-- **`pbAuthenticateResponse` restated over the instance.** -/
def pbAuthenticateResponseU : ProtoMsg GF :=
  { pbAuthenticateResponse with send := authenticateRespSendU, recv := authenticateRespRecvU,
                                recv_persistent := fun l m => authenticateRespRecvU_persistent l m }

theorem pbAuthenticateResponseU_send :
    (pbAuthenticateResponseU (GF := GF)).send = authenticateRespSendU := rfl

/-- **`AuthenticateResponse`'s freeze law** (#37's, to come). -/
abbrev authenticateRespFreezeLaw : Prop :=
  ∀ (l : Loc) (c : AuthenticateRespC),
    (pbAuthenticateRespO (GF := GF)).ownC l c ⊢ |={⊤}=> (pbAuthenticateRespC (GF := GF)).data.roC l c

open Iris.ProofMode in
/-- **The producer's route to the restated `send`** (the old `send` does not give it: it holds nothing of
the `Header`): the handler's literal, its `Header` frozen or nil, no unknown fields. -/
theorem authenticateResp_literal_sendU (l : Loc) (v : etcdserverpb.AuthenticateResponse) (oh : Option HdrC)
    (t : GoString) (ht : v.Token' = t) (hnil : v.unknownFields' = slice.nil) :
    l ↦ v ∗ optHdr (GF := GF) v.Header' oh ⊢ authenticateRespSendU l t := by
  unfold authenticateRespSendU
  simp only [pbAuthenticateRespO_ownC_eq]
  iintro ⟨Hl, Hh⟩
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hnil]
  iexists (⟨oh, v.Token', []⟩ : AuthenticateRespC)
  isplitl [Hl Hh Hu]
  · iapply (authenticateRespOwnC_intro l v oh (DFrac.own 1) [] (ufWire_nil _))
    isplitl [Hl]
    · iexact Hl
    isplitl [Hh]
    · iexact Hh
    · iexact Hu
  · ipureintro; exact ⟨ht, rfl⟩

open Iris.ProofMode in
/-- **The restated `recv` gives the old one** (the frozen `Token` cell). -/
theorem authenticateResp_recvU_recv (l : Loc) (t : GoString) :
    authenticateRespRecvU (GF := GF) l t ⊢ (pbAuthenticateResponse (GF := GF)).recv l t := by
  simp only [pbAuthenticateResponse]
  unfold authenticateRespRecvU
  simp only [pbAuthenticateRespC_roC]
  unfold authenticateRespRoC authenticateRespSubs
  iintro ⟨%c, ⟨%Hnn, ⟨%ph, -, #HT, -⟩, -, -⟩, %Hm⟩
  subst Hm
  simp only [authenticateRespToM]
  isplitr
  · ipureintro; exact Hnn
  · iexact HT

open Iris.ProofMode in
/-- An owned `AuthenticateResponse`'s unknown fields (its own and its `Header`'s) are valid. -/
theorem authenticateRespOwnC_valid (l : Loc) (c : AuthenticateRespC) :
    authenticateRespOwnC (GF := GF) l c ⊢ authenticateRespOwnC l c ∗ ⌜authenticateRespUfValid c⌝ := by
  unfold authenticateRespOwnC
  iintro ⟨%sc, %ph, H⟩
  ihave %Hv := authenticateRespOwnP_valid l c sc ph $$ H
  isplitl
  · iexists sc, ph; iexact H
  · ipureintro; exact Hv

open Iris.ProofMode in
/-- **`Authenticate`'s reply model, restated, is protobuf's codec at `pbAuthenticateRespC`** (given the
instance's freeze law). -/
theorem pbAuthenticateResponseU_codecAt (hfz : authenticateRespFreezeLaw (GF := GF)) :
    (pbAuthenticateResponseU (GF := GF)).CodecAtE authenticateRespEncU pbAuthenticateRespC
      pbAuthenticateRespO authenticateRespToM := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m bs ⟨c, rfl, ⟨hok, huf, -⟩, rfl⟩
    exact ⟨c, rfl, hok, (pbAuthenticateRespC_ufValid c).2 huf, rfl⟩
  · intro l m
    rw [pbAuthenticateResponseU_send]
    unfold authenticateRespSendU
    simp only [pbAuthenticateRespO_ownC_eq]
    iintro ⟨%c, Hc, %Hv⟩
    obtain ⟨rfl, hnil⟩ := Hv
    icases authenticateRespOwnC_valid l c $$ Hc with ⟨Hc, %Hval⟩
    iexists PbHold.own, c
    rw [pbHeld_authenticateResp_own]
    isplitr
    · ipureintro
      refine ⟨rfl, fun hm => ⟨c, rfl, ⟨hm, Hval, hnil⟩, rfl⟩, fun hw => ?_⟩
      exact absurd hw (Nat.lt_irrefl _)
    isplitl [Hc]
    · iexact Hc
    · iintro H
      iexists c
      isplitl [H]
      · iexact H
      · ipureintro; exact ⟨rfl, hnil⟩
  · intro l
    change iprop(l ↦ (zero_val etcdserverpb.AuthenticateResponse)) ⊢ authenticateRespAny l
    unfold authenticateRespAny
    iintro H; iexists _; iexact H
  · intro l
    exact .rfl
  · intro l c _ _ _
    have hfz' : authenticateRespOwnC l c ⊢ |={⊤}=> authenticateRespRoC l c := hfz l c
    change authenticateRespOwnC l c ⊢
      |={⊤}=> authenticateRespRecvU l (authenticateRespToM c) ∗ iprop(True)
    iintro H
    ihave Hr := hfz' $$ H
    imod Hr with Hr
    imodintro
    isplitl
    · unfold authenticateRespRecvU
      simp only [pbAuthenticateRespC_roC]
      iexists c
      isplitl [Hr]
      · iexact Hr
      · ipureintro; rfl
    · ipureintro; trivial

end defs

end EtcdGrove
end Perennial

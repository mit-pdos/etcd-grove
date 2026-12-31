/-
**What the Auth service's handlers have of a received admin request** (#101 item 6, 2026-12-21; #91,
2026-12-23): the received models (`client/v3`'s `auth<X>ReqRecvU`, `authUserAddReqRecvOwnU`) are the codec's
message, which `EtcdServer.<X>` takes: frozen, or for `UserAdd` owned. The models of `client/v3/InvAuthAdmin.lean`
are the codec's message by definition and need no law. Each law also gives the size bound the methods take
(`reqSizeMax`), from the received one (`reqSize_of_grpc`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ReqSizeGrpc
public import Proof.go_etcd_io.etcd.client.v3.AuthGrantPermCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthMsgCodec
public import Proof.go_etcd_io.etcd.client.v3.AuthUserAddCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDecoded
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A received enable request is the codec's frozen message. -/
theorem authEnableReqRecvU_ro (r : Loc) (m : Unit) :
    authEnableReqRecvU (GF := GF) r m ⊢
      ∃ c, authEnableReqRoC r c ∗ ⌜authEnableReqSize c < reqSizeMax⌝ := by
  unfold authEnableReqRecvU
  simp only [pbAuthEnableReqC_roC]
  iintro ⟨%c, #H, %h⟩
  iexists c
  iframe H
  ipureintro; exact reqSize_of_grpc h.2

/-- A received role addition is the codec's frozen message of its name. -/
theorem authRoleAddReqRecvU_ro (r : Loc) (m : GoString) :
    authRoleAddReqRecvU (GF := GF) r m ⊢
      ∃ c, authRoleAddReqRoC r c ∗ ⌜c.name = m ∧ authRoleAddReqSize c < reqSizeMax⌝ := by
  unfold authRoleAddReqRecvU
  simp only [pbAuthRoleAddReqC_roC]
  iintro ⟨%c, #H, %h⟩
  iexists c
  iframe H
  ipureintro; exact ⟨h.1, reqSize_of_grpc h.2.2⟩

/-- A received role grant is the codec's frozen message of its user and role. -/
theorem authUserGrantRoleReqRecvU_ro (r : Loc) (m : GoString × GoString) :
    authUserGrantRoleReqRecvU (GF := GF) r m ⊢
      ∃ c, authUserGrantRoleReqRoC r c ∗ ⌜c.user = m.1 ∧ c.role = m.2 ∧
        authUserGrantRoleReqSize c < reqSizeMax⌝ := by
  unfold authUserGrantRoleReqRecvU
  simp only [pbAuthUserGrantRoleReqC_roC]
  iintro ⟨%c, #H, %h⟩
  obtain ⟨rfl, -, hs⟩ := h
  iexists c
  iframe H
  ipureintro; exact ⟨rfl, rfl, reqSize_of_grpc hs⟩

/-- A received permission grant is the codec's frozen message of its role and permission (present). -/
theorem authRoleGrantPermissionReqRecvU_ro (r : Loc) (m : GoString × auth.PermW) :
    authRoleGrantPermissionReqRecvU (GF := GF) r m ⊢
      ∃ c, authRoleGrantPermissionReqRoC r c ∗ ⌜c.name = m.1 ∧ c.perm.map apply.permOfC = some m.2 ∧
        (∀ p, c.perm = some p → apply.keyFits p.key) ∧ authRoleGrantPermissionReqSize c < reqSizeMax⌝ := by
  unfold authRoleGrantPermissionReqRecvU
  simp only [pbAuthRoleGrantPermissionReqC_roC]
  iintro ⟨%c, #H, %h⟩
  obtain ⟨h, ⟨p, hp, hk⟩, -, hs⟩ := h
  subst h
  iexists c
  iframe H
  ipureintro
  refine ⟨rfl, ?_, ?_, reqSize_of_grpc hs⟩
  · simp [authRoleGrantPermissionReqToM, grPermWOf, apply.permOfC, hp]
  · intro q hq
    rw [hp] at hq
    cases hq
    exact hk

/-- A received user addition is owned as the codec's message: no hashed password, `NoPassword` false. -/
theorem authUserAddReqRecvOwnU_own (r : Loc) (m : UserAddW) :
    authUserAddReqRecvOwnU (GF := GF) r m ⊢
      ∃ c, authUserAddReqOwnC r c ∗ ⌜c.name = m.name ∧ c.password = m.pw ∧ c.hashedPassword = [] ∧
        (c.options.map UserAddOptsC.noPassword).getD false = false ∧
        authUserAddReqSize c < reqSizeMax⌝ := by
  have e : ∀ c : AuthUserAddReqC, (pbAuthUserAddReqO (GF := GF)).ownC r c ⊢ authUserAddReqOwnC r c :=
    fun _ => .rfl
  unfold authUserAddReqRecvOwnU
  iintro ⟨%c, H, %h⟩
  obtain ⟨h, ⟨hh, ho⟩, -, hs⟩ := h
  subst h
  iexists c
  isplitl [H]
  · iapply e $$ H
  ipureintro
  refine ⟨rfl, rfl, hh, ?_, reqSize_of_grpc hs⟩
  rcases hc : c.options with _ | o
  · rfl
  · exact ho o hc

end laws

end v3rpc
end EtcdGrove
end Perennial

/-
**What an auth query's messages ask and answer** (#102 item 5): for each of the five methods, the query (`auth.AuthQuery`)
its request's wire content asks and the answer its response's holds (`AuthQueryRpc`). Heap-free: the member's spec
(`etcdAuthQuerySpecW`), the service table's entry (`etcdAuthQuerySpecV`) and the client read the messages through it.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthQueryReq

@[expose] public section

namespace Perennial
namespace EtcdGrove

/-- **An auth query's method**: the query `q m` the request's content `m` asks, the answer `ans m c` the response's
content `c` holds. -/
structure AuthQueryRpc (ReqC RespC : Type) where
  q : ReqC → auth.AuthQuery
  ans : ∀ m : ReqC, RespC → (q m).Ans

/-- `Auth/UserGet`: the user named, its roles. -/
@[reducible] def authQUserGet : AuthQueryRpc EtcdPb.AuthUserGetReqC EtcdPb.AuthUserGetRespC :=
  ⟨fun m => .userGet m.name, fun _ c => c.roles⟩

/-- `Auth/UserList`: the users' names. -/
@[reducible] def authQUserList : AuthQueryRpc EtcdPb.AuthUserListReqC EtcdPb.AuthUserListRespC :=
  ⟨fun _ => .userList, fun _ c => c.users⟩

/-- `Auth/RoleGet`: the role named, its permissions. -/
@[reducible] def authQRoleGet : AuthQueryRpc EtcdPb.AuthRoleGetReqC EtcdPb.AuthRoleGetRespC :=
  ⟨fun m => .roleGet m.role, fun _ c => c.perm.map (fun k => (⟨k.permType, k.key, k.rangeEnd⟩ : auth.PermW))⟩

/-- `Auth/RoleList`: the roles' names. -/
@[reducible] def authQRoleList : AuthQueryRpc EtcdPb.AuthRoleListReqC EtcdPb.AuthRoleListRespC :=
  ⟨fun _ => .roleList, fun _ c => c.roles⟩

/-- `Auth/AuthStatus`: whether auth is on, and the auth revision. -/
@[reducible] def authQAuthStatus : AuthQueryRpc EtcdPb.AuthStatusReqC EtcdPb.AuthStatusRespC :=
  ⟨fun _ => .authStatus, fun _ c => (c.enabled, c.authRevision)⟩

end EtcdGrove
end Perennial

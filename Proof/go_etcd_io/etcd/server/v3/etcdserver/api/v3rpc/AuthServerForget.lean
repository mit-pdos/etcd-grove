/-
**The `*AuthServer`'s admin methods' specs give the ones that keep only the server's error** (#101 item 6,
2026-12-22): each `AuthServer.<M>.spec` that answers `authWrapOutW` implies `authWrapSpec` at its name, its form until
then (`authWrapSpec_of_W`, `InvAuthServer.lean`); a caller that does not look at the error goes through these.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__RoleAdd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__UserGrantRole
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__RoleGrantPermission
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__AuthEnable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__AuthDisable
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__UserDelete
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__UserRevokeRole
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__RoleRevokePermission
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__RoleDelete
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__UserAdd
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer__UserChangePassword

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section forget
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.AuthServer.RoleAdd.spec_forget
    (h : v3rpc.AuthServer.RoleAdd.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"RoleAdd" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.UserGrantRole.spec_forget
    (h : v3rpc.AuthServer.UserGrantRole.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"UserGrantRole" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.RoleGrantPermission.spec_forget
    (h : v3rpc.AuthServer.RoleGrantPermission.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"RoleGrantPermission" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.AuthEnable.spec_forget
    (h : v3rpc.AuthServer.AuthEnable.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"AuthEnable" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.AuthDisable.spec_forget
    (h : v3rpc.AuthServer.AuthDisable.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"AuthDisable" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.UserDelete.spec_forget
    (h : v3rpc.AuthServer.UserDelete.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"UserDelete" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.UserRevokeRole.spec_forget
    (h : v3rpc.AuthServer.UserRevokeRole.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"UserRevokeRole" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.RoleRevokePermission.spec_forget
    (h : v3rpc.AuthServer.RoleRevokePermission.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"RoleRevokePermission" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.RoleDelete.spec_forget
    (h : v3rpc.AuthServer.RoleDelete.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"RoleDelete" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.UserAdd.spec_forget
    (h : v3rpc.AuthServer.UserAdd.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"UserAdd" :=
  v3rpc.authWrapSpec_of_W _ h

theorem v3rpc.AuthServer.UserChangePassword.spec_forget
    (h : v3rpc.AuthServer.UserChangePassword.spec (GF := GF) (hG := hG)) :
    v3rpc.authWrapSpec (GF := GF) (hG := hG) go!"UserChangePassword" :=
  v3rpc.authWrapSpec_of_W _ h

end forget

end EtcdGrove
end Perennial

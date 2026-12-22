/- Lean-first (no Rocq counterpart).

# The admin calls of the `authAdmin` workload, linked (#101 item 6, option 2, stage (D), 2026-12-21)

The eleven `Auth_<M>_dist.specO` (an admin call whose history update is persistent, or fired at most once on a
one-attempt client) over the client's `authClient.<M>` proofs, and `New_user_dist.specO`/`New_anon_dist.specO` (the
client and its retry bound) over `clientv3.New`'s: for `RunAuthAdmin`'s linking module.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.context.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserAddDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserGrantRoleDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleAddDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleGrantPermissionDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthAuthEnableDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthAuthDisableDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserDeleteDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserRevokeRoleDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleRevokePermissionDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleDeleteDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserChangePasswordDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewUserDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewAnonDistO

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open etcd_dist

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem wp_Auth_UserAdd_distO [HasExt reflectExt] : etcd_dist.authd.Auth_UserAdd_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_UserAdd_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_UserAdd

theorem wp_Auth_UserGrantRole_distO [HasExt reflectExt] : etcd_dist.authd.Auth_UserGrantRole_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_UserGrantRole_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_UserGrantRole

theorem wp_Auth_RoleAdd_distO [HasExt reflectExt] : etcd_dist.authd.Auth_RoleAdd_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_RoleAdd_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_RoleAdd

theorem wp_Auth_RoleGrantPermission_distO [HasExt reflectExt] : etcd_dist.authd.Auth_RoleGrantPermission_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_RoleGrantPermission_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_RoleGrantPermission

theorem wp_Auth_AuthEnable_distO [HasExt reflectExt] : etcd_dist.authd.Auth_AuthEnable_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_AuthEnable_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_AuthEnable

theorem wp_Auth_AuthDisable_distO [HasExt reflectExt] : etcd_dist.authd.Auth_AuthDisable_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_AuthDisable_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_AuthDisable

theorem wp_Auth_UserDelete_distO [HasExt reflectExt] : etcd_dist.authd.Auth_UserDelete_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_UserDelete_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_UserDelete

theorem wp_Auth_UserRevokeRole_distO [HasExt reflectExt] : etcd_dist.authd.Auth_UserRevokeRole_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_UserRevokeRole_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_UserRevokeRole

theorem wp_Auth_RoleRevokePermission_distO [HasExt reflectExt] : etcd_dist.authd.Auth_RoleRevokePermission_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_RoleRevokePermission_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_RoleRevokePermission

theorem wp_Auth_RoleDelete_distO [HasExt reflectExt] : etcd_dist.authd.Auth_RoleDelete_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_RoleDelete_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_RoleDelete

theorem wp_Auth_UserChangePassword_distO [HasExt reflectExt] : etcd_dist.authd.Auth_UserChangePassword_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_UserChangePassword_dist.wp_proofO Perennial.EtcdGrove.client.v3.authClient.wp_UserChangePassword

theorem wp_New_user_distO [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    etcd_dist.authd.New_user_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.New_user_dist.wp_proofO client.v3.clientv3.wp_New context.wp_ErrAny

theorem wp_New_anon_distO [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    etcd_dist.authd.New_anon_dist.specO (GF := GF) (hG := hG) :=
  etcd_dist.authd.New_anon_dist.wp_proofO client.v3.clientv3.wp_New

end links

end etcd_dist_client
end EtcdGrove
end Perennial

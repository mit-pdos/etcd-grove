/- Lean-first (no Rocq counterpart).

# The five auth queries of the `authAdmin` workload, linked (#102 item 5, 2026-12-22)

The `Auth_<M>_dist.spec`s over the client's `authClient.<M>` proofs, for `RunAuthAdmin`'s linking module.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserGetDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthUserListDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleGetDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthRoleListDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthAuthStatusDist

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

theorem wp_Auth_UserGet_dist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : etcd_dist.authd.Auth_UserGet_dist.spec (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_UserGet_dist.wp_proof Perennial.EtcdGrove.client.v3.authClient.wp_UserGet

theorem wp_Auth_UserList_dist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : etcd_dist.authd.Auth_UserList_dist.spec (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_UserList_dist.wp_proof Perennial.EtcdGrove.client.v3.authClient.wp_UserList

theorem wp_Auth_RoleGet_dist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : etcd_dist.authd.Auth_RoleGet_dist.spec (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_RoleGet_dist.wp_proof Perennial.EtcdGrove.client.v3.authClient.wp_RoleGet

theorem wp_Auth_RoleList_dist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : etcd_dist.authd.Auth_RoleList_dist.spec (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_RoleList_dist.wp_proof Perennial.EtcdGrove.client.v3.authClient.wp_RoleList

theorem wp_Auth_AuthStatus_dist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : etcd_dist.authd.Auth_AuthStatus_dist.spec (GF := GF) (hG := hG) :=
  etcd_dist.authd.Auth_AuthStatus_dist.wp_proof Perennial.EtcdGrove.client.v3.authClient.wp_AuthStatus

end links

end etcd_dist_client
end EtcdGrove
end Perennial

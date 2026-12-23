/- Lean-first (no Rocq counterpart).

# The authAdmin workload's orchestrator, linked (#101 item 6)

`RunAuthAdmin.spec` from `RunAuthAdmin.wp_proof`, over its helpers' proofs (`aaReq` over `aaErr`; `aaGrant`,
`aaGrantUser`, `aaRevoked` over `aaReq`, `aaUse` over `aaErr` and `aaPermitted`, the admin calls' `.specO` and the auth-on KV interim contracts),
`PrincipalsLinked`'s `wp_newClientA`/`wp_newUserClient`, `ended`, `strconv.Itoa`, and `AuthAdminDistLinked`'s
`wp_Auth_<M>_distO`, and `AuthAdminQueriesLinked`'s `wp_aaAnswers` and `wp_aaNotAdmin`. `MainReady`'s authAdmin arm takes it (`DispatchLinked`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.LinkMembers
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PrincipalsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminDistLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunAuthAdmin
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminQueriesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaErr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaGrant
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaGrantUser
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaUse
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaRevoked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPwRefused
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newUserClientF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewUserDistF
public import Proof.golang_org.x.crypto.bcrypt.NoCollision
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPermitted
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVGetOnDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPutOnDist
public import Proof.go_etcd_io.etcd.client.v3.WithRange
public import Proof.go_uber_org.zap.NewNop
public import Proof.strconv.Itoa
public import Proof.context.WithTimeoutBackgroundMd
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Perennial.Proof.context.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [auth_sem : github_com.mit_pdos.etcd_grove.examples.lib.authwork.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [rem_sem : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [NaInvG GF]

/-- A request with its own timeout context and its error, linked. -/
theorem wp_aaErrD [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : aaErr.spec (GF := GF) (hG := hG) :=
  aaErr.wp_proof context.WithTimeoutBackgroundMd.wp_proof context.wp_ErrAny

/-- An administration request with its own timeout context, linked. -/
theorem wp_aaReqD [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : aaReq.spec (GF := GF) (hG := hG) :=
  aaReq.wp_proof wp_aaErrD

/-- **The authAdmin workload's orchestrator, linked** (see the file header). -/
theorem wp_RunAuthAdmin [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    RunAuthAdmin.spec (GF := GF) (hG := hG) :=
  RunAuthAdmin.wp_proof
    wp_aaReqD
    (aaGrant.wp_proof wp_aaReqD wp_Auth_RoleAdd_distO wp_Auth_RoleGrantPermission_distO)
    (aaGrantUser.wp_proof wp_aaReqD wp_Auth_UserGrantRole_distO)
    (aaUse.wp_proof wp_aaErrD aaPermitted.wp_proof WithRange.wp_proof
      (etcd_dist.authd.KV_PutOn_dist.wp_proof Perennial.EtcdGrove.client.v3.kv.wp_PutG)
      (etcd_dist.authd.KV_GetOn_dist.wp_proof Perennial.EtcdGrove.client.v3.kv.wp_GetG))
    (aaRevoked.wp_proof wp_aaReqD WithRange.wp_proof
      (etcd_dist.authd.KV_PutOn_dist.wp_proof Perennial.EtcdGrove.client.v3.kv.wp_PutG)
      (etcd_dist.authd.KV_GetOn_dist.wp_proof Perennial.EtcdGrove.client.v3.kv.wp_GetG))
    (aaPwRefused.wp_proof (newUserClient.wp_proofF zap.NewNop.wp_proof EtcdGrove.etcdstart.grpc.wp_WithNoProxy
      (etcd_dist.authd.New_user_dist.wp_proofF client.v3.clientv3.wp_NewF context.wp_ErrAny)))
    wp_aaAnswers wp_aaNotAdmin bcrypt.noCollision_aaPw
    wp_newClientA wp_newUserClient ended.wp_proof EtcdGrove.strconv.Itoa.wp_proof
    wp_Auth_UserAdd_distO wp_Auth_UserGrantRole_distO wp_Auth_AuthEnable_distO wp_Auth_AuthDisable_distO
    wp_Auth_RoleRevokePermission_distO wp_Auth_UserRevokeRole_distO wp_Auth_RoleDelete_distO
    wp_Auth_UserChangePassword_distO wp_Auth_UserDelete_distO

end links

end etcd_dist_client
end EtcdGrove
end Perennial

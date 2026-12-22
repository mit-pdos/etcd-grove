/- Lean-first (no Rocq counterpart).

# The authAdmin workload's auth queries, linked (#102 item 5)

`aaNames`, `aaPerm`, `aaWrong`, `aaAnswers` and `aaNotAdmin` over their callees' proofs (`aaReq` over `aaErr`;
`AuthQueryDistLinked`'s `wp_Auth_<M>_dist`), for `RunAuthAdminLinked`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthQueryDistLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaErr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaNames
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPerm
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaWrong
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaAnswers
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaNotAdmin
public import Proof.context.Link
public import Proof.context.WithTimeoutBackgroundMd
public import Perennial.Proof.context.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem wp_aaNames : aaNames.spec (GF := GF) (hG := hG) := aaNames.wp_proof

theorem wp_aaPerm : aaPerm.spec (GF := GF) (hG := hG) := aaPerm.wp_proof

theorem wp_aaWrong : aaWrong.spec (GF := GF) (hG := hG) := aaWrong.wp_proof

/-- **The auth queries' checks, linked.** -/
theorem wp_aaAnswers [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    aaAnswers.spec (GF := GF) (hG := hG) :=
  aaAnswers.wp_proof (aaReq.wp_proof (aaErr.wp_proof context.WithTimeoutBackgroundMd.wp_proof context.wp_ErrAny))
    wp_aaNames wp_aaPerm wp_Auth_UserList_dist wp_Auth_RoleList_dist wp_Auth_UserGet_dist wp_Auth_RoleGet_dist
    wp_Auth_AuthStatus_dist

/-- **A principal that is no administrator is told nothing, linked.** -/
theorem wp_aaNotAdmin [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    aaNotAdmin.spec (GF := GF) (hG := hG) :=
  aaNotAdmin.wp_proof (aaReq.wp_proof (aaErr.wp_proof context.WithTimeoutBackgroundMd.wp_proof context.wp_ErrAny))
    wp_Auth_UserList_dist wp_Auth_RoleList_dist wp_Auth_UserGet_dist wp_Auth_RoleGet_dist

end links

end etcd_dist_client
end EtcdGrove
end Perennial

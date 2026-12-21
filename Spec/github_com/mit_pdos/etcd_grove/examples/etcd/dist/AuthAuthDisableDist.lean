/-
`(*authClient).AuthDisable(ctx)` across machines, auth on, at the cluster view (#101 item 6, the `authAdmin` workload,
2026-12-21; proved over the client's `authClient.AuthDisable.spec`:
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthAuthDisableDist.lean`). As `AuthRoleAddDist.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`Auth_AuthDisable_dist`: `(*authClient).AuthDisable(ctx)` across machines** (#101 item 6; as `Auth_RoleAdd_dist`, at
`irrAuthDisable`, the request every member proposes for the client's wire request, `etcdSvcOn`'s entry
`authon.etcdAuthDisableSpecV`): the caller's persistent history update `histAu` at the cluster's names, with the binding
`userOk` of `cfg`'s principal; a success the cluster-level `adminRepliedD`, which names the member that served it;
an error claims nothing. -/
abbrev Auth_AuthDisable_dist.spec : Prop :=
  ∀ [NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames)
    (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd)
    (Q : List auth.AuthState → IProp GF),
  Γ.auth = true → γR.raft.log = Γ.kv.rlog → outTokOk (principalOf cfg) om →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      authClientAt cl ap eps V Γ cfg ∗ metadata.outMD ctx om ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗
      histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
        irrAuthDisable Q }}
    (App (Val (ap @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!!
        go!"AuthDisable")) (Val #(GoInterface.ok ctx)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ adminRepliedD eps Γ γR (principalOf cfg) irrAuthDisable Q) ∨
        ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial

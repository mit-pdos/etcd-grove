/-
`(*authClient).UserChangePassword(ctx, name, pw)` across machines, auth on, at the cluster view (#101 item 6, the `authAdmin` workload,
2026-12-21; proved over the client's `authClient.UserChangePassword.spec`:
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthUserChangePasswordDist.lean`). As `AuthRoleAddDist.lean`. Lean-first (no Rocq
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

/-- **`Auth_UserChangePassword_dist`: `(*authClient).UserChangePassword(ctx, name, pw)` across machines** (#101
item 6; as `Auth_UserAdd_dist`, at `etcdSvcOn`'s entry `authon.etcdUserChangePasswordSpecV`): the member that serves
the call proposes one of the requests `changePwProposed name pw []` describes (the client sends no hashed password; the
member hashes `pw` when it is not empty), so the caller's persistent history update `histAu` (with the binding
`userOk` of `cfg`'s principal) is offered for every such request `cm`; a success is the cluster-level `adminRepliedD`
for one of them, which names the member that served it; an error claims nothing. -/
abbrev Auth_UserChangePassword_dist.spec : Prop :=
  ∀ [NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames)
    (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd) (name pw : GoString)
    (Q : List auth.AuthState → IProp GF),
  Γ.auth = true → γR.raft.log = Γ.kv.rlog → outTokOk (principalOf cfg) om →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      authClientAt cl ap eps V Γ cfg ∗ metadata.outMD ctx om ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗
      ⌜strsSizeOk [name, pw]⌝ ∗
      □ (∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ →
        histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
          (irrUserChangePassword cm) Q) }}
    (App (App (App (Val (ap @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!!
        go!"UserChangePassword")) (Val #(GoInterface.ok ctx))) (Val #name)) (Val #pw))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ ∗
          adminRepliedD eps Γ γR (principalOf cfg) (irrUserChangePassword cm) Q) ∨
        ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial

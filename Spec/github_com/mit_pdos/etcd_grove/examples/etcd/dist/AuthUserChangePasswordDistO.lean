/-
`(*authClient).UserChangePassword` across machines, auth on, for a client that may make one attempt per call (#101 item 6,
option 2, 2026-12-21): its history update persistent (`histAu`) or
fired at most once (`histAu1`) on a one-attempt client (`onceClient cl`, `client/v3/InvOnce.lean`). Proved over the client's
`authClient.UserChangePassword.spec` (stage (D): `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthUserChangePasswordDistO.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnceDefs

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

/-- **`Auth_UserChangePassword_dist.specO`**: the caller's history update at the cluster's names, with the binding `userOk` of `cfg`'s principal, persistent (`histAu`) or, with
`onceClient cl` (the client makes one attempt per call), fired at most once (`histAu1`); a success the cluster-level `adminRepliedDL` (the member that served it, the reply
above the caller's lower bound `L₀`); an error claims nothing. (#101 item 6 D, 2026-12-21: the persistent-only form
`Auth_UserChangePassword_dist.spec`, which had no caller, retired.) -/
abbrev Auth_UserChangePassword_dist.specO : Prop :=
  ∀ [NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames)
    (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd) (name pw : GoString)
    (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel),
  Γ.auth = true → γR.raft.log = Γ.kv.rlog → outTokOk (principalOf cfg) om →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      authClientAt cl ap eps V Γ cfg ∗ metadata.outMD ctx om ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗
      -- the caller's lower bound of the requested log (as a KV write's `writeAuD`)
      srvReqLogLb γR L₀ ∗
      ⌜strsSizeOk [name, pw]⌝ ∗
      (□ (∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ →
        histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
          (irrUserChangePassword cm) Q) ∨
        ((∀ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ →
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
          (irrUserChangePassword cm) Q) ∗ onceClient cl)) }}
    (App (App (App (Val (ap @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!!
        go!"UserChangePassword")) (Val #(GoInterface.ok ctx))) (Val #name)) (Val #pw))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ cm : apply.ChangePasswordModel, ⌜changePwProposed name pw [] cm⌝ ∗
          adminRepliedDL eps Γ γR (principalOf cfg) (irrUserChangePassword cm) Q L₀) ∨
        ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial

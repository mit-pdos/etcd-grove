/-
`(*authClient).UserAdd` across machines, auth on (#101 item 6, 2026-12-21): its history update fired at most once (`histAu1`), on
any client since S12 (2026-12-22: the server's answer to a refused attempt gives the update back). Proved over the client's
`authClient.UserAdd.spec` (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthUserAddDistO.lean`); `Auth_UserAdd_dist.spec` is derived from it.
Lean-first (no Rocq counterpart).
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

/-- **`Auth_UserAdd_dist.specO`**: what `Auth_UserAdd_dist.spec` says, with the history update fired at most once (`histAu1`, an
ordinary resource), on any client: a refused attempt did not fire it, so the client may send the call again
(#101 item 6 S12, 2026-12-22; until then a persistent update, or this one with `onceClient cl`). -/
abbrev Auth_UserAdd_dist.specO : Prop :=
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
      -- (F7 review B, 2026-11-26) the server's name bound, as the siblings and `etcdUserAddSpecW`: an
      -- over-long name makes every member that applies the entry `lg.Fatal`
      -- (`issues/etcd-auth-useradd-long-name-fatal.md`)
      ⌜strsSizeOk [name, pw] ∧ name.length ≤ backend.maxKeySize⌝ ∗
      (∀ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false⌝ →
        histAu1 γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
          (irrUserAdd um) Q) }}
    (App (App (App (Val (ap @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!!
        go!"UserAdd")) (Val #(GoInterface.ok ctx))) (Val #name)) (Val #pw))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ um : apply.UserAddModel,
          ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
          adminRepliedDL eps Γ γR (principalOf cfg) (irrUserAdd um) Q L₀) ∨
        ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial

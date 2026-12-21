/-
`(*authClient).AuthEnable` across machines, auth on, for a client that may make one attempt per call (#101 item 6,
option 2, 2026-12-21): `Auth_AuthEnable_dist.spec` (`AuthAuthEnableDist.lean`) with its history update persistent, as there, or
fired at most once (`histAu1`) on a one-attempt client (`onceClient cl`, `client/v3/InvOnce.lean`). Proved over the client's
`authClient.AuthEnable.spec` (stage (D): `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/AuthAuthEnableDistO.lean`); `Auth_AuthEnable_dist.spec` is derived from it. Lean-first (no Rocq counterpart).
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

/-- **`Auth_AuthEnable_dist.specO`**: `Auth_AuthEnable_dist.spec` whose history update is persistent (that spec's) or, with
`onceClient cl` (the client makes one attempt per call), fired at most once (`histAu1`). -/
abbrev Auth_AuthEnable_dist.specO : Prop :=
  ∀ [NetProtoGS] (cl ap : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames)
    (ctx : GoInterfaceOk) (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd)
    (Q : List auth.AuthState → IProp GF)
    (L₀ : List EntryModel),
  Γ.auth = true → γR.raft.log = Γ.kv.rlog → outTokOk (principalOf cfg) om →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      authClientAt cl ap eps V Γ cfg ∗ metadata.outMD ctx om ∗
      ctxOk ctx ctx_desc ∗ ctxErrClient ctx ctx_desc ∗
      -- the caller's lower bound of the requested log (as a KV write's `writeAuD`)
      srvReqLogLb γR L₀ ∗
      ((histAu γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
        irrAuthEnable Q) ∨
        (histAu1 γR Γ.kv (fun hm => iprop(⌜userOk (principalOf cfg) hm.username⌝))
        irrAuthEnable Q ∗ onceClient cl)) }}
    (App (Val (ap @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!!
        go!"AuthEnable")) (Val #(GoInterface.ok ctx)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ adminRepliedDL eps Γ γR (principalOf cfg) irrAuthEnable Q L₀) ∨
        ⌜err ≠ GoInterface.nil ∧ resp = null⌝) }}

/-! ### Lease calls, auth on (F2's vocabulary: `view.leaseClientAt`, `Γ.ls mid`, revocable mode; one endpoint) -/

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial

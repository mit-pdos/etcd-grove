/-
`aaPermitted(err, who, anon, req)` (`examples/etcd/dist/client/authadmin.go`): it returns, for a request's error `err`
that does not say the request was refused for lack of permission (`aaNotRefused`; the function panics on one that
does). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. `err`'s `EtcdError`s are `EtcdError` values (`etcdErrTyped`, Go's typing), which the comparison
with the two variables needs. -/
abbrev aaPermitted.spec : Prop :=
  ∀ [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (err : GoInterface) (who : GoString) (anon : Bool) (req : GoString),
  etcd_txnlin.etcdErrTyped err → aaNotRefused anon err →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (App (App (App (Val (@! client.aaPermitted)) (Val #err)) (Val #who)) (Val #anon)) (Val #req))
  {{ RET #(); True }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

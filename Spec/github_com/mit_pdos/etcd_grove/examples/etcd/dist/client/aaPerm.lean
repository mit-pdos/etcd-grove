/-
`aaPerm(r)` (`examples/etcd/dist/client/authadmin.go`): whether the `RoleGet` response `r`, whose permissions are
`ps`, holds the one permission READWRITE on `[au/, au0)` (`etcd_dist_client.aaPerm`, the granted one). Exact: `false`
on every other response, one with no permission included. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminModel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthQueryDefs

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

/-- See the file header. -/
abbrev aaPerm.spec : Prop :=
  ∀ (r : Loc) (role : GoString) (ps : List auth.PermW),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      authReplyAt r (.roleGet role) ps }}
    (App (Val (@! client.aaPerm)) (Val #r))
  {{ (ok : Bool), RET #ok; ⌜ok = true ↔ ps = [etcd_dist_client.aaPerm]⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

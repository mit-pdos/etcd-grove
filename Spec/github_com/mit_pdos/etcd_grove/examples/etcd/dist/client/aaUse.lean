/-
`aaUse(cli, who, anon, key)` (`examples/etcd/dist/client/authadmin.go`): a Put of `au/`+`key` and a linearizable Get
of `[au/, au0)` through the principal's client `cli`, neither of which may be refused for lack of permission (a panic
otherwise, `aaPermitted`), between the workload's administration requests (the session `aaSess` after `k` of them), when
every state of view `aaV k` permits the client's principal (`aaOpen`): the reason a refusal gives is refuted at the
session's lower bound (`aaSess_not_refused`). Its result is the count of the requests that returned with no error.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminDefs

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
abbrev aaUse.spec : Prop :=
  ∀ [π : NetProtoGS] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (cl : Loc) (addr who key : GoString) (anon : Bool) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames) (γp γf : GName) (k : Nat)
    (Lc : List EntryModel),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  Γ.auth = true → γR.raft.log = Γ.kv.rlog → key.length ≤ 2 ^ 20 →
  (∀ st, aaFits (aaV k) st → aaOpen anon (principalOf cfg) st) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ userCli cl addr V Γ cfg ∗ membersAt (Gg := hG.goose_globalGS) [addr] Γ ∗ aaKV Γ ∗
      aaSess Γ γR γp γf k Lc }}
    (App (App (App (App (Val (@! client.aaUse)) (Val #cl)) (Val #who)) (Val #anon)) (Val #key))
  {{ (n : w64), RET #n; levelTok 0 ∗ aaSess Γ γR γp γf k Lc }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

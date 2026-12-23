/-
`RunAuthAdmin(eps, ready)`: the authAdmin workload of `etcd_safe` (`examples/etcd/dist/client/authadmin.go`; #101
item 6): root's set-up through `eps[0]` (user and role root, `AuthEnable`), then runtime auth administration, each
request through root's client of `eps[0]`: grants to user `w` of role `rw` (READWRITE on `[au/, au0)`), and after each
step that takes access away (`RoleRevokePermission`, `UserRevokeRole`, `RoleDelete`, `UserDelete` after a password
change, `AuthDisable` then `AuthEnable` for the anonymous client) a Put of a fresh key in the range and a linearizable
Get of it by the principal concerned (`w` of `eps[1 mod k]`, `w2` of `eps[2 mod k]`, anon of `eps[1 mod k]`), each of
which must be refused (`aaRevoked`, a panic otherwise). After the first grant, each of those steps, the password change,
and the last `AuthEnable`, the answers of `UserList`, `RoleList`, `UserGet w`, `RoleGet rw` and `AuthStatus` to a second
client of root (of `eps[1 mod k]`) must be what the steps made (`aaAnswers`), and `w` without its role and the anonymous
client must be told nothing by the first four (`aaNotAdmin`); #102 item 5.

**The triple** (`RunAuth.spec`'s, without its principal machines: authAdmin has none, `nodeCount .authAdmin = 0`):
auth on (`Γ.auth = true`, the deployment with the token provider), the members' auth names distinct, each endpoint a
valid address serving etcd's table for a member of `Γ` (`leaseMember`), at least one; the orchestrator's shares from
the start (`client/AuthShares.lean`'s `authAdminShare`): the client half of `etcdKV Γ.kv σ0` at a state with no change
(the boot state) and of `authHistView Γ.kv [srvAuthSt0]` (the auth history, whose only writer is this workload), the
KV invariant `kvInv γR Γ.kv` and the empty requested log's lower bound. It does not panic: each refusal from the
auth history every write and linearizable read is checked against. It returns a `Result`, `levelTok 0` kept.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.KvDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthRunDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view etcd_dist.authd

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev RunAuthAdmin.spec : Prop :=
  ∀ [π : NetProtoGS] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (Γ : DistView) (eps : GoSlice) (addrs : List GoString) (ready : GoFunc) (γR : ServerRaftNames)
    (σ0 : KVState),
  -- a watch environment for the clients
  Nonempty (WEnv GF) →
  threadBound GF ≤ 2 ^ 30 →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  addrs ≠ [] →
  Γ.auth = true → γR.raft.log = Γ.kv.rlog →
  (∀ a b : w64, Γ.au a = Γ.au b → a = b) →
  (∀ cs ∈ σ0.changes, cs = []) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗
      ([∗list] a ∈ addrs, leaseMember (Gg := hG.goose_globalGS) Γ a) ∗
      readySpec ready ∗ kvInv γR Γ.kv ∗ srvReqLogLb γR [] ∗ etcdKV Γ.kv σ0 ∗
      authHistView Γ.kv [srvAuthSt0] }}
    (App (App (Val (@! client.RunAuthAdmin)) (Val #eps)) (Val #ready))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

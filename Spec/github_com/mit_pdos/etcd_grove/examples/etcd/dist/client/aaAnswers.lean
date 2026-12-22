/-
`aaAnswers(q, step, s)` (`examples/etcd/dist/client/authadmin.go`): `UserList`, `RoleList`, `UserGet w`, `RoleGet rw`
and `AuthStatus` through the client `q`, between the workload's administration requests (the session `aaSess` after `k`
of them), when `s` is what those `k` requests made (`aaV k`). It does not panic: every answer is of a state of view
`aaV k` (`aaSess_answered`), so it is `s`'s (`aaAns_*`). The queries change nothing: the session is the same. Whether
every query was answered (the result) depends on the network and is not promised. Any principal's client will do: one
that may not ask gets an error, which is allowed. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminQueries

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
abbrev aaAnswers.spec : Prop :=
  ∀ [π : NetProtoGS] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (q : Loc) (addr step : GoString) (s : client.aaState) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames) (γp γf : GName) (k : Nat)
    (Lc : List EntryModel),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  Γ.auth = true → γR.raft.log = Γ.kv.rlog → aaV k = (aaStOf s).view →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ userCli q addr V Γ cfg ∗ membersAt (Gg := hG.goose_globalGS) [addr] Γ ∗
      aaSess Γ γR γp γf k Lc }}
    (App (App (App (Val (@! client.aaAnswers)) (Val #q)) (Val #step)) (Val #s))
  {{ (ok : Bool), RET #ok; levelTok 0 ∗ aaSess Γ γR γp γf k Lc }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

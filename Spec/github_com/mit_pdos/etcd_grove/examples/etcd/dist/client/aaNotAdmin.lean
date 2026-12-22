/-
`aaNotAdmin(cli, who)` (`examples/etcd/dist/client/authadmin.go`): `UserList`, `RoleList`, `UserGet root` and
`RoleGet rw` through the principal's client `cli`, each of which must fail (a panic otherwise), between the workload's
administration requests (the session `aaSess` after `k` of them), when every state of view `aaV k` tells the client's
principal nothing (`aaUntold`; `aaUntold_of_fits` gives it for `w` at 10 and no credentials at 19): an answer is refuted
(`aaSess_untold`). Lean-first (no Rocq counterpart).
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
abbrev aaNotAdmin.spec : Prop :=
  ∀ [π : NetProtoGS] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (cl : Loc) (addr who : GoString) (V : WEnv GF) (Γ : DistView)
    (cfg : go_etcd_io.etcd.client.v3.Config) (γR : ServerRaftNames) (γp γf : GName) (k : Nat)
    (Lc : List EntryModel),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  Γ.auth = true → γR.raft.log = Γ.kv.rlog →
  (∀ st, aaFits (aaV k) st → aaUntold (principalOf cfg) st) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ userCli cl addr V Γ cfg ∗ membersAt (Gg := hG.goose_globalGS) [addr] Γ ∗
      aaSess Γ γR γp γf k Lc }}
    (App (App (Val (@! client.aaNotAdmin)) (Val #cl)) (Val #who))
  {{ RET #(); levelTok 0 ∗ aaSess Γ γR γp γf k Lc }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

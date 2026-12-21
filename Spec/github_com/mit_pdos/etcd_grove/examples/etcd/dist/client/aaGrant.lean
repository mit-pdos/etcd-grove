/-
`aaGrant(root, newRole)` (`examples/etcd/dist/client/authadmin.go`): with `newRole`, `RoleAdd(rw)` (the workload's
`k`-th administration request), then `RoleGrantPermission(rw, [au/, au0), READWRITE)` (the next one), through root's
one-attempt client (`onceClient`). Its update is the session's
(`aaSess_call`); a success gives the session after it (`aaPend_done`); a failure ends the session (the workload
returns). Lean-first (no Rocq counterpart).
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
abbrev aaGrant.spec : Prop :=
  ∀ [π : NetProtoGS] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (root : Loc) (a0 : GoString) (V : WEnv GF) (Γ : DistView) (cfg : go_etcd_io.etcd.client.v3.Config)
    (γR : ServerRaftNames) (γp γf : GName) (newRole : Bool) (k : Nat) (Lc : List EntryModel),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  Γ.auth = true → γR.raft.log = Γ.kv.rlog →
  (newRole = true → aaRq k = (fun rq => rq = irrRoleAdd go!"rw")) →
  aaRq (if newRole then k + 1 else k) = (fun rq => rq = irrRoleGrantPermission go!"rw" (some aaPerm)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ userCli root a0 V Γ cfg ∗ membersAt (Gg := hG.goose_globalGS) [a0] Γ ∗ onceClient root ∗
      aaSess Γ γR γp γf k Lc }}
    (App (App (Val (@! client.aaGrant)) (Val #root)) (Val #newRole))
  {{ (ok : Bool), RET #ok; levelTok 0 ∗
      (⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗ |={⊤}=> ∃ Lc' : List EntryModel,
        aaSess Γ γR γp γf (if newRole then k + 2 else k + 1) Lc')) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial

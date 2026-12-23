/- The downgrade workload's specs (#102 item 10; `examples/etcd/dist/client/downgrade.go`): `RunDowngrade` and
its three requests, `dgReq`, `dgRefused`, `dgNotEnabled`, return without panicking. That is the workload's
check: a member that accepts a downgrade that is not allowed, or reports one enabled, makes `dgRefused` or
`dgNotEnabled` panic. `Ready cl ep` is what a client `cl` of the member at `ep` can do. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintDowngradeCall
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient

@[expose] public section

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist EtcdPb

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- `dgReq(cli, action, version)`: one Downgrade request, which does not ask to enable a downgrade that is
allowed; `true` only for a Validate of an allowed version or a Cancel. `false` says nothing. -/
abbrev dgReq.spec (Ready : Loc → GoString → IProp GF) : Prop :=
  ∀ (cl : Loc) (ep : GoString) (action : w32) (ver : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ Ready cl ep ∗ ⌜srvDgReqOk ⟨action, ver, []⟩ ∧ strsSizeOk [ver]⌝ }}
    (App (App (App (Val (@! client.dgReq)) (Val #cl)) (Val #action)) (Val #ver))
  {{ (ok : Bool), RET #ok; levelTok 0 ∗ ⌜ok = true → srvDgOk ⟨action, ver, []⟩⌝ }}

/-- `dgRefused(cli, action, version)`, for a request that is not a Cancel (`2`) and a version the cluster may
not be downgraded to: the member refuses it, so there is no panic. -/
abbrev dgRefused.spec (Ready : Loc → GoString → IProp GF) : Prop :=
  ∀ (cl : Loc) (ep : GoString) (action : w32) (ver : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ Ready cl ep ∗ ⌜action ≠ W32 2 ∧ ¬ srvDgAllowed ver ∧ strsSizeOk [ver]⌝ }}
    (App (App (App (Val (@! client.dgRefused)) (Val #cl)) (Val #action)) (Val #ver))
  {{ RET #(); levelTok 0 }}

/-- `dgNotEnabled(cli, ep)`, at the client's own member `ep`: its Status reply, if there is one, reports no
downgrade enabled, so there is no panic. -/
abbrev dgNotEnabled.spec (Ready : Loc → GoString → IProp GF) : Prop :=
  ∀ (cl : Loc) (ep : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ Ready cl ep }}
    (App (App (Val (@! client.dgNotEnabled)) (Val #cl)) (Val #ep))
  {{ RET #(); levelTok 0 }}

/-- The workload against the members' endpoints `addrs`, each with its `Member` facts. A negative `rounds`
is no round. -/
abbrev RunDowngrade.spec (Member : GoString → IProp GF) : Prop :=
  ∀ (eps : GoSlice) (addrs : List GoString) (rounds : w64),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 →
  addrs ≠ [] → (∀ a ∈ addrs, Net.addrOk a = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ eps ↦*□ addrs ∗ ([∗list] ep ∈ addrs, Member ep) }}
    (App (App (Val (@! client.RunDowngrade)) (Val #eps)) (Val #rounds))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end

end etcd_dist_client
end EtcdGrove
end Perennial

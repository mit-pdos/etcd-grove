/- The moveLeader workload's specs (#101 item 10): safety only. `RunMoveLeader` (any loops and rounds) and
one round, `moveRound`, return without panicking, with the level token back, for members whose `Ready`
facts give the client's `Status` and `MoveLeader` calls. Nothing is promised of what the round finds or
whether a transfer happened: every outcome of `Status` and `MoveLeader` is allowed. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MoveCount
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient

@[expose] public section

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcdstart

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- One round over the members' clients `clis` and endpoints `eps` (`maintMembers`, shared with Maint). -/
abbrev moveRound.spec (Ready : Loc → GoString → IProp GF) : Prop :=
  ∀ (clis eps : GoSlice) (cnt : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ maintMembers Ready clis eps ∗ isMoveCount cnt }}
    (App (App (App (Val (@! client.moveRound)) (Val #clis)) (Val #eps)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

/-- The workload against the members' endpoints `addrs`, each with its `Member` facts. -/
abbrev RunMoveLeader.spec (Member : GoString → IProp GF) : Prop :=
  ∀ (eps : GoSlice) (addrs : List GoString) (loops rounds : w64),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 →
  addrs ≠ [] → (∀ a ∈ addrs, Net.addrOk a = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ eps ↦*□ addrs ∗ ([∗list] ep ∈ addrs, Member ep) }}
    (App (App (App (Val (@! client.RunMoveLeader)) (Val #eps)) (Val #loops)) (Val #rounds))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end

end etcd_dist_client
end EtcdGrove
end Perennial

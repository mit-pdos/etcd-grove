/- Lean-first (no Rocq counterpart).

# `etcd/dist/bootonly`: the boot-only program (#92 M3)

The boot-only machine of
member `i` (`bootOnlyProg`: `server.MainBootOnly(d, i)`, the member's checks and etcd's `NewServer`, then it
returns) and the members' machines running it (`bootServers`): the definitions `etcd_bootonly_robust.spec`
(`TopLevelRobustness.lean`, beside it) names that are its own, in `Spec/` with the statement, so that auditing the
statement reads no `Proof/` file of `bootonly` (Upamanyu, #84 7593617885 item 3; until 2026-12-10 in
`Proof/.../dist/bootonly/BootOnlyDefs.lean`). The deployment, its literal, the start states and the bounds are
`etcd/dist`'s (`Proof/.../dist/TopLevelDefs.lean`, as `etcd_robust.spec`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

section programs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

open github_com.mit_pdos.etcd_grove.examples.etcd.dist in
/-- **Member `i`'s boot-only program**: `server`'s initialization, then `server.MainBootOnly(d, i)`
(`deployment.WellFormed(d)`, member `i`'s configuration `server.ConfigOf(d, i)`, the proxy and cluster checks,
then etcd's `NewServer`, and it returns): the same expression at the first start and after every crash. -/
def bootOnlyProg (d : Deployment) (i : Nat) : Expr :=
  server.initialize' #() ;;
  App (App (Val (@! server.MainBootOnly)) (deploymentLit d)) (Val #(W64 i))

/-- The members' boot-only machines, with their start states `σs`, in the members' order. -/
def bootServers (d : Deployment) (σs : List state) : List (Expr × state) :=
  σs.mapIdx (fun i σ => (bootOnlyProg d i, σ))

end programs

end etcd_dist
end EtcdGrove
end Perennial

end

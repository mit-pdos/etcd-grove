/- Lean-first (no Rocq counterpart).

# `etcd/dist/bootonly`: the definitions the boot-only crash statement is written in

**PROTOTYPE (issue #92, M3; branch `robust-scaffold-m3/2026-12-09`, not for landing).** The boot-only machine of
member `i` (`bootOnlyProg`: `server.MainBootOnly(d, i)`, the member's checks and etcd's `NewServer`, then it
returns) and the members' machines running it (`bootServers`). The deployment, its literal, the start states and
the bounds are `etcd/dist`'s (`../TopLevelDefs.lean`).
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

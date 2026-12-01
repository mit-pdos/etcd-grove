/- Lean-first (no Rocq counterpart).

# rabia's deployment as a Go value

**`deployRepr v D`**: the Go value `v` (`rabianet.Deployment`) holds the deployment `D` (its slices
point read-only to `D`'s servers' and clients' Go values; persistent).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.DeployDefs
public import Rabia.Proof.rabia.examples.rabianet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace rabia_dist

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

/-- A server's Go value. -/
def ServerAddrs.val (s : ServerAddrs) : rabia.examples.rabianet.ServerAddrs :=
  ⟨s.proxy, s.net, s.conf⟩

/-- A client's Go value. -/
def ClientAddrs.val (c : ClientAddrs) : rabia.examples.rabianet.ClientAddrs :=
  ⟨c.serve, c.conf⟩

/-- **The Go value `v` holds the deployment `D`** (persistent). -/
def deployRepr (v : rabia.examples.rabianet.Deployment) (D : Deployment) : IProp GF :=
  iprop(v.Servers' ↦*□ D.servers.map ServerAddrs.val ∗ v.Clients' ↦*□ D.clients.map ClientAddrs.val)

instance deployRepr_persistent (v : rabia.examples.rabianet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

end repr

end rabia_dist
end Perennial

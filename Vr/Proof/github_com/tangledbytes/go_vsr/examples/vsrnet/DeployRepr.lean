/- Lean-first (no Rocq counterpart).

# vr's deployment as a Go value

**`deployRepr v D`**: the Go value `v` (`vsrnet.Deployment`) holds the deployment `D` (its slices
point read-only to `D`'s servers' and clients' Go values; persistent).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployDefs
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace vr_dist

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]

/-- A server's Go value. -/
def ServerAddrs.val (s : ServerAddrs) : github_com.tangledbytes.go_vsr.examples.vsrnet.ServerAddrs :=
  ⟨s.vsr, s.conf⟩

/-- A client's Go value. -/
def ClientAddrs.val (c : ClientAddrs) : github_com.tangledbytes.go_vsr.examples.vsrnet.ClientAddrs :=
  ⟨c.serve, c.conf, c.vsr⟩

/-- **The Go value `v` holds the deployment `D`** (persistent). -/
def deployRepr (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment) (D : Deployment) : IProp GF :=
  iprop(v.Servers' ↦*□ D.servers.map ServerAddrs.val ∗ v.Clients' ↦*□ D.clients.map ClientAddrs.val)

instance deployRepr_persistent (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

end repr

end vr_dist
end Perennial

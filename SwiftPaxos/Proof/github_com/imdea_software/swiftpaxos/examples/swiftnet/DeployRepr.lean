/- Lean-first (no Rocq counterpart).

# swiftpaxos's deployment as a Go value

**`deployRepr v D`**: the Go value `v` (`swiftnet.Deployment`) holds the deployment `D` (its master's
fields are `D`'s, its slices point read-only to `D`'s replicas' and clients' Go values; persistent).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.DeployDefs
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace swiftpaxos_dist

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.imdea_software.swiftpaxos.examples.swiftnet.Assumptions]

/-- A server's Go value. -/
def ServerAddrs.val (s : ServerAddrs) : github_com.imdea_software.swiftpaxos.examples.swiftnet.ServerAddrs :=
  ⟨s.addr, s.conf⟩

/-- A client's Go value. -/
def ClientAddrs.val (c : ClientAddrs) : github_com.imdea_software.swiftpaxos.examples.swiftnet.ClientAddrs :=
  ⟨c.serve, c.conf, c.start⟩

/-- **The Go value `v` holds the deployment `D`** (persistent). -/
def deployRepr (v : github_com.imdea_software.swiftpaxos.examples.swiftnet.Deployment) (D : Deployment) : IProp GF :=
  iprop(⌜v.Master' = D.master.val⌝ ∗ v.Replicas' ↦*□ D.replicas.map ServerAddrs.val ∗
    v.Clients' ↦*□ D.clients.map ClientAddrs.val)

instance deployRepr_persistent (v : github_com.imdea_software.swiftpaxos.examples.swiftnet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

end repr

end swiftpaxos_dist
end Perennial

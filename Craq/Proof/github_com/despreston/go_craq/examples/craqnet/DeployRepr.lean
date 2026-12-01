/- Lean-first (no Rocq counterpart).

# craq's deployment as a Go value

**`deployRepr v D`**: the Go value `v` (`craqnet.Deployment`) holds the deployment `D` (its
coordinator address is `D`'s, its slices point read-only to `D`'s chain machines' and clients' Go
values; persistent).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeployDefs
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

namespace craq_dist

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.despreston.go_craq.examples.craqnet.Assumptions]

/-- A chain machine's Go value. -/
def NodeAddrs.val (s : NodeAddrs) : github_com.despreston.go_craq.examples.craqnet.NodeAddrs :=
  ⟨s.rpc, s.conf⟩

/-- A client's Go value. -/
def ClientAddrs.val (c : ClientAddrs) : github_com.despreston.go_craq.examples.craqnet.ClientAddrs :=
  ⟨c.serve, c.conf⟩

/-- **The Go value `v` holds the deployment `D`** (persistent). -/
def deployRepr (v : github_com.despreston.go_craq.examples.craqnet.Deployment) (D : Deployment) : IProp GF :=
  iprop(⌜v.Coordinator' = D.coordinator⌝ ∗ v.Nodes' ↦*□ D.nodes.map NodeAddrs.val ∗
    v.Clients' ↦*□ D.clients.map ClientAddrs.val)

instance deployRepr_persistent (v : github_com.despreston.go_craq.examples.craqnet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

/-- The deployment's slices' lengths. -/
theorem deployRepr_lens (v : github_com.despreston.go_craq.examples.craqnet.Deployment) (D : Deployment) :
    deployRepr (GF := GF) v D ⊢
      ⌜D.nn = sint.nat v.Nodes'.len ∧ 0 ≤ sint.Z v.Nodes'.len ∧
        D.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len⌝ := by
  iintro #H
  iunfold deployRepr at H
  icases H with ⟨-, #Hn, #Hc⟩
  ihave %Hln := ownSlice_len _ _ _ $$ Hn
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hln Hlc
  ipureintro
  exact ⟨Hln.1, Hln.2, Hlc.1, Hlc.2⟩

end repr

end craq_dist
end Perennial

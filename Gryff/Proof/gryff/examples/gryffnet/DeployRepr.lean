/- Lean-first (no Rocq counterpart).

# gryff's deployment as a Go value

**`deployRepr v D`**: the Go value `v` (`gryffnet.Deployment`) holds the deployment `D` (its master's
fields are `D`'s, its slices point read-only to `D`'s replicas' and clients' Go values; persistent).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.DeployDefs
public import Gryff.Proof.gryff.examples.gryffnet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace gryff_dist

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : gryff.examples.gryffnet.Assumptions]

/-- **The Go value `v` holds the deployment `D`** (persistent). -/
def deployRepr (v : gryff.examples.gryffnet.Deployment) (D : Deployment) : IProp GF :=
  iprop(⌜v.Master' = D.master⌝ ∗ v.Replicas' ↦*□ D.replicas ∗ v.Clients' ↦*□ D.clients)

instance deployRepr_persistent (v : gryff.examples.gryffnet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

/-- The slices' lengths are the deployment's numbers of replicas and clients. -/
theorem deployRepr_lens (v : gryff.examples.gryffnet.Deployment)
    (D : Deployment) :
    deployRepr (GF := GF) v D ⊢
      ⌜D.nr = sint.nat v.Replicas'.len ∧ 0 ≤ sint.Z v.Replicas'.len ∧
        D.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len⌝ := by
  unfold deployRepr
  iintro ⟨-, #Hr, #Hc⟩
  ihave %Hr := ownSlice_len $$ Hr
  ihave %Hc := ownSlice_len $$ Hc
  ipureintro
  exact ⟨Hr.1, Hr.2, Hc.1, Hc.2⟩

/-- The master's address. -/
theorem deployRepr_master (v : gryff.examples.gryffnet.Deployment)
    (D : Deployment) :
    deployRepr (GF := GF) v D ⊢ ⌜v.Master' = D.master⌝ := by
  unfold deployRepr
  iintro ⟨%Hm, -, -⟩
  ipureintro
  exact Hm

end repr

end gryff_dist
end Perennial

/- Lean-first (no Rocq counterpart).

# swiftpaxos's deployment as a Go value

**`deployRepr v D`**: the Go value `v` (`quepaxanet.Deployment`) holds the deployment `D` (its master's
fields are `D`'s, its slices point read-only to `D`'s replicas' and clients' Go values; persistent).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.DeployDefs
public import QuePaxa.Proof.raxos.examples.quepaxanet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace quepaxa_dist

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

/-- A server's Go value. -/
def ServerAddrs.val (s : ServerAddrs) : raxos.examples.quepaxanet.ServerAddrs :=
  ⟨s.proxy, s.recorder, s.conf⟩

/-- A client's Go value. -/
def ClientAddrs.val (c : ClientAddrs) : raxos.examples.quepaxanet.ClientAddrs :=
  ⟨c.client, c.conf, c.serve⟩

/-- **The Go value `v` holds the deployment `D`** (persistent). -/
def deployRepr (v : raxos.examples.quepaxanet.Deployment) (D : Deployment) : IProp GF :=
  iprop(v.Servers' ↦*□ D.servers.map ServerAddrs.val ∗ v.Clients' ↦*□ D.clients.map ClientAddrs.val)

instance deployRepr_persistent (v : raxos.examples.quepaxanet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

/-- The slices' lengths are the deployment's numbers of servers and clients. -/
theorem deployRepr_lens (v : raxos.examples.quepaxanet.Deployment) (D : Deployment) :
    deployRepr (GF := GF) v D ⊢
      ⌜D.ns = sint.nat v.Servers'.len ∧ 0 ≤ sint.Z v.Servers'.len ∧
        D.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len⌝ := by
  unfold deployRepr
  iintro ⟨#Hr, #Hc⟩
  ihave %Hr := ownSlice_len $$ Hr
  ihave %Hc := ownSlice_len $$ Hc
  ipureintro
  simp only [List.length_map] at Hr Hc
  exact ⟨Hr.1, Hr.2, Hc.1, Hc.2⟩

end repr

end quepaxa_dist
end Perennial

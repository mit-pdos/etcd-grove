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

open Iris Iris.BI Iris.ProofMode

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

/-- The slices' lengths are the deployment's numbers of servers and clients. -/
theorem deployRepr_lens (v : rabia.examples.rabianet.Deployment) (D : Deployment) :
    deployRepr (GF := GF) v D ⊢
      ⌜D.ns = sint.nat v.Servers'.len ∧ 0 ≤ sint.Z v.Servers'.len ∧
        D.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len⌝ := by
  unfold deployRepr
  iintro ⟨#Hs, #Hc⟩
  ihave %Hs := ownSlice_len _ _ _ $$ Hs
  ihave %Hc := ownSlice_len _ _ _ $$ Hc
  ipureintro
  simp only [List.length_map] at Hs Hc
  exact ⟨Hs.1, Hs.2, Hc.1, Hc.2⟩

end repr

end rabia_dist
end Perennial

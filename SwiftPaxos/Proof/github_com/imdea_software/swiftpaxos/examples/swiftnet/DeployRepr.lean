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

/-- The slices' lengths are the deployment's numbers of replicas and clients. -/
theorem deployRepr_lens (v : github_com.imdea_software.swiftpaxos.examples.swiftnet.Deployment)
    (D : Deployment) :
    deployRepr (GF := GF) v D ⊢
      ⌜D.nr = sint.nat v.Replicas'.len ∧ 0 ≤ sint.Z v.Replicas'.len ∧
        D.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len⌝ := by
  unfold deployRepr
  iintro ⟨-, #Hr, #Hc⟩
  ihave %Hr := ownSlice_len $$ Hr
  ihave %Hc := ownSlice_len $$ Hc
  ipureintro
  simp only [List.length_map] at Hr Hc
  exact ⟨Hr.1, Hr.2, Hc.1, Hc.2⟩

/-- The master's addresses. -/
theorem deployRepr_master (v : github_com.imdea_software.swiftpaxos.examples.swiftnet.Deployment)
    (D : Deployment) :
    deployRepr (GF := GF) v D ⊢ ⌜v.Master'.Addr' = D.master.addr ∧ v.Master'.Conf' = D.master.conf⌝ := by
  unfold deployRepr
  iintro ⟨%Hm, -, -⟩
  ipureintro
  rw [Hm]
  exact ⟨rfl, rfl⟩

end repr

end swiftpaxos_dist
end Perennial

/- Lean-first (no Rocq counterpart).

# paxos's deployment as a Go value

**`deployRepr v D`**: the Go value `v` (`paxosnet.Deployment`) holds the deployment `D` (its slices
point read-only to `D`'s acceptors' and learners' addresses and its clients' Go values; persistent).
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeployDefs
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode

namespace paxos_dist

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

/-- A client's Go value. -/
def ClientAddrs.val (c : ClientAddrs) : github_com.xiang90.paxos.examples.paxosnet.ClientAddrs :=
  ⟨c.paxos, c.serve⟩

/-- **The Go value `v` holds the deployment `D`** (persistent). -/
def deployRepr (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : Deployment) : IProp GF :=
  iprop(v.Acceptors' ↦*□ D.acceptors ∗ v.Learners' ↦*□ D.learners ∗
    v.Clients' ↦*□ D.clients.map ClientAddrs.val)

instance deployRepr_persistent (v : github_com.xiang90.paxos.examples.paxosnet.Deployment)
    (D : Deployment) : Persistent (deployRepr (GF := GF) v D) := by
  unfold deployRepr; infer_instance

/-- The slices' lengths are the deployment's numbers of acceptors, learners and clients. -/
theorem deployRepr_lens (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : Deployment) :
    deployRepr (GF := GF) v D ⊢
      ⌜D.na = sint.nat v.Acceptors'.len ∧ 0 ≤ sint.Z v.Acceptors'.len ∧
        D.nl = sint.nat v.Learners'.len ∧ 0 ≤ sint.Z v.Learners'.len ∧
        D.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len⌝ := by
  unfold deployRepr
  iintro ⟨#Ha, #Hl, #Hc⟩
  ihave %Ha := ownSlice_len _ _ _ $$ Ha
  ihave %Hl := ownSlice_len _ _ _ $$ Hl
  ihave %Hc := ownSlice_len _ _ _ $$ Hc
  ipureintro
  simp only [List.length_map] at Hc
  exact ⟨Ha.1, Ha.2, Hl.1, Hl.2, Hc.1, Hc.2⟩

end repr

end paxos_dist
end Perennial

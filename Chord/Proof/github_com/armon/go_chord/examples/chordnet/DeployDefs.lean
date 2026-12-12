/- Lean-first (no Rocq counterpart).

**The deployment's vocabulary** (phase 2 interface, `notes/chord-plain-plan.md` §7): which
deployments the programs run (`Deployment.WF`, Go's `chordnet.WellFormed`), the deployment's vnodes
(`isDeplVnode d`, the set `ok` go-chord's specs are over: Go's `chordnet.IsVnode`), and the Go value
of a deployment (`deployRepr`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.TopLevelDefs
public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Base
public import GooseLang.Ext.Net.Deploy

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace chord_dist

open github_com.armon.go_chord

/-- **The deployments the programs run** (Go's `chordnet.WellFormed`): 1 to 1000 nodes
(`MaxNodes`), every address valid (`addrOk`, Go's `scw.AddrOk`) and distinct from the others. -/
def Deployment.WF (d : Deployment) : Prop :=
  1 ≤ d.nodes.length ∧ d.nodes.length ≤ 1000 ∧ (∀ a ∈ d.nodes, addrOk a = true) ∧ d.nodes.Nodup

/-- **The deployment's vnodes** (Go's `chordnet.IsVnode`): the host is a node's address, and the id
is go-chord's id of one of that host's vnodes (`chordId`, index below `NumVnodes`). -/
def isDeplVnode (d : Deployment) (v : VnodeV) : Prop :=
  v.host ∈ d.nodes ∧ ∃ idx < 8, v.id = chordId v.host idx

/-- Every node's own vnodes are the deployment's. -/
theorem sha1_length (m : List w8) : (crypto.sha1.sha1 m).length = 20 := by
  unfold crypto.sha1.sha1
  dsimp only
  generalize List.foldl _ _ _ = x
  obtain ⟨h0, h1, h2, h3, h4⟩ := x
  simp [crypto.sha1.bytes32]

/-- A well-formed deployment's vnodes are small (H2): a SHA-1 id is 20 bytes, a valid address at
most 21 (`addrOk_length`). -/
theorem deplVnode_small (d : Deployment) (hd : d.WF) : okSmall (isDeplVnode d) := by
  intro v ⟨hm, idx, _, hid⟩
  refine ⟨?_, ?_⟩
  · rw [hid]; unfold chordId; rw [sha1_length]; omega
  · have := addrOk_length (hd.2.2.1 _ hm); omega

theorem ownVnodes_depl (d : Deployment) (a : GoString) (h : a ∈ d.nodes) :
    ownVnodes (isDeplVnode d) a :=
  fun idx hidx => ⟨h, idx, hidx, rfl⟩

section repr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]

/-- **The Go value `v` holds the deployment `d`** (persistent): its `Nodes` slice, read-only. -/
def deployRepr (v : github_com.armon.go_chord.examples.chordnet.Deployment) (d : Deployment) :
    IProp GF :=
  iprop(v.Nodes' ↦*□ d.nodes)

instance deployRepr_persistent (v : github_com.armon.go_chord.examples.chordnet.Deployment)
    (d : Deployment) : Persistent (deployRepr (GF := GF) v d) := by
  unfold deployRepr; infer_instance

end repr

end chord_dist

end Perennial

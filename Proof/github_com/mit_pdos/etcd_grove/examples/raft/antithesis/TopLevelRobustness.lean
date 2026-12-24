/- Lean-first (no Rocq counterpart).

# `raft/antithesis`: the top-level robustness result, proved

`raft_antithesis_robust_durable.spec` (parity batch B2), stated in
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/TopLevelRobustness.lean`, from
`antithesis_adequate_of` (`Adequacy.lean`) and the linked `Main` at B2's scope (`Link.lean`'s
`AntHarness.wp_MainB2`, over `RunCluster.wp_proofB2` and every callee's B2 proof, at a storage model
`Main.specB2` does not mention: `memStorageModel`), with no hypothesis.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Adequacy
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Link
public import Proof.go_etcd_io.raft.v3.MemstorageInstance

@[expose] public section

noncomputable section

set_option pp.fullNames true

set_option linter.unusedSectionVars false

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section closed

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasExt trivialExts_hasReflect trivialExts_hasClock

variable [go_gctx : GoGlobalContext]

/-- `raft_antithesis_robust_durable.spec`
(`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/TopLevelRobustness.lean`). -/
theorem raft_antithesis_robust_durable :
    raft_antithesis_robust_durable.spec := by
  intro lctx sem package_sem σ g hfips
  have wp_Main : antMainSpec := by
    intro hG _ _
    letI : MemStorReg antGF := ⟨default⟩
    letI : StorageModel antGF := memStorageModel
    intro _
    exact AntHarness.wp_MainB2 (GF := antGF) (hG := hG)
  exact
    Robustness.Robust.of_single_below fun hf n κs t2 σ2 hn Hsteps =>
      (antithesis_adequate_of wp_Main hfips σ g hf.1 hf.2.1 hf.2.2 n hn κs t2 σ2 Hsteps).2

end closed
end EtcdGrove
end Perennial

end

/-
Lean-first (no Rocq counterpart). #33 parity B2: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__drainAsync.lean`, vacuous while
AsyncStorageWrites is staged to B2.5: `DrainB2` has `scope.Async' = false`, and the cluster's
`InScope` draws `mode.Async'` only where the scope allows it (B2.5 drops the conjunct and proves it).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__drainAsync
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem node.drainAsync.wp_proof : node.drainAsync.spec (GF := GF) (hG := hG) := by
  intro _ c γ n j v net₀ xnet₀ r₁ xs₁ q
  wp_start as ⟨#Hc, -, -, -, -, %Hd⟩
  iunfold antClusterB2 at Hc
  icases Hc with ⟨%cfg, %r, %ns, %stop, -, -, %Hm, -⟩
  exfalso
  have h := Hm.1.2.2.2.2.2.2.2.2.1 Hd.2
  rw [Hd.1.2.2.2.2.2.1] at h
  exact Bool.false_ne_true h

end proof

end AntHarness
end EtcdGrove
end Perennial
